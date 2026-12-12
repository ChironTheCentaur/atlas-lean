/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Even Chunk 11 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..28]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_ev24_0 :
    m9t08_04bbaa_evBoxOk 24 ⟨100, 101, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_1 :
    m9t08_04bbaa_evBoxOk 24 ⟨101, 102, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_2 :
    m9t08_04bbaa_evBoxOk 24 ⟨102, 103, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_3 :
    m9t08_04bbaa_evBoxOk 24 ⟨103, 104, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_4 :
    m9t08_04bbaa_evBoxOk 24 ⟨104, 105, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_5 :
    m9t08_04bbaa_evBoxOk 24 ⟨105, 106, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_6 :
    m9t08_04bbaa_evBoxOk 24 ⟨106, 107, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_7 :
    m9t08_04bbaa_evBoxOk 24 ⟨107, 108, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_8 :
    m9t08_04bbaa_evBoxOk 24 ⟨108, 109, 4, 17, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_9 :
    m9t08_04bbaa_evBoxOk 24 ⟨109, 110, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_10 :
    m9t08_04bbaa_evBoxOk 24 ⟨55, 56, 2, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_11 :
    m9t08_04bbaa_evBoxOk 24 ⟨56, 57, 2, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_12 :
    m9t08_04bbaa_evBoxOk 24 ⟨57, 58, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_13 :
    m9t08_04bbaa_evBoxOk 24 ⟨58, 59, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_14 :
    m9t08_04bbaa_evBoxOk 24 ⟨59, 60, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_15 :
    m9t08_04bbaa_evBoxOk 24 ⟨60, 61, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_16 :
    m9t08_04bbaa_evBoxOk 24 ⟨61, 62, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_17 :
    m9t08_04bbaa_evBoxOk 24 ⟨62, 63, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_18 :
    m9t08_04bbaa_evBoxOk 24 ⟨63, 64, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_19 :
    m9t08_04bbaa_evBoxOk 24 ⟨64, 65, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_20 :
    m9t08_04bbaa_evBoxOk 24 ⟨65, 66, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_21 :
    m9t08_04bbaa_evBoxOk 24 ⟨33, 34, 1, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_22 :
    m9t08_04bbaa_evBoxOk 24 ⟨34, 35, 1, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_23 :
    m9t08_04bbaa_evBoxOk 24 ⟨35, 36, 1, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_24 :
    m9t08_04bbaa_evBoxOk 24 ⟨36, 37, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_25 :
    m9t08_04bbaa_evBoxOk 24 ⟨37, 38, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_26 :
    m9t08_04bbaa_evBoxOk 24 ⟨38, 39, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_27 :
    m9t08_04bbaa_evBoxOk 24 ⟨39, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_28 :
    m9t08_04bbaa_evBoxOk 24 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_29 :
    m9t08_04bbaa_evBoxOk 24 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_30 :
    m9t08_04bbaa_evBoxOk 24 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_31 :
    m9t08_04bbaa_evBoxOk 24 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_32 :
    m9t08_04bbaa_evBoxOk 24 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_33 :
    m9t08_04bbaa_evBoxOk 24 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_34 :
    m9t08_04bbaa_evBoxOk 24 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_35 :
    m9t08_04bbaa_evBoxOk 24 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_36 :
    m9t08_04bbaa_evBoxOk 24 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_37 :
    m9t08_04bbaa_evBoxOk 24 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_38 :
    m9t08_04bbaa_evBoxOk 24 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_39 :
    m9t08_04bbaa_evBoxOk 24 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_40 :
    m9t08_04bbaa_evBoxOk 24 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_41 :
    m9t08_04bbaa_evBoxOk 24 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_42 :
    m9t08_04bbaa_evBoxOk 24 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_43 :
    m9t08_04bbaa_evBoxOk 24 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_44 :
    m9t08_04bbaa_evBoxOk 24 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_45 :
    m9t08_04bbaa_evBoxOk 24 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_46 :
    m9t08_04bbaa_evBoxOk 24 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev24_47 :
    m9t08_04bbaa_evBoxOk 24 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      m9t08_04bbaa_m11Col m9t08_04bbaa_m12Col m9t08_04bbaa_m22Col
      m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      24 60 1 25 1 m9t08_04bbaa_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev24_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_ev26_0 :
    m9t08_04bbaa_evBoxOk 26 ⟨108, 109, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_1 :
    m9t08_04bbaa_evBoxOk 26 ⟨109, 110, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_2 :
    m9t08_04bbaa_evBoxOk 26 ⟨110, 111, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_3 :
    m9t08_04bbaa_evBoxOk 26 ⟨111, 112, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_4 :
    m9t08_04bbaa_evBoxOk 26 ⟨112, 113, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_5 :
    m9t08_04bbaa_evBoxOk 26 ⟨113, 114, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_6 :
    m9t08_04bbaa_evBoxOk 26 ⟨114, 115, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_7 :
    m9t08_04bbaa_evBoxOk 26 ⟨115, 116, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_8 :
    m9t08_04bbaa_evBoxOk 26 ⟨116, 117, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_9 :
    m9t08_04bbaa_evBoxOk 26 ⟨117, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_10 :
    m9t08_04bbaa_evBoxOk 26 ⟨119, 121, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_11 :
    m9t08_04bbaa_evBoxOk 26 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_12 :
    m9t08_04bbaa_evBoxOk 26 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_13 :
    m9t08_04bbaa_evBoxOk 26 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_14 :
    m9t08_04bbaa_evBoxOk 26 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_15 :
    m9t08_04bbaa_evBoxOk 26 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_16 :
    m9t08_04bbaa_evBoxOk 26 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_17 :
    m9t08_04bbaa_evBoxOk 26 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_18 :
    m9t08_04bbaa_evBoxOk 26 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_19 :
    m9t08_04bbaa_evBoxOk 26 ⟨137, 141, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_20 :
    m9t08_04bbaa_evBoxOk 26 ⟨141, 145, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_21 :
    m9t08_04bbaa_evBoxOk 26 ⟨145, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_22 :
    m9t08_04bbaa_evBoxOk 26 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_23 :
    m9t08_04bbaa_evBoxOk 26 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_24 :
    m9t08_04bbaa_evBoxOk 26 ⟨157, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_25 :
    m9t08_04bbaa_evBoxOk 26 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_26 :
    m9t08_04bbaa_evBoxOk 26 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_27 :
    m9t08_04bbaa_evBoxOk 26 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_28 :
    m9t08_04bbaa_evBoxOk 26 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_29 :
    m9t08_04bbaa_evBoxOk 26 ⟨177, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_30 :
    m9t08_04bbaa_evBoxOk 26 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_31 :
    m9t08_04bbaa_evBoxOk 26 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_32 :
    m9t08_04bbaa_evBoxOk 26 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_33 :
    m9t08_04bbaa_evBoxOk 26 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_34 :
    m9t08_04bbaa_evBoxOk 26 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_35 :
    m9t08_04bbaa_evBoxOk 26 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_36 :
    m9t08_04bbaa_evBoxOk 26 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_37 :
    m9t08_04bbaa_evBoxOk 26 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_38 :
    m9t08_04bbaa_evBoxOk 26 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_39 :
    m9t08_04bbaa_evBoxOk 26 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_40 :
    m9t08_04bbaa_evBoxOk 26 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_41 :
    m9t08_04bbaa_evBoxOk 26 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_42 :
    m9t08_04bbaa_evBoxOk 26 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev26_43 :
    m9t08_04bbaa_evBoxOk 26 ⟨233, 240, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      m9t08_04bbaa_m11Col m9t08_04bbaa_m12Col m9t08_04bbaa_m22Col
      m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      26 60 1 27 1 m9t08_04bbaa_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev26_43 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_ev28_0 :
    m9t08_04bbaa_evBoxOk 28 ⟨116, 117, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_1 :
    m9t08_04bbaa_evBoxOk 28 ⟨117, 118, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_2 :
    m9t08_04bbaa_evBoxOk 28 ⟨118, 119, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_3 :
    m9t08_04bbaa_evBoxOk 28 ⟨119, 120, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_4 :
    m9t08_04bbaa_evBoxOk 28 ⟨120, 121, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_5 :
    m9t08_04bbaa_evBoxOk 28 ⟨121, 122, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_6 :
    m9t08_04bbaa_evBoxOk 28 ⟨122, 123, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_7 :
    m9t08_04bbaa_evBoxOk 28 ⟨123, 124, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_8 :
    m9t08_04bbaa_evBoxOk 28 ⟨62, 63, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_9 :
    m9t08_04bbaa_evBoxOk 28 ⟨63, 64, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_10 :
    m9t08_04bbaa_evBoxOk 28 ⟨64, 65, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_11 :
    m9t08_04bbaa_evBoxOk 28 ⟨65, 66, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_12 :
    m9t08_04bbaa_evBoxOk 28 ⟨66, 67, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_13 :
    m9t08_04bbaa_evBoxOk 28 ⟨67, 68, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_14 :
    m9t08_04bbaa_evBoxOk 28 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_15 :
    m9t08_04bbaa_evBoxOk 28 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_16 :
    m9t08_04bbaa_evBoxOk 28 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_17 :
    m9t08_04bbaa_evBoxOk 28 ⟨71, 73, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_18 :
    m9t08_04bbaa_evBoxOk 28 ⟨73, 75, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_19 :
    m9t08_04bbaa_evBoxOk 28 ⟨75, 77, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_20 :
    m9t08_04bbaa_evBoxOk 28 ⟨77, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_21 :
    m9t08_04bbaa_evBoxOk 28 ⟨79, 81, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_22 :
    m9t08_04bbaa_evBoxOk 28 ⟨81, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_23 :
    m9t08_04bbaa_evBoxOk 28 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_24 :
    m9t08_04bbaa_evBoxOk 28 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_25 :
    m9t08_04bbaa_evBoxOk 28 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_26 :
    m9t08_04bbaa_evBoxOk 28 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_27 :
    m9t08_04bbaa_evBoxOk 28 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_28 :
    m9t08_04bbaa_evBoxOk 28 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_29 :
    m9t08_04bbaa_evBoxOk 28 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_30 :
    m9t08_04bbaa_evBoxOk 28 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_31 :
    m9t08_04bbaa_evBoxOk 28 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_32 :
    m9t08_04bbaa_evBoxOk 28 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_33 :
    m9t08_04bbaa_evBoxOk 28 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_34 :
    m9t08_04bbaa_evBoxOk 28 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_35 :
    m9t08_04bbaa_evBoxOk 28 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_36 :
    m9t08_04bbaa_evBoxOk 28 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_37 :
    m9t08_04bbaa_evBoxOk 28 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_38 :
    m9t08_04bbaa_evBoxOk 28 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_39 :
    m9t08_04bbaa_evBoxOk 28 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev28_40 :
    m9t08_04bbaa_evBoxOk 28 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      m9t08_04bbaa_m11Col m9t08_04bbaa_m12Col m9t08_04bbaa_m22Col
      m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      28 60 1 29 1 m9t08_04bbaa_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev28_40 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
