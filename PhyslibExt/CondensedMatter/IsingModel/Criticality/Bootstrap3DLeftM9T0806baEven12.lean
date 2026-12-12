/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore

/-!
# Mixed Even Chunk 12 for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..30]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_ev26_0 :
    m9t08_06ba_evBoxOk 26 ⟨108, 109, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_1 :
    m9t08_06ba_evBoxOk 26 ⟨109, 110, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_2 :
    m9t08_06ba_evBoxOk 26 ⟨110, 111, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_3 :
    m9t08_06ba_evBoxOk 26 ⟨111, 112, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_4 :
    m9t08_06ba_evBoxOk 26 ⟨112, 113, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_5 :
    m9t08_06ba_evBoxOk 26 ⟨113, 114, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_6 :
    m9t08_06ba_evBoxOk 26 ⟨114, 115, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_7 :
    m9t08_06ba_evBoxOk 26 ⟨115, 116, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_8 :
    m9t08_06ba_evBoxOk 26 ⟨116, 117, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_9 :
    m9t08_06ba_evBoxOk 26 ⟨117, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_10 :
    m9t08_06ba_evBoxOk 26 ⟨119, 121, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_11 :
    m9t08_06ba_evBoxOk 26 ⟨121, 123, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_12 :
    m9t08_06ba_evBoxOk 26 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_13 :
    m9t08_06ba_evBoxOk 26 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_14 :
    m9t08_06ba_evBoxOk 26 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_15 :
    m9t08_06ba_evBoxOk 26 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_16 :
    m9t08_06ba_evBoxOk 26 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_17 :
    m9t08_06ba_evBoxOk 26 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_18 :
    m9t08_06ba_evBoxOk 26 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_19 :
    m9t08_06ba_evBoxOk 26 ⟨137, 141, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_20 :
    m9t08_06ba_evBoxOk 26 ⟨141, 145, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_21 :
    m9t08_06ba_evBoxOk 26 ⟨145, 149, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_22 :
    m9t08_06ba_evBoxOk 26 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_23 :
    m9t08_06ba_evBoxOk 26 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_24 :
    m9t08_06ba_evBoxOk 26 ⟨157, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_25 :
    m9t08_06ba_evBoxOk 26 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_26 :
    m9t08_06ba_evBoxOk 26 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_27 :
    m9t08_06ba_evBoxOk 26 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_28 :
    m9t08_06ba_evBoxOk 26 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_29 :
    m9t08_06ba_evBoxOk 26 ⟨177, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_30 :
    m9t08_06ba_evBoxOk 26 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_31 :
    m9t08_06ba_evBoxOk 26 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_32 :
    m9t08_06ba_evBoxOk 26 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_33 :
    m9t08_06ba_evBoxOk 26 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_34 :
    m9t08_06ba_evBoxOk 26 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_35 :
    m9t08_06ba_evBoxOk 26 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_36 :
    m9t08_06ba_evBoxOk 26 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_37 :
    m9t08_06ba_evBoxOk 26 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_38 :
    m9t08_06ba_evBoxOk 26 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_39 :
    m9t08_06ba_evBoxOk 26 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_40 :
    m9t08_06ba_evBoxOk 26 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_41 :
    m9t08_06ba_evBoxOk 26 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_42 :
    m9t08_06ba_evBoxOk 26 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev26_43 :
    m9t08_06ba_evBoxOk 26 ⟨233, 240, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m9t08_06ba_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      26 60 1 27 1 m9t08_06ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev26_43 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_ev28_0 :
    m9t08_06ba_evBoxOk 28 ⟨116, 117, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_1 :
    m9t08_06ba_evBoxOk 28 ⟨117, 118, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_2 :
    m9t08_06ba_evBoxOk 28 ⟨118, 119, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_3 :
    m9t08_06ba_evBoxOk 28 ⟨119, 120, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_4 :
    m9t08_06ba_evBoxOk 28 ⟨120, 121, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_5 :
    m9t08_06ba_evBoxOk 28 ⟨121, 122, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_6 :
    m9t08_06ba_evBoxOk 28 ⟨122, 123, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_7 :
    m9t08_06ba_evBoxOk 28 ⟨123, 124, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_8 :
    m9t08_06ba_evBoxOk 28 ⟨62, 63, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_9 :
    m9t08_06ba_evBoxOk 28 ⟨63, 64, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_10 :
    m9t08_06ba_evBoxOk 28 ⟨64, 65, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_11 :
    m9t08_06ba_evBoxOk 28 ⟨65, 66, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_12 :
    m9t08_06ba_evBoxOk 28 ⟨66, 67, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_13 :
    m9t08_06ba_evBoxOk 28 ⟨67, 68, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_14 :
    m9t08_06ba_evBoxOk 28 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_15 :
    m9t08_06ba_evBoxOk 28 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_16 :
    m9t08_06ba_evBoxOk 28 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_17 :
    m9t08_06ba_evBoxOk 28 ⟨71, 73, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_18 :
    m9t08_06ba_evBoxOk 28 ⟨73, 75, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_19 :
    m9t08_06ba_evBoxOk 28 ⟨75, 77, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_20 :
    m9t08_06ba_evBoxOk 28 ⟨77, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_21 :
    m9t08_06ba_evBoxOk 28 ⟨79, 81, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_22 :
    m9t08_06ba_evBoxOk 28 ⟨81, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_23 :
    m9t08_06ba_evBoxOk 28 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_24 :
    m9t08_06ba_evBoxOk 28 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_25 :
    m9t08_06ba_evBoxOk 28 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_26 :
    m9t08_06ba_evBoxOk 28 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_27 :
    m9t08_06ba_evBoxOk 28 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_28 :
    m9t08_06ba_evBoxOk 28 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_29 :
    m9t08_06ba_evBoxOk 28 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_30 :
    m9t08_06ba_evBoxOk 28 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_31 :
    m9t08_06ba_evBoxOk 28 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_32 :
    m9t08_06ba_evBoxOk 28 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_33 :
    m9t08_06ba_evBoxOk 28 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_34 :
    m9t08_06ba_evBoxOk 28 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_35 :
    m9t08_06ba_evBoxOk 28 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_36 :
    m9t08_06ba_evBoxOk 28 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_37 :
    m9t08_06ba_evBoxOk 28 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_38 :
    m9t08_06ba_evBoxOk 28 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_39 :
    m9t08_06ba_evBoxOk 28 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev28_40 :
    m9t08_06ba_evBoxOk 28 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_06ba_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      28 60 1 29 1 m9t08_06ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev28_40 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_ev30_0 :
    m9t08_06ba_evBoxOk 30 ⟨124, 125, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_1 :
    m9t08_06ba_evBoxOk 30 ⟨125, 126, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_2 :
    m9t08_06ba_evBoxOk 30 ⟨126, 127, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_3 :
    m9t08_06ba_evBoxOk 30 ⟨127, 128, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_4 :
    m9t08_06ba_evBoxOk 30 ⟨128, 129, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_5 :
    m9t08_06ba_evBoxOk 30 ⟨129, 130, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_6 :
    m9t08_06ba_evBoxOk 30 ⟨130, 131, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_7 :
    m9t08_06ba_evBoxOk 30 ⟨131, 133, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_8 :
    m9t08_06ba_evBoxOk 30 ⟨133, 135, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_9 :
    m9t08_06ba_evBoxOk 30 ⟨135, 137, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_10 :
    m9t08_06ba_evBoxOk 30 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_11 :
    m9t08_06ba_evBoxOk 30 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_12 :
    m9t08_06ba_evBoxOk 30 ⟨141, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_13 :
    m9t08_06ba_evBoxOk 30 ⟨143, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_14 :
    m9t08_06ba_evBoxOk 30 ⟨145, 147, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_15 :
    m9t08_06ba_evBoxOk 30 ⟨147, 151, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_16 :
    m9t08_06ba_evBoxOk 30 ⟨151, 155, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_17 :
    m9t08_06ba_evBoxOk 30 ⟨155, 159, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_18 :
    m9t08_06ba_evBoxOk 30 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_19 :
    m9t08_06ba_evBoxOk 30 ⟨163, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_20 :
    m9t08_06ba_evBoxOk 30 ⟨167, 171, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_21 :
    m9t08_06ba_evBoxOk 30 ⟨171, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_22 :
    m9t08_06ba_evBoxOk 30 ⟨175, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_23 :
    m9t08_06ba_evBoxOk 30 ⟨179, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_24 :
    m9t08_06ba_evBoxOk 30 ⟨183, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_25 :
    m9t08_06ba_evBoxOk 30 ⟨187, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_26 :
    m9t08_06ba_evBoxOk 30 ⟨191, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_27 :
    m9t08_06ba_evBoxOk 30 ⟨195, 199, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_28 :
    m9t08_06ba_evBoxOk 30 ⟨199, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_29 :
    m9t08_06ba_evBoxOk 30 ⟨203, 207, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_30 :
    m9t08_06ba_evBoxOk 30 ⟨207, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_31 :
    m9t08_06ba_evBoxOk 30 ⟨211, 215, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_32 :
    m9t08_06ba_evBoxOk 30 ⟨215, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_33 :
    m9t08_06ba_evBoxOk 30 ⟨219, 223, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_34 :
    m9t08_06ba_evBoxOk 30 ⟨223, 227, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_35 :
    m9t08_06ba_evBoxOk 30 ⟨227, 231, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_36 :
    m9t08_06ba_evBoxOk 30 ⟨231, 235, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev30_37 :
    m9t08_06ba_evBoxOk 30 ⟨235, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08_06ba_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      30 60 1 31 1 m9t08_06ba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev30_37 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
