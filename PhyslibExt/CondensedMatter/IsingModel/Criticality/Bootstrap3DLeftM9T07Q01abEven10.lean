/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q01abCore

/-!
# Mixed Even Chunk 10 for `[0.51525,0.5155]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..28]` for `m9t07q_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_01ab_ev22_0 :
    m9t07q_01ab_evBoxOk 22 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_1 :
    m9t07q_01ab_evBoxOk 22 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_2 :
    m9t07q_01ab_evBoxOk 22 ⟨94, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_3 :
    m9t07q_01ab_evBoxOk 22 ⟨95, 96, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_4 :
    m9t07q_01ab_evBoxOk 22 ⟨96, 97, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_5 :
    m9t07q_01ab_evBoxOk 22 ⟨97, 98, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_6 :
    m9t07q_01ab_evBoxOk 22 ⟨98, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_7 :
    m9t07q_01ab_evBoxOk 22 ⟨99, 100, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_8 :
    m9t07q_01ab_evBoxOk 22 ⟨100, 101, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_9 :
    m9t07q_01ab_evBoxOk 22 ⟨101, 103, 4, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_10 :
    m9t07q_01ab_evBoxOk 22 ⟨103, 105, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_11 :
    m9t07q_01ab_evBoxOk 22 ⟨105, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_12 :
    m9t07q_01ab_evBoxOk 22 ⟨107, 109, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_13 :
    m9t07q_01ab_evBoxOk 22 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_14 :
    m9t07q_01ab_evBoxOk 22 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_15 :
    m9t07q_01ab_evBoxOk 22 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_16 :
    m9t07q_01ab_evBoxOk 22 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_17 :
    m9t07q_01ab_evBoxOk 22 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_18 :
    m9t07q_01ab_evBoxOk 22 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_19 :
    m9t07q_01ab_evBoxOk 22 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_20 :
    m9t07q_01ab_evBoxOk 22 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_21 :
    m9t07q_01ab_evBoxOk 22 ⟨125, 129, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_22 :
    m9t07q_01ab_evBoxOk 22 ⟨129, 133, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_23 :
    m9t07q_01ab_evBoxOk 22 ⟨133, 137, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_24 :
    m9t07q_01ab_evBoxOk 22 ⟨137, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_25 :
    m9t07q_01ab_evBoxOk 22 ⟨141, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_26 :
    m9t07q_01ab_evBoxOk 22 ⟨145, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_27 :
    m9t07q_01ab_evBoxOk 22 ⟨149, 153, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_28 :
    m9t07q_01ab_evBoxOk 22 ⟨153, 157, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_29 :
    m9t07q_01ab_evBoxOk 22 ⟨157, 161, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_30 :
    m9t07q_01ab_evBoxOk 22 ⟨161, 165, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_31 :
    m9t07q_01ab_evBoxOk 22 ⟨165, 169, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_32 :
    m9t07q_01ab_evBoxOk 22 ⟨169, 173, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_33 :
    m9t07q_01ab_evBoxOk 22 ⟨173, 177, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_34 :
    m9t07q_01ab_evBoxOk 22 ⟨177, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_35 :
    m9t07q_01ab_evBoxOk 22 ⟨181, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_36 :
    m9t07q_01ab_evBoxOk 22 ⟨370, 377, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev22_37 :
    m9t07q_01ab_evBoxOk 22 ⟨377, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07q_01ab_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_m11 m9t07q_01ab_m12 m9t07q_01ab_m22
      m9t07q_01ab_m11Col m9t07q_01ab_m12Col m9t07q_01ab_m22Col
      m9t07q_01ab_hsI m9t07q_01ab_hσI m9t07q_01ab_heI
      22 48 1 23 1 m9t07q_01ab_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev22_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07q_01ab_ev24_0 :
    m9t07q_01ab_evBoxOk 24 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_1 :
    m9t07q_01ab_evBoxOk 24 ⟨101, 102, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_2 :
    m9t07q_01ab_evBoxOk 24 ⟨102, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_3 :
    m9t07q_01ab_evBoxOk 24 ⟨103, 104, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_4 :
    m9t07q_01ab_evBoxOk 24 ⟨104, 105, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_5 :
    m9t07q_01ab_evBoxOk 24 ⟨105, 107, 4, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_6 :
    m9t07q_01ab_evBoxOk 24 ⟨107, 109, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_7 :
    m9t07q_01ab_evBoxOk 24 ⟨109, 111, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_8 :
    m9t07q_01ab_evBoxOk 24 ⟨111, 113, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_9 :
    m9t07q_01ab_evBoxOk 24 ⟨113, 115, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_10 :
    m9t07q_01ab_evBoxOk 24 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_11 :
    m9t07q_01ab_evBoxOk 24 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_12 :
    m9t07q_01ab_evBoxOk 24 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_13 :
    m9t07q_01ab_evBoxOk 24 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_14 :
    m9t07q_01ab_evBoxOk 24 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_15 :
    m9t07q_01ab_evBoxOk 24 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_16 :
    m9t07q_01ab_evBoxOk 24 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_17 :
    m9t07q_01ab_evBoxOk 24 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_18 :
    m9t07q_01ab_evBoxOk 24 ⟨131, 135, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_19 :
    m9t07q_01ab_evBoxOk 24 ⟨135, 139, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_20 :
    m9t07q_01ab_evBoxOk 24 ⟨139, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_21 :
    m9t07q_01ab_evBoxOk 24 ⟨143, 147, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_22 :
    m9t07q_01ab_evBoxOk 24 ⟨147, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_23 :
    m9t07q_01ab_evBoxOk 24 ⟨151, 155, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_24 :
    m9t07q_01ab_evBoxOk 24 ⟨155, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_25 :
    m9t07q_01ab_evBoxOk 24 ⟨159, 163, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_26 :
    m9t07q_01ab_evBoxOk 24 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_27 :
    m9t07q_01ab_evBoxOk 24 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_28 :
    m9t07q_01ab_evBoxOk 24 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_29 :
    m9t07q_01ab_evBoxOk 24 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_30 :
    m9t07q_01ab_evBoxOk 24 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_31 :
    m9t07q_01ab_evBoxOk 24 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev24_32 :
    m9t07q_01ab_evBoxOk 24 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07q_01ab_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_m11 m9t07q_01ab_m12 m9t07q_01ab_m22
      m9t07q_01ab_m11Col m9t07q_01ab_m12Col m9t07q_01ab_m22Col
      m9t07q_01ab_hsI m9t07q_01ab_hσI m9t07q_01ab_heI
      24 48 1 25 1 m9t07q_01ab_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev24_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07q_01ab_ev26_0 :
    m9t07q_01ab_evBoxOk 26 ⟨108, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_1 :
    m9t07q_01ab_evBoxOk 26 ⟨109, 111, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_2 :
    m9t07q_01ab_evBoxOk 26 ⟨111, 113, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_3 :
    m9t07q_01ab_evBoxOk 26 ⟨113, 115, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_4 :
    m9t07q_01ab_evBoxOk 26 ⟨115, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_5 :
    m9t07q_01ab_evBoxOk 26 ⟨117, 119, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_6 :
    m9t07q_01ab_evBoxOk 26 ⟨119, 121, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_7 :
    m9t07q_01ab_evBoxOk 26 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_8 :
    m9t07q_01ab_evBoxOk 26 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_9 :
    m9t07q_01ab_evBoxOk 26 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_10 :
    m9t07q_01ab_evBoxOk 26 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_11 :
    m9t07q_01ab_evBoxOk 26 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_12 :
    m9t07q_01ab_evBoxOk 26 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_13 :
    m9t07q_01ab_evBoxOk 26 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_14 :
    m9t07q_01ab_evBoxOk 26 ⟨135, 139, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_15 :
    m9t07q_01ab_evBoxOk 26 ⟨139, 143, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_16 :
    m9t07q_01ab_evBoxOk 26 ⟨143, 147, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_17 :
    m9t07q_01ab_evBoxOk 26 ⟨147, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_18 :
    m9t07q_01ab_evBoxOk 26 ⟨151, 155, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_19 :
    m9t07q_01ab_evBoxOk 26 ⟨155, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_20 :
    m9t07q_01ab_evBoxOk 26 ⟨159, 163, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_21 :
    m9t07q_01ab_evBoxOk 26 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_22 :
    m9t07q_01ab_evBoxOk 26 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_23 :
    m9t07q_01ab_evBoxOk 26 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_24 :
    m9t07q_01ab_evBoxOk 26 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_25 :
    m9t07q_01ab_evBoxOk 26 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_26 :
    m9t07q_01ab_evBoxOk 26 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev26_27 :
    m9t07q_01ab_evBoxOk 26 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07q_01ab_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_m11 m9t07q_01ab_m12 m9t07q_01ab_m22
      m9t07q_01ab_m11Col m9t07q_01ab_m12Col m9t07q_01ab_m22Col
      m9t07q_01ab_hsI m9t07q_01ab_hσI m9t07q_01ab_heI
      26 48 1 27 1 m9t07q_01ab_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev26_27 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07q_01ab_ev28_0 :
    m9t07q_01ab_evBoxOk 28 ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_1 :
    m9t07q_01ab_evBoxOk 28 ⟨59, 60, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_2 :
    m9t07q_01ab_evBoxOk 28 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_3 :
    m9t07q_01ab_evBoxOk 28 ⟨61, 62, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_4 :
    m9t07q_01ab_evBoxOk 28 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_5 :
    m9t07q_01ab_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_6 :
    m9t07q_01ab_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_7 :
    m9t07q_01ab_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_8 :
    m9t07q_01ab_evBoxOk 28 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_9 :
    m9t07q_01ab_evBoxOk 28 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_10 :
    m9t07q_01ab_evBoxOk 28 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_11 :
    m9t07q_01ab_evBoxOk 28 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_12 :
    m9t07q_01ab_evBoxOk 28 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_13 :
    m9t07q_01ab_evBoxOk 28 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_14 :
    m9t07q_01ab_evBoxOk 28 ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_15 :
    m9t07q_01ab_evBoxOk 28 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_16 :
    m9t07q_01ab_evBoxOk 28 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_17 :
    m9t07q_01ab_evBoxOk 28 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_18 :
    m9t07q_01ab_evBoxOk 28 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_19 :
    m9t07q_01ab_evBoxOk 28 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_20 :
    m9t07q_01ab_evBoxOk 28 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_21 :
    m9t07q_01ab_evBoxOk 28 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_22 :
    m9t07q_01ab_evBoxOk 28 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_23 :
    m9t07q_01ab_evBoxOk 28 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01ab_ev28_24 :
    m9t07q_01ab_evBoxOk 28 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07q_01ab_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01ab_m11 m9t07q_01ab_m12 m9t07q_01ab_m22
      m9t07q_01ab_m11Col m9t07q_01ab_m12Col m9t07q_01ab_m22Col
      m9t07q_01ab_hsI m9t07q_01ab_hσI m9t07q_01ab_heI
      28 48 1 29 1 m9t07q_01ab_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01ab_ev28_24 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
