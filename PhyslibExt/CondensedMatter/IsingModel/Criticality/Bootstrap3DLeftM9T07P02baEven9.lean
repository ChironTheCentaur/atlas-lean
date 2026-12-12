/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02baCore

/-!
# Mixed Even Chunk 9 for `[0.5165,0.51675]x[1.3965,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..28]` for `m9t07p_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02ba_ev20_0 :
    m9t07p_02ba_evBoxOk 20 ⟨84, 85, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_1 :
    m9t07p_02ba_evBoxOk 20 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_2 :
    m9t07p_02ba_evBoxOk 20 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_3 :
    m9t07p_02ba_evBoxOk 20 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_4 :
    m9t07p_02ba_evBoxOk 20 ⟨88, 89, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_5 :
    m9t07p_02ba_evBoxOk 20 ⟨89, 91, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_6 :
    m9t07p_02ba_evBoxOk 20 ⟨91, 93, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_7 :
    m9t07p_02ba_evBoxOk 20 ⟨93, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_8 :
    m9t07p_02ba_evBoxOk 20 ⟨95, 97, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_9 :
    m9t07p_02ba_evBoxOk 20 ⟨97, 99, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_10 :
    m9t07p_02ba_evBoxOk 20 ⟨99, 101, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_11 :
    m9t07p_02ba_evBoxOk 20 ⟨101, 103, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_12 :
    m9t07p_02ba_evBoxOk 20 ⟨103, 105, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_13 :
    m9t07p_02ba_evBoxOk 20 ⟨105, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_14 :
    m9t07p_02ba_evBoxOk 20 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_15 :
    m9t07p_02ba_evBoxOk 20 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_16 :
    m9t07p_02ba_evBoxOk 20 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_17 :
    m9t07p_02ba_evBoxOk 20 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_18 :
    m9t07p_02ba_evBoxOk 20 ⟨115, 119, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_19 :
    m9t07p_02ba_evBoxOk 20 ⟨119, 123, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_20 :
    m9t07p_02ba_evBoxOk 20 ⟨123, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_21 :
    m9t07p_02ba_evBoxOk 20 ⟨127, 131, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_22 :
    m9t07p_02ba_evBoxOk 20 ⟨131, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_23 :
    m9t07p_02ba_evBoxOk 20 ⟨135, 139, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_24 :
    m9t07p_02ba_evBoxOk 20 ⟨139, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_25 :
    m9t07p_02ba_evBoxOk 20 ⟨143, 147, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_26 :
    m9t07p_02ba_evBoxOk 20 ⟨147, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_27 :
    m9t07p_02ba_evBoxOk 20 ⟨151, 155, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_28 :
    m9t07p_02ba_evBoxOk 20 ⟨155, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_29 :
    m9t07p_02ba_evBoxOk 20 ⟨159, 163, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_30 :
    m9t07p_02ba_evBoxOk 20 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_31 :
    m9t07p_02ba_evBoxOk 20 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_32 :
    m9t07p_02ba_evBoxOk 20 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_33 :
    m9t07p_02ba_evBoxOk 20 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_34 :
    m9t07p_02ba_evBoxOk 20 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_35 :
    m9t07p_02ba_evBoxOk 20 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev20_36 :
    m9t07p_02ba_evBoxOk 20 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07p_02ba_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_m11 m9t07p_02ba_m12 m9t07p_02ba_m22
      m9t07p_02ba_m11Col m9t07p_02ba_m12Col m9t07p_02ba_m22Col
      m9t07p_02ba_hsI m9t07p_02ba_hσI m9t07p_02ba_heI
      20 48 1 21 1 m9t07p_02ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev20_36 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_02ba_ev22_0 :
    m9t07p_02ba_evBoxOk 22 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_1 :
    m9t07p_02ba_evBoxOk 22 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_2 :
    m9t07p_02ba_evBoxOk 22 ⟨94, 95, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_3 :
    m9t07p_02ba_evBoxOk 22 ⟨95, 97, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_4 :
    m9t07p_02ba_evBoxOk 22 ⟨97, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_5 :
    m9t07p_02ba_evBoxOk 22 ⟨99, 101, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_6 :
    m9t07p_02ba_evBoxOk 22 ⟨101, 103, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_7 :
    m9t07p_02ba_evBoxOk 22 ⟨103, 105, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_8 :
    m9t07p_02ba_evBoxOk 22 ⟨105, 107, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_9 :
    m9t07p_02ba_evBoxOk 22 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_10 :
    m9t07p_02ba_evBoxOk 22 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_11 :
    m9t07p_02ba_evBoxOk 22 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_12 :
    m9t07p_02ba_evBoxOk 22 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_13 :
    m9t07p_02ba_evBoxOk 22 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_14 :
    m9t07p_02ba_evBoxOk 22 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_15 :
    m9t07p_02ba_evBoxOk 22 ⟨119, 123, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_16 :
    m9t07p_02ba_evBoxOk 22 ⟨123, 127, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_17 :
    m9t07p_02ba_evBoxOk 22 ⟨127, 131, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_18 :
    m9t07p_02ba_evBoxOk 22 ⟨131, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_19 :
    m9t07p_02ba_evBoxOk 22 ⟨135, 139, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_20 :
    m9t07p_02ba_evBoxOk 22 ⟨139, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_21 :
    m9t07p_02ba_evBoxOk 22 ⟨143, 147, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_22 :
    m9t07p_02ba_evBoxOk 22 ⟨147, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_23 :
    m9t07p_02ba_evBoxOk 22 ⟨151, 155, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_24 :
    m9t07p_02ba_evBoxOk 22 ⟨155, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_25 :
    m9t07p_02ba_evBoxOk 22 ⟨159, 163, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_26 :
    m9t07p_02ba_evBoxOk 22 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_27 :
    m9t07p_02ba_evBoxOk 22 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_28 :
    m9t07p_02ba_evBoxOk 22 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_29 :
    m9t07p_02ba_evBoxOk 22 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_30 :
    m9t07p_02ba_evBoxOk 22 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_31 :
    m9t07p_02ba_evBoxOk 22 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev22_32 :
    m9t07p_02ba_evBoxOk 22 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07p_02ba_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_m11 m9t07p_02ba_m12 m9t07p_02ba_m22
      m9t07p_02ba_m11Col m9t07p_02ba_m12Col m9t07p_02ba_m22Col
      m9t07p_02ba_hsI m9t07p_02ba_hσI m9t07p_02ba_heI
      22 48 1 23 1 m9t07p_02ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev22_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_02ba_ev24_0 :
    m9t07p_02ba_evBoxOk 24 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_1 :
    m9t07p_02ba_evBoxOk 24 ⟨101, 103, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_2 :
    m9t07p_02ba_evBoxOk 24 ⟨103, 105, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_3 :
    m9t07p_02ba_evBoxOk 24 ⟨105, 107, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_4 :
    m9t07p_02ba_evBoxOk 24 ⟨107, 109, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_5 :
    m9t07p_02ba_evBoxOk 24 ⟨109, 111, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_6 :
    m9t07p_02ba_evBoxOk 24 ⟨111, 113, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_7 :
    m9t07p_02ba_evBoxOk 24 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_8 :
    m9t07p_02ba_evBoxOk 24 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_9 :
    m9t07p_02ba_evBoxOk 24 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_10 :
    m9t07p_02ba_evBoxOk 24 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_11 :
    m9t07p_02ba_evBoxOk 24 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_12 :
    m9t07p_02ba_evBoxOk 24 ⟨123, 127, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_13 :
    m9t07p_02ba_evBoxOk 24 ⟨127, 131, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_14 :
    m9t07p_02ba_evBoxOk 24 ⟨131, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_15 :
    m9t07p_02ba_evBoxOk 24 ⟨135, 139, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_16 :
    m9t07p_02ba_evBoxOk 24 ⟨139, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_17 :
    m9t07p_02ba_evBoxOk 24 ⟨143, 147, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_18 :
    m9t07p_02ba_evBoxOk 24 ⟨147, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_19 :
    m9t07p_02ba_evBoxOk 24 ⟨151, 155, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_20 :
    m9t07p_02ba_evBoxOk 24 ⟨155, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_21 :
    m9t07p_02ba_evBoxOk 24 ⟨159, 163, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_22 :
    m9t07p_02ba_evBoxOk 24 ⟨163, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_23 :
    m9t07p_02ba_evBoxOk 24 ⟨167, 171, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_24 :
    m9t07p_02ba_evBoxOk 24 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_25 :
    m9t07p_02ba_evBoxOk 24 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_26 :
    m9t07p_02ba_evBoxOk 24 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_27 :
    m9t07p_02ba_evBoxOk 24 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev24_28 :
    m9t07p_02ba_evBoxOk 24 ⟨187, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07p_02ba_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_m11 m9t07p_02ba_m12 m9t07p_02ba_m22
      m9t07p_02ba_m11Col m9t07p_02ba_m12Col m9t07p_02ba_m22Col
      m9t07p_02ba_hsI m9t07p_02ba_hσI m9t07p_02ba_heI
      24 48 1 25 1 m9t07p_02ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev24_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_02ba_ev26_0 :
    m9t07p_02ba_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_1 :
    m9t07p_02ba_evBoxOk 26 ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_2 :
    m9t07p_02ba_evBoxOk 26 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_3 :
    m9t07p_02ba_evBoxOk 26 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_4 :
    m9t07p_02ba_evBoxOk 26 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_5 :
    m9t07p_02ba_evBoxOk 26 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_6 :
    m9t07p_02ba_evBoxOk 26 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_7 :
    m9t07p_02ba_evBoxOk 26 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_8 :
    m9t07p_02ba_evBoxOk 26 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_9 :
    m9t07p_02ba_evBoxOk 26 ⟨63, 65, 2, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_10 :
    m9t07p_02ba_evBoxOk 26 ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_11 :
    m9t07p_02ba_evBoxOk 26 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_12 :
    m9t07p_02ba_evBoxOk 26 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_13 :
    m9t07p_02ba_evBoxOk 26 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_14 :
    m9t07p_02ba_evBoxOk 26 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_15 :
    m9t07p_02ba_evBoxOk 26 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_16 :
    m9t07p_02ba_evBoxOk 26 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_17 :
    m9t07p_02ba_evBoxOk 26 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_18 :
    m9t07p_02ba_evBoxOk 26 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_19 :
    m9t07p_02ba_evBoxOk 26 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_20 :
    m9t07p_02ba_evBoxOk 26 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_21 :
    m9t07p_02ba_evBoxOk 26 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_22 :
    m9t07p_02ba_evBoxOk 26 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_23 :
    m9t07p_02ba_evBoxOk 26 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev26_24 :
    m9t07p_02ba_evBoxOk 26 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07p_02ba_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_m11 m9t07p_02ba_m12 m9t07p_02ba_m22
      m9t07p_02ba_m11Col m9t07p_02ba_m12Col m9t07p_02ba_m22Col
      m9t07p_02ba_hsI m9t07p_02ba_hσI m9t07p_02ba_heI
      26 48 1 27 1 m9t07p_02ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev26_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t07p_02ba_ev28_0 :
    m9t07p_02ba_evBoxOk 28 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_1 :
    m9t07p_02ba_evBoxOk 28 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_2 :
    m9t07p_02ba_evBoxOk 28 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_3 :
    m9t07p_02ba_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_4 :
    m9t07p_02ba_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_5 :
    m9t07p_02ba_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_6 :
    m9t07p_02ba_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_7 :
    m9t07p_02ba_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_8 :
    m9t07p_02ba_evBoxOk 28 ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_9 :
    m9t07p_02ba_evBoxOk 28 ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_10 :
    m9t07p_02ba_evBoxOk 28 ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_11 :
    m9t07p_02ba_evBoxOk 28 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_12 :
    m9t07p_02ba_evBoxOk 28 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_13 :
    m9t07p_02ba_evBoxOk 28 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_14 :
    m9t07p_02ba_evBoxOk 28 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_15 :
    m9t07p_02ba_evBoxOk 28 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_16 :
    m9t07p_02ba_evBoxOk 28 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_17 :
    m9t07p_02ba_evBoxOk 28 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_18 :
    m9t07p_02ba_evBoxOk 28 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_19 :
    m9t07p_02ba_evBoxOk 28 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_20 :
    m9t07p_02ba_evBoxOk 28 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_21 :
    m9t07p_02ba_evBoxOk 28 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_ev28_22 :
    m9t07p_02ba_evBoxOk 28 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t07p_02ba_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_m11 m9t07p_02ba_m12 m9t07p_02ba_m22
      m9t07p_02ba_m11Col m9t07p_02ba_m12Col m9t07p_02ba_m22Col
      m9t07p_02ba_hsI m9t07p_02ba_hσI m9t07p_02ba_heI
      28 48 1 29 1 m9t07p_02ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_ev28_22 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
