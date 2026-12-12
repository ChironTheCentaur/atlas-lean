/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T08R00Core

/-!
# Mixed Even Chunk 12 for `[0.516875,0.516938]x[1.398375,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..40]` for `m9t08r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08r_00_ev30_0 :
    m9t08r_00_evBoxOk 30 ⟨124, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_1 :
    m9t08r_00_evBoxOk 30 ⟨125, 126, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_2 :
    m9t08r_00_evBoxOk 30 ⟨126, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_3 :
    m9t08r_00_evBoxOk 30 ⟨127, 128, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_4 :
    m9t08r_00_evBoxOk 30 ⟨128, 129, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_5 :
    m9t08r_00_evBoxOk 30 ⟨129, 130, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_6 :
    m9t08r_00_evBoxOk 30 ⟨130, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_7 :
    m9t08r_00_evBoxOk 30 ⟨131, 133, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_8 :
    m9t08r_00_evBoxOk 30 ⟨133, 135, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_9 :
    m9t08r_00_evBoxOk 30 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_10 :
    m9t08r_00_evBoxOk 30 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_11 :
    m9t08r_00_evBoxOk 30 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_12 :
    m9t08r_00_evBoxOk 30 ⟨141, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_13 :
    m9t08r_00_evBoxOk 30 ⟨143, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_14 :
    m9t08r_00_evBoxOk 30 ⟨145, 147, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_15 :
    m9t08r_00_evBoxOk 30 ⟨147, 151, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_16 :
    m9t08r_00_evBoxOk 30 ⟨151, 155, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_17 :
    m9t08r_00_evBoxOk 30 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_18 :
    m9t08r_00_evBoxOk 30 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_19 :
    m9t08r_00_evBoxOk 30 ⟨163, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_20 :
    m9t08r_00_evBoxOk 30 ⟨167, 171, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_21 :
    m9t08r_00_evBoxOk 30 ⟨171, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_22 :
    m9t08r_00_evBoxOk 30 ⟨175, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_23 :
    m9t08r_00_evBoxOk 30 ⟨179, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_24 :
    m9t08r_00_evBoxOk 30 ⟨183, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_25 :
    m9t08r_00_evBoxOk 30 ⟨187, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_26 :
    m9t08r_00_evBoxOk 30 ⟨191, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_27 :
    m9t08r_00_evBoxOk 30 ⟨195, 199, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_28 :
    m9t08r_00_evBoxOk 30 ⟨199, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_29 :
    m9t08r_00_evBoxOk 30 ⟨203, 207, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_30 :
    m9t08r_00_evBoxOk 30 ⟨207, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_31 :
    m9t08r_00_evBoxOk 30 ⟨211, 215, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_32 :
    m9t08r_00_evBoxOk 30 ⟨215, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_33 :
    m9t08r_00_evBoxOk 30 ⟨219, 223, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_34 :
    m9t08r_00_evBoxOk 30 ⟨223, 227, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_35 :
    m9t08r_00_evBoxOk 30 ⟨227, 231, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_36 :
    m9t08r_00_evBoxOk 30 ⟨231, 235, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev30_37 :
    m9t08r_00_evBoxOk 30 ⟨235, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08r_00_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_m11 m9t08r_00_m12 m9t08r_00_m22
      m9t08r_00_m11Col m9t08r_00_m12Col m9t08r_00_m22Col
      m9t08r_00_hsI m9t08r_00_hσI m9t08r_00_heI
      30 60 1 31 1 m9t08r_00_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev30_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_ev32_0 :
    m9t08r_00_evBoxOk 32 ⟨66, 67, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_1 :
    m9t08r_00_evBoxOk 32 ⟨67, 68, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_2 :
    m9t08r_00_evBoxOk 32 ⟨136, 137, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_3 :
    m9t08r_00_evBoxOk 32 ⟨137, 139, 4, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_4 :
    m9t08r_00_evBoxOk 32 ⟨139, 141, 4, 13, 6, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_5 :
    m9t08r_00_evBoxOk 32 ⟨141, 143, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_6 :
    m9t08r_00_evBoxOk 32 ⟨143, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_7 :
    m9t08r_00_evBoxOk 32 ⟨145, 147, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_8 :
    m9t08r_00_evBoxOk 32 ⟨147, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_9 :
    m9t08r_00_evBoxOk 32 ⟨149, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_10 :
    m9t08r_00_evBoxOk 32 ⟨151, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_11 :
    m9t08r_00_evBoxOk 32 ⟨153, 157, 4, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_12 :
    m9t08r_00_evBoxOk 32 ⟨157, 161, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_13 :
    m9t08r_00_evBoxOk 32 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_14 :
    m9t08r_00_evBoxOk 32 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_15 :
    m9t08r_00_evBoxOk 32 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_16 :
    m9t08r_00_evBoxOk 32 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_17 :
    m9t08r_00_evBoxOk 32 ⟨177, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_18 :
    m9t08r_00_evBoxOk 32 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_19 :
    m9t08r_00_evBoxOk 32 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_20 :
    m9t08r_00_evBoxOk 32 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_21 :
    m9t08r_00_evBoxOk 32 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_22 :
    m9t08r_00_evBoxOk 32 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_23 :
    m9t08r_00_evBoxOk 32 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_24 :
    m9t08r_00_evBoxOk 32 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_25 :
    m9t08r_00_evBoxOk 32 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_26 :
    m9t08r_00_evBoxOk 32 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_27 :
    m9t08r_00_evBoxOk 32 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_28 :
    m9t08r_00_evBoxOk 32 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_29 :
    m9t08r_00_evBoxOk 32 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_30 :
    m9t08r_00_evBoxOk 32 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_31 :
    m9t08r_00_evBoxOk 32 ⟨466, 473, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev32_32 :
    m9t08r_00_evBoxOk 32 ⟨473, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08r_00_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_m11 m9t08r_00_m12 m9t08r_00_m22
      m9t08r_00_m11Col m9t08r_00_m12Col m9t08r_00_m22Col
      m9t08r_00_hsI m9t08r_00_hσI m9t08r_00_heI
      32 60 1 33 1 m9t08r_00_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev32_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_ev34_0 :
    m9t08r_00_evBoxOk 34 ⟨70, 71, 2, 13, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_1 :
    m9t08r_00_evBoxOk 34 ⟨71, 72, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_2 :
    m9t08r_00_evBoxOk 34 ⟨72, 73, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_3 :
    m9t08r_00_evBoxOk 34 ⟨73, 74, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_4 :
    m9t08r_00_evBoxOk 34 ⟨74, 75, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_5 :
    m9t08r_00_evBoxOk 34 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_6 :
    m9t08r_00_evBoxOk 34 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_7 :
    m9t08r_00_evBoxOk 34 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_8 :
    m9t08r_00_evBoxOk 34 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_9 :
    m9t08r_00_evBoxOk 34 ⟨79, 80, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_10 :
    m9t08r_00_evBoxOk 34 ⟨40, 41, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_11 :
    m9t08r_00_evBoxOk 34 ⟨41, 42, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_12 :
    m9t08r_00_evBoxOk 34 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_13 :
    m9t08r_00_evBoxOk 34 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_14 :
    m9t08r_00_evBoxOk 34 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_15 :
    m9t08r_00_evBoxOk 34 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_16 :
    m9t08r_00_evBoxOk 34 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_17 :
    m9t08r_00_evBoxOk 34 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_18 :
    m9t08r_00_evBoxOk 34 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_19 :
    m9t08r_00_evBoxOk 34 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_20 :
    m9t08r_00_evBoxOk 34 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_21 :
    m9t08r_00_evBoxOk 34 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_22 :
    m9t08r_00_evBoxOk 34 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_23 :
    m9t08r_00_evBoxOk 34 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_24 :
    m9t08r_00_evBoxOk 34 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_25 :
    m9t08r_00_evBoxOk 34 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_26 :
    m9t08r_00_evBoxOk 34 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_27 :
    m9t08r_00_evBoxOk 34 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_28 :
    m9t08r_00_evBoxOk 34 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev34_29 :
    m9t08r_00_evBoxOk 34 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08r_00_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_m11 m9t08r_00_m12 m9t08r_00_m22
      m9t08r_00_m11Col m9t08r_00_m12Col m9t08r_00_m22Col
      m9t08r_00_hsI m9t08r_00_hσI m9t08r_00_heI
      34 60 1 35 1 m9t08r_00_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev34_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_ev36_0 :
    m9t08r_00_evBoxOk 36 ⟨74, 75, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_1 :
    m9t08r_00_evBoxOk 36 ⟨75, 76, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_2 :
    m9t08r_00_evBoxOk 36 ⟨76, 77, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_3 :
    m9t08r_00_evBoxOk 36 ⟨77, 78, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_4 :
    m9t08r_00_evBoxOk 36 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_5 :
    m9t08r_00_evBoxOk 36 ⟨79, 80, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_6 :
    m9t08r_00_evBoxOk 36 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_7 :
    m9t08r_00_evBoxOk 36 ⟨81, 82, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_8 :
    m9t08r_00_evBoxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_9 :
    m9t08r_00_evBoxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_10 :
    m9t08r_00_evBoxOk 36 ⟨42, 43, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_11 :
    m9t08r_00_evBoxOk 36 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_12 :
    m9t08r_00_evBoxOk 36 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_13 :
    m9t08r_00_evBoxOk 36 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_14 :
    m9t08r_00_evBoxOk 36 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_15 :
    m9t08r_00_evBoxOk 36 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_16 :
    m9t08r_00_evBoxOk 36 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_17 :
    m9t08r_00_evBoxOk 36 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_18 :
    m9t08r_00_evBoxOk 36 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_19 :
    m9t08r_00_evBoxOk 36 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_20 :
    m9t08r_00_evBoxOk 36 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_21 :
    m9t08r_00_evBoxOk 36 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_22 :
    m9t08r_00_evBoxOk 36 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_23 :
    m9t08r_00_evBoxOk 36 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_24 :
    m9t08r_00_evBoxOk 36 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_25 :
    m9t08r_00_evBoxOk 36 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_26 :
    m9t08r_00_evBoxOk 36 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev36_27 :
    m9t08r_00_evBoxOk 36 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08r_00_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_m11 m9t08r_00_m12 m9t08r_00_m22
      m9t08r_00_m11Col m9t08r_00_m12Col m9t08r_00_m22Col
      m9t08r_00_hsI m9t08r_00_hσI m9t08r_00_heI
      36 60 1 37 1 m9t08r_00_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev36_27 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_ev38_0 :
    m9t08r_00_evBoxOk 38 ⟨78, 79, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_1 :
    m9t08r_00_evBoxOk 38 ⟨79, 80, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_2 :
    m9t08r_00_evBoxOk 38 ⟨80, 81, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_3 :
    m9t08r_00_evBoxOk 38 ⟨81, 82, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_4 :
    m9t08r_00_evBoxOk 38 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_5 :
    m9t08r_00_evBoxOk 38 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_6 :
    m9t08r_00_evBoxOk 38 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_7 :
    m9t08r_00_evBoxOk 38 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_8 :
    m9t08r_00_evBoxOk 38 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_9 :
    m9t08r_00_evBoxOk 38 ⟨87, 89, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_10 :
    m9t08r_00_evBoxOk 38 ⟨89, 91, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_11 :
    m9t08r_00_evBoxOk 38 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_12 :
    m9t08r_00_evBoxOk 38 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_13 :
    m9t08r_00_evBoxOk 38 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_14 :
    m9t08r_00_evBoxOk 38 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_15 :
    m9t08r_00_evBoxOk 38 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_16 :
    m9t08r_00_evBoxOk 38 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_17 :
    m9t08r_00_evBoxOk 38 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_18 :
    m9t08r_00_evBoxOk 38 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_19 :
    m9t08r_00_evBoxOk 38 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_20 :
    m9t08r_00_evBoxOk 38 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_21 :
    m9t08r_00_evBoxOk 38 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_22 :
    m9t08r_00_evBoxOk 38 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_23 :
    m9t08r_00_evBoxOk 38 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev38_24 :
    m9t08r_00_evBoxOk 38 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08r_00_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_m11 m9t08r_00_m12 m9t08r_00_m22
      m9t08r_00_m11Col m9t08r_00_m12Col m9t08r_00_m22Col
      m9t08r_00_hsI m9t08r_00_hσI m9t08r_00_heI
      38 60 1 39 1 m9t08r_00_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev38_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_ev40_0 :
    m9t08r_00_evBoxOk 40 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_1 :
    m9t08r_00_evBoxOk 40 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_2 :
    m9t08r_00_evBoxOk 40 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_3 :
    m9t08r_00_evBoxOk 40 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_4 :
    m9t08r_00_evBoxOk 40 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_5 :
    m9t08r_00_evBoxOk 40 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_6 :
    m9t08r_00_evBoxOk 40 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_7 :
    m9t08r_00_evBoxOk 40 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_8 :
    m9t08r_00_evBoxOk 40 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_9 :
    m9t08r_00_evBoxOk 40 ⟨91, 93, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_10 :
    m9t08r_00_evBoxOk 40 ⟨93, 95, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_11 :
    m9t08r_00_evBoxOk 40 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_12 :
    m9t08r_00_evBoxOk 40 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_13 :
    m9t08r_00_evBoxOk 40 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_14 :
    m9t08r_00_evBoxOk 40 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_15 :
    m9t08r_00_evBoxOk 40 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_16 :
    m9t08r_00_evBoxOk 40 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_17 :
    m9t08r_00_evBoxOk 40 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_18 :
    m9t08r_00_evBoxOk 40 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_19 :
    m9t08r_00_evBoxOk 40 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_20 :
    m9t08r_00_evBoxOk 40 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_21 :
    m9t08r_00_evBoxOk 40 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08r_00_ev40_22 :
    m9t08r_00_evBoxOk 40 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9t08r_00_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_m11 m9t08r_00_m12 m9t08r_00_m22
      m9t08r_00_m11Col m9t08r_00_m12Col m9t08r_00_m22Col
      m9t08r_00_hsI m9t08r_00_hσI m9t08r_00_heI
      40 60 1 41 1 m9t08r_00_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_ev40_22 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
