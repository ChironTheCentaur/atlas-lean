/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06baCore

/-!
# Mixed Even Chunk 12 for `[0.5165,0.51675]x[1.377,1.3775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..38]` for `m9sc_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06ba_ev26_0 :
    m9sc_06ba_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_1 :
    m9sc_06ba_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_2 :
    m9sc_06ba_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_3 :
    m9sc_06ba_evBoxOk 26 ⟨57, 58, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_4 :
    m9sc_06ba_evBoxOk 26 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_5 :
    m9sc_06ba_evBoxOk 26 ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_6 :
    m9sc_06ba_evBoxOk 26 ⟨60, 61, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_7 :
    m9sc_06ba_evBoxOk 26 ⟨61, 62, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_8 :
    m9sc_06ba_evBoxOk 26 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_9 :
    m9sc_06ba_evBoxOk 26 ⟨63, 64, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_10 :
    m9sc_06ba_evBoxOk 26 ⟨64, 65, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_11 :
    m9sc_06ba_evBoxOk 26 ⟨65, 66, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_12 :
    m9sc_06ba_evBoxOk 26 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_13 :
    m9sc_06ba_evBoxOk 26 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_14 :
    m9sc_06ba_evBoxOk 26 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_15 :
    m9sc_06ba_evBoxOk 26 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_16 :
    m9sc_06ba_evBoxOk 26 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_17 :
    m9sc_06ba_evBoxOk 26 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_18 :
    m9sc_06ba_evBoxOk 26 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_19 :
    m9sc_06ba_evBoxOk 26 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_20 :
    m9sc_06ba_evBoxOk 26 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_21 :
    m9sc_06ba_evBoxOk 26 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_22 :
    m9sc_06ba_evBoxOk 26 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_23 :
    m9sc_06ba_evBoxOk 26 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_24 :
    m9sc_06ba_evBoxOk 26 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_25 :
    m9sc_06ba_evBoxOk 26 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_26 :
    m9sc_06ba_evBoxOk 26 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_27 :
    m9sc_06ba_evBoxOk 26 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_28 :
    m9sc_06ba_evBoxOk 26 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_29 :
    m9sc_06ba_evBoxOk 26 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_30 :
    m9sc_06ba_evBoxOk 26 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_31 :
    m9sc_06ba_evBoxOk 26 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_32 :
    m9sc_06ba_evBoxOk 26 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_33 :
    m9sc_06ba_evBoxOk 26 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_34 :
    m9sc_06ba_evBoxOk 26 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_35 :
    m9sc_06ba_evBoxOk 26 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_36 :
    m9sc_06ba_evBoxOk 26 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_37 :
    m9sc_06ba_evBoxOk 26 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_38 :
    m9sc_06ba_evBoxOk 26 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_39 :
    m9sc_06ba_evBoxOk 26 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_40 :
    m9sc_06ba_evBoxOk 26 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev26_41 :
    m9sc_06ba_evBoxOk 26 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      26 48 1 27 1 m9sc_06ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev26_41 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev28_0 :
    m9sc_06ba_evBoxOk 28 ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_1 :
    m9sc_06ba_evBoxOk 28 ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_2 :
    m9sc_06ba_evBoxOk 28 ⟨60, 61, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_3 :
    m9sc_06ba_evBoxOk 28 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_4 :
    m9sc_06ba_evBoxOk 28 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_5 :
    m9sc_06ba_evBoxOk 28 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_6 :
    m9sc_06ba_evBoxOk 28 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_7 :
    m9sc_06ba_evBoxOk 28 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_8 :
    m9sc_06ba_evBoxOk 28 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_9 :
    m9sc_06ba_evBoxOk 28 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_10 :
    m9sc_06ba_evBoxOk 28 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_11 :
    m9sc_06ba_evBoxOk 28 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_12 :
    m9sc_06ba_evBoxOk 28 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_13 :
    m9sc_06ba_evBoxOk 28 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_14 :
    m9sc_06ba_evBoxOk 28 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_15 :
    m9sc_06ba_evBoxOk 28 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_16 :
    m9sc_06ba_evBoxOk 28 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_17 :
    m9sc_06ba_evBoxOk 28 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_18 :
    m9sc_06ba_evBoxOk 28 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_19 :
    m9sc_06ba_evBoxOk 28 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_20 :
    m9sc_06ba_evBoxOk 28 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_21 :
    m9sc_06ba_evBoxOk 28 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_22 :
    m9sc_06ba_evBoxOk 28 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_23 :
    m9sc_06ba_evBoxOk 28 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_24 :
    m9sc_06ba_evBoxOk 28 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_25 :
    m9sc_06ba_evBoxOk 28 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_26 :
    m9sc_06ba_evBoxOk 28 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_27 :
    m9sc_06ba_evBoxOk 28 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_28 :
    m9sc_06ba_evBoxOk 28 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_29 :
    m9sc_06ba_evBoxOk 28 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_30 :
    m9sc_06ba_evBoxOk 28 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_31 :
    m9sc_06ba_evBoxOk 28 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_32 :
    m9sc_06ba_evBoxOk 28 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_33 :
    m9sc_06ba_evBoxOk 28 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_34 :
    m9sc_06ba_evBoxOk 28 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_35 :
    m9sc_06ba_evBoxOk 28 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_36 :
    m9sc_06ba_evBoxOk 28 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev28_37 :
    m9sc_06ba_evBoxOk 28 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      28 48 1 29 1 m9sc_06ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev28_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev30_0 :
    m9sc_06ba_evBoxOk 30 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_1 :
    m9sc_06ba_evBoxOk 30 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_2 :
    m9sc_06ba_evBoxOk 30 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_3 :
    m9sc_06ba_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_4 :
    m9sc_06ba_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_5 :
    m9sc_06ba_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_6 :
    m9sc_06ba_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_7 :
    m9sc_06ba_evBoxOk 30 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_8 :
    m9sc_06ba_evBoxOk 30 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_9 :
    m9sc_06ba_evBoxOk 30 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_10 :
    m9sc_06ba_evBoxOk 30 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_11 :
    m9sc_06ba_evBoxOk 30 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_12 :
    m9sc_06ba_evBoxOk 30 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_13 :
    m9sc_06ba_evBoxOk 30 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_14 :
    m9sc_06ba_evBoxOk 30 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_15 :
    m9sc_06ba_evBoxOk 30 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_16 :
    m9sc_06ba_evBoxOk 30 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_17 :
    m9sc_06ba_evBoxOk 30 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_18 :
    m9sc_06ba_evBoxOk 30 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_19 :
    m9sc_06ba_evBoxOk 30 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_20 :
    m9sc_06ba_evBoxOk 30 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_21 :
    m9sc_06ba_evBoxOk 30 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_22 :
    m9sc_06ba_evBoxOk 30 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_23 :
    m9sc_06ba_evBoxOk 30 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_24 :
    m9sc_06ba_evBoxOk 30 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_25 :
    m9sc_06ba_evBoxOk 30 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_26 :
    m9sc_06ba_evBoxOk 30 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_27 :
    m9sc_06ba_evBoxOk 30 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_28 :
    m9sc_06ba_evBoxOk 30 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_29 :
    m9sc_06ba_evBoxOk 30 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_30 :
    m9sc_06ba_evBoxOk 30 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_31 :
    m9sc_06ba_evBoxOk 30 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_32 :
    m9sc_06ba_evBoxOk 30 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev30_33 :
    m9sc_06ba_evBoxOk 30 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      30 48 1 31 1 m9sc_06ba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev30_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev32_0 :
    m9sc_06ba_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_1 :
    m9sc_06ba_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_2 :
    m9sc_06ba_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_3 :
    m9sc_06ba_evBoxOk 32 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_4 :
    m9sc_06ba_evBoxOk 32 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_5 :
    m9sc_06ba_evBoxOk 32 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_6 :
    m9sc_06ba_evBoxOk 32 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_7 :
    m9sc_06ba_evBoxOk 32 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_8 :
    m9sc_06ba_evBoxOk 32 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_9 :
    m9sc_06ba_evBoxOk 32 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_10 :
    m9sc_06ba_evBoxOk 32 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_11 :
    m9sc_06ba_evBoxOk 32 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_12 :
    m9sc_06ba_evBoxOk 32 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_13 :
    m9sc_06ba_evBoxOk 32 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_14 :
    m9sc_06ba_evBoxOk 32 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_15 :
    m9sc_06ba_evBoxOk 32 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_16 :
    m9sc_06ba_evBoxOk 32 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_17 :
    m9sc_06ba_evBoxOk 32 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_18 :
    m9sc_06ba_evBoxOk 32 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_19 :
    m9sc_06ba_evBoxOk 32 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_20 :
    m9sc_06ba_evBoxOk 32 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_21 :
    m9sc_06ba_evBoxOk 32 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_22 :
    m9sc_06ba_evBoxOk 32 ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_23 :
    m9sc_06ba_evBoxOk 32 ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_24 :
    m9sc_06ba_evBoxOk 32 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_25 :
    m9sc_06ba_evBoxOk 32 ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_26 :
    m9sc_06ba_evBoxOk 32 ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_27 :
    m9sc_06ba_evBoxOk 32 ⟨93, 94, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_28 :
    m9sc_06ba_evBoxOk 32 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev32_29 :
    m9sc_06ba_evBoxOk 32 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      32 48 1 33 1 m9sc_06ba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev32_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev34_0 :
    m9sc_06ba_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_1 :
    m9sc_06ba_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_2 :
    m9sc_06ba_evBoxOk 34 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_3 :
    m9sc_06ba_evBoxOk 34 ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_4 :
    m9sc_06ba_evBoxOk 34 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_5 :
    m9sc_06ba_evBoxOk 34 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_6 :
    m9sc_06ba_evBoxOk 34 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_7 :
    m9sc_06ba_evBoxOk 34 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_8 :
    m9sc_06ba_evBoxOk 34 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_9 :
    m9sc_06ba_evBoxOk 34 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_10 :
    m9sc_06ba_evBoxOk 34 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_11 :
    m9sc_06ba_evBoxOk 34 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_12 :
    m9sc_06ba_evBoxOk 34 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_13 :
    m9sc_06ba_evBoxOk 34 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_14 :
    m9sc_06ba_evBoxOk 34 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_15 :
    m9sc_06ba_evBoxOk 34 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_16 :
    m9sc_06ba_evBoxOk 34 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_17 :
    m9sc_06ba_evBoxOk 34 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_18 :
    m9sc_06ba_evBoxOk 34 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_19 :
    m9sc_06ba_evBoxOk 34 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev34_20 :
    m9sc_06ba_evBoxOk 34 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      34 48 1 35 1 m9sc_06ba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev34_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev36_0 :
    m9sc_06ba_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_1 :
    m9sc_06ba_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_2 :
    m9sc_06ba_evBoxOk 36 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_3 :
    m9sc_06ba_evBoxOk 36 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_4 :
    m9sc_06ba_evBoxOk 36 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_5 :
    m9sc_06ba_evBoxOk 36 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_6 :
    m9sc_06ba_evBoxOk 36 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_7 :
    m9sc_06ba_evBoxOk 36 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_8 :
    m9sc_06ba_evBoxOk 36 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_9 :
    m9sc_06ba_evBoxOk 36 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_10 :
    m9sc_06ba_evBoxOk 36 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_11 :
    m9sc_06ba_evBoxOk 36 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_12 :
    m9sc_06ba_evBoxOk 36 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev36_13 :
    m9sc_06ba_evBoxOk 36 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      36 48 1 37 1 m9sc_06ba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev36_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9sc_06ba_ev38_0 :
    m9sc_06ba_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_1 :
    m9sc_06ba_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_2 :
    m9sc_06ba_evBoxOk 38 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_3 :
    m9sc_06ba_evBoxOk 38 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_4 :
    m9sc_06ba_evBoxOk 38 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_5 :
    m9sc_06ba_evBoxOk 38 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_6 :
    m9sc_06ba_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_7 :
    m9sc_06ba_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_8 :
    m9sc_06ba_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_9 :
    m9sc_06ba_evBoxOk 38 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_06ba_ev38_10 :
    m9sc_06ba_evBoxOk 38 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem m9sc_06ba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06ba_m11 m9sc_06ba_m12 m9sc_06ba_m22
      m9sc_06ba_m11Col m9sc_06ba_m12Col m9sc_06ba_m22Col
      m9sc_06ba_hsI m9sc_06ba_hσI m9sc_06ba_heI
      38 48 1 39 1 m9sc_06ba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_06ba_ev38_10 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
