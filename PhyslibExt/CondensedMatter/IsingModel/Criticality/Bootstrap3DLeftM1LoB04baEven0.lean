/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04baCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5000, 0.5015] x [0.8750, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm1LoB04ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB04ba_ev0_0 :
    lm1LoB04ba_evBoxOk 0 ⟨96, 97, 32, 9, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_1 :
    lm1LoB04ba_evBoxOk 0 ⟨97, 99, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_2 :
    lm1LoB04ba_evBoxOk 0 ⟨99, 103, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_3 :
    lm1LoB04ba_evBoxOk 0 ⟨103, 107, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_4 :
    lm1LoB04ba_evBoxOk 0 ⟨107, 115, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_5 :
    lm1LoB04ba_evBoxOk 0 ⟨115, 123, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_6 :
    lm1LoB04ba_evBoxOk 0 ⟨123, 131, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_7 :
    lm1LoB04ba_evBoxOk 0 ⟨131, 139, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_8 :
    lm1LoB04ba_evBoxOk 0 ⟨139, 147, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_9 :
    lm1LoB04ba_evBoxOk 0 ⟨147, 155, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_10 :
    lm1LoB04ba_evBoxOk 0 ⟨155, 163, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_11 :
    lm1LoB04ba_evBoxOk 0 ⟨163, 171, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_12 :
    lm1LoB04ba_evBoxOk 0 ⟨171, 179, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_13 :
    lm1LoB04ba_evBoxOk 0 ⟨179, 187, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_14 :
    lm1LoB04ba_evBoxOk 0 ⟨187, 195, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_15 :
    lm1LoB04ba_evBoxOk 0 ⟨195, 211, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_16 :
    lm1LoB04ba_evBoxOk 0 ⟨211, 227, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_17 :
    lm1LoB04ba_evBoxOk 0 ⟨227, 243, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_18 :
    lm1LoB04ba_evBoxOk 0 ⟨243, 259, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_19 :
    lm1LoB04ba_evBoxOk 0 ⟨259, 275, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_20 :
    lm1LoB04ba_evBoxOk 0 ⟨275, 291, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_21 :
    lm1LoB04ba_evBoxOk 0 ⟨291, 323, 32, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_22 :
    lm1LoB04ba_evBoxOk 0 ⟨323, 355, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_23 :
    lm1LoB04ba_evBoxOk 0 ⟨355, 387, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_24 :
    lm1LoB04ba_evBoxOk 0 ⟨387, 419, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_25 :
    lm1LoB04ba_evBoxOk 0 ⟨419, 451, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_26 :
    lm1LoB04ba_evBoxOk 0 ⟨451, 483, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_27 :
    lm1LoB04ba_evBoxOk 0 ⟨483, 547, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_28 :
    lm1LoB04ba_evBoxOk 0 ⟨1094, 1187, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev0_29 :
    lm1LoB04ba_evBoxOk 0 ⟨1187, 1280, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB04ba_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB04ba_m11 lm1LoB04ba_m12 lm1LoB04ba_m22
      lm1LoB04ba_m11Col lm1LoB04ba_m12Col lm1LoB04ba_m22Col
      lm1LoB04ba_hsI lm1LoB04ba_hσI lm1LoB04ba_heI
      0 20 1 3 1 lm1LoB04ba_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev0_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB04ba_ev2_0 :
    lm1LoB04ba_evBoxOk 2 ⟨96, 97, 32, 9, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_1 :
    lm1LoB04ba_evBoxOk 2 ⟨97, 99, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_2 :
    lm1LoB04ba_evBoxOk 2 ⟨99, 103, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_3 :
    lm1LoB04ba_evBoxOk 2 ⟨103, 107, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_4 :
    lm1LoB04ba_evBoxOk 2 ⟨107, 111, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_5 :
    lm1LoB04ba_evBoxOk 2 ⟨111, 115, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_6 :
    lm1LoB04ba_evBoxOk 2 ⟨115, 119, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_7 :
    lm1LoB04ba_evBoxOk 2 ⟨119, 127, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_8 :
    lm1LoB04ba_evBoxOk 2 ⟨127, 135, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_9 :
    lm1LoB04ba_evBoxOk 2 ⟨135, 143, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_10 :
    lm1LoB04ba_evBoxOk 2 ⟨143, 147, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_11 :
    lm1LoB04ba_evBoxOk 2 ⟨147, 151, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_12 :
    lm1LoB04ba_evBoxOk 2 ⟨151, 155, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_13 :
    lm1LoB04ba_evBoxOk 2 ⟨155, 159, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_14 :
    lm1LoB04ba_evBoxOk 2 ⟨159, 163, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_15 :
    lm1LoB04ba_evBoxOk 2 ⟨163, 167, 32, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_16 :
    lm1LoB04ba_evBoxOk 2 ⟨167, 169, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_17 :
    lm1LoB04ba_evBoxOk 2 ⟨169, 171, 32, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_18 :
    lm1LoB04ba_evBoxOk 2 ⟨171, 173, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_19 :
    lm1LoB04ba_evBoxOk 2 ⟨173, 175, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_20 :
    lm1LoB04ba_evBoxOk 2 ⟨175, 179, 32, 8, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_21 :
    lm1LoB04ba_evBoxOk 2 ⟨179, 183, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_22 :
    lm1LoB04ba_evBoxOk 2 ⟨183, 187, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_23 :
    lm1LoB04ba_evBoxOk 2 ⟨187, 191, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_24 :
    lm1LoB04ba_evBoxOk 2 ⟨191, 199, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_25 :
    lm1LoB04ba_evBoxOk 2 ⟨199, 207, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_26 :
    lm1LoB04ba_evBoxOk 2 ⟨207, 215, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_27 :
    lm1LoB04ba_evBoxOk 2 ⟨215, 223, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_28 :
    lm1LoB04ba_evBoxOk 2 ⟨223, 239, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_29 :
    lm1LoB04ba_evBoxOk 2 ⟨239, 255, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_30 :
    lm1LoB04ba_evBoxOk 2 ⟨255, 271, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_31 :
    lm1LoB04ba_evBoxOk 2 ⟨271, 287, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_32 :
    lm1LoB04ba_evBoxOk 2 ⟨287, 303, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_33 :
    lm1LoB04ba_evBoxOk 2 ⟨303, 335, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_34 :
    lm1LoB04ba_evBoxOk 2 ⟨335, 367, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_35 :
    lm1LoB04ba_evBoxOk 2 ⟨367, 399, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_36 :
    lm1LoB04ba_evBoxOk 2 ⟨399, 431, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_37 :
    lm1LoB04ba_evBoxOk 2 ⟨431, 463, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_38 :
    lm1LoB04ba_evBoxOk 2 ⟨463, 495, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_39 :
    lm1LoB04ba_evBoxOk 2 ⟨495, 559, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_40 :
    lm1LoB04ba_evBoxOk 2 ⟨1118, 1199, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB04ba_ev2_41 :
    lm1LoB04ba_evBoxOk 2 ⟨1199, 1280, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB04ba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB04ba_m11 lm1LoB04ba_m12 lm1LoB04ba_m22
      lm1LoB04ba_m11Col lm1LoB04ba_m12Col lm1LoB04ba_m22Col
      lm1LoB04ba_hsI lm1LoB04ba_hσI lm1LoB04ba_heI
      2 20 1 3 1 lm1LoB04ba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB04ba_ev2_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
