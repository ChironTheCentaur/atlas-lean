/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0bEven0

/-!
# Mixed Even Continuum (Final) for `[0.5000, 0.5030] x [0.6625, 0.7000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..10]` for `lm1LoAT0b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoAT0b_ev2_0 :
    lm1LoAT0b_evBoxOk 2 ⟨48, 49, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_1 :
    lm1LoAT0b_evBoxOk 2 ⟨49, 51, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_2 :
    lm1LoAT0b_evBoxOk 2 ⟨51, 53, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_3 :
    lm1LoAT0b_evBoxOk 2 ⟨53, 55, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_4 :
    lm1LoAT0b_evBoxOk 2 ⟨55, 59, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_5 :
    lm1LoAT0b_evBoxOk 2 ⟨59, 63, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_6 :
    lm1LoAT0b_evBoxOk 2 ⟨63, 67, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_7 :
    lm1LoAT0b_evBoxOk 2 ⟨67, 69, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_8 :
    lm1LoAT0b_evBoxOk 2 ⟨69, 70, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_9 :
    lm1LoAT0b_evBoxOk 2 ⟨140, 141, 32, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_10 :
    lm1LoAT0b_evBoxOk 2 ⟨564, 565, 128, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_11 :
    lm1LoAT0b_evBoxOk 2 ⟨565, 567, 128, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_12 :
    lm1LoAT0b_evBoxOk 2 ⟨567, 571, 128, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_13 :
    lm1LoAT0b_evBoxOk 2 ⟨571, 579, 128, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_14 :
    lm1LoAT0b_evBoxOk 2 ⟨579, 587, 128, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_15 :
    lm1LoAT0b_evBoxOk 2 ⟨587, 595, 128, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_16 :
    lm1LoAT0b_evBoxOk 2 ⟨595, 603, 128, 5, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_17 :
    lm1LoAT0b_evBoxOk 2 ⟨603, 619, 128, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_18 :
    lm1LoAT0b_evBoxOk 2 ⟨619, 635, 128, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_19 :
    lm1LoAT0b_evBoxOk 2 ⟨635, 667, 128, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_20 :
    lm1LoAT0b_evBoxOk 2 ⟨667, 699, 128, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_21 :
    lm1LoAT0b_evBoxOk 2 ⟨699, 731, 128, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_22 :
    lm1LoAT0b_evBoxOk 2 ⟨731, 795, 128, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_23 :
    lm1LoAT0b_evBoxOk 2 ⟨795, 859, 128, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_24 :
    lm1LoAT0b_evBoxOk 2 ⟨859, 923, 128, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_25 :
    lm1LoAT0b_evBoxOk 2 ⟨923, 987, 128, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_26 :
    lm1LoAT0b_evBoxOk 2 ⟨987, 1115, 128, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_27 :
    lm1LoAT0b_evBoxOk 2 ⟨1115, 1243, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_28 :
    lm1LoAT0b_evBoxOk 2 ⟨1243, 1371, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_29 :
    lm1LoAT0b_evBoxOk 2 ⟨1371, 1536, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      lm1LoAT0b_hsI lm1LoAT0b_hσI lm1LoAT0b_heI
      2 12 1 3 1 lm1LoAT0b_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev2_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoAT0b_ev4_0 :
    lm1LoAT0b_evBoxOk 4 ⟨160, 161, 32, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_1 :
    lm1LoAT0b_evBoxOk 4 ⟨161, 163, 32, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_2 :
    lm1LoAT0b_evBoxOk 4 ⟨163, 167, 32, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_3 :
    lm1LoAT0b_evBoxOk 4 ⟨167, 171, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_4 :
    lm1LoAT0b_evBoxOk 4 ⟨171, 179, 32, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_5 :
    lm1LoAT0b_evBoxOk 4 ⟨179, 187, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_6 :
    lm1LoAT0b_evBoxOk 4 ⟨187, 195, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_7 :
    lm1LoAT0b_evBoxOk 4 ⟨195, 211, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_8 :
    lm1LoAT0b_evBoxOk 4 ⟨211, 227, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_9 :
    lm1LoAT0b_evBoxOk 4 ⟨227, 243, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_10 :
    lm1LoAT0b_evBoxOk 4 ⟨243, 275, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_11 :
    lm1LoAT0b_evBoxOk 4 ⟨275, 307, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_12 :
    lm1LoAT0b_evBoxOk 4 ⟨307, 339, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_13 :
    lm1LoAT0b_evBoxOk 4 ⟨339, 384, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      lm1LoAT0b_hsI lm1LoAT0b_hσI lm1LoAT0b_heI
      4 12 1 5 1 lm1LoAT0b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev4_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoAT0b_ev6_0 :
    lm1LoAT0b_evBoxOk 6 ⟨14, 15, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev6_1 :
    lm1LoAT0b_evBoxOk 6 ⟨15, 16, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev6_2 :
    lm1LoAT0b_evBoxOk 6 ⟨16, 17, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev6_3 :
    lm1LoAT0b_evBoxOk 6 ⟨17, 19, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev6_4 :
    lm1LoAT0b_evBoxOk 6 ⟨19, 21, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev6_5 :
    lm1LoAT0b_evBoxOk 6 ⟨21, 24, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      lm1LoAT0b_hsI lm1LoAT0b_hσI lm1LoAT0b_heI
      6 12 1 7 1 lm1LoAT0b_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev6_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoAT0b_ev8_0 :
    lm1LoAT0b_evBoxOk 8 ⟨18, 19, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev8_1 :
    lm1LoAT0b_evBoxOk 8 ⟨19, 21, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev8_2 :
    lm1LoAT0b_evBoxOk 8 ⟨21, 24, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      lm1LoAT0b_hsI lm1LoAT0b_hσI lm1LoAT0b_heI
      8 12 1 9 1 lm1LoAT0b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev8_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoAT0b_ev10_0 :
    lm1LoAT0b_evBoxOk 10 ⟨11, 12, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      lm1LoAT0b_hsI lm1LoAT0b_hσI lm1LoAT0b_heI
      10 12 1 11 1 lm1LoAT0b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev10_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1LoAT0b_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      1000 1006 1325 1400 2000
      12 1 lm1LoAT0b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1LoAT0b_ev0_ok
  | 1 => exact lm1LoAT0b_ev2_ok
  | 2 => exact lm1LoAT0b_ev4_ok
  | 3 => exact lm1LoAT0b_ev6_ok
  | 4 => exact lm1LoAT0b_ev8_ok
  | 5 => exact lm1LoAT0b_ev10_ok
  | _ + 6 => simp [lm1LoAT0b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
