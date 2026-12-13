/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02aCore

/-!
# Mixed Even Chunk 11 for `[0.51735,0.517525]x[1.3975,1.398]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..30]` for `b6r2a_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_02a_ev24_0 :
    b6r2a_02a_evBoxOk 24 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_1 :
    b6r2a_02a_evBoxOk 24 ⟨101, 102, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_2 :
    b6r2a_02a_evBoxOk 24 ⟨102, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_3 :
    b6r2a_02a_evBoxOk 24 ⟨103, 104, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_4 :
    b6r2a_02a_evBoxOk 24 ⟨104, 105, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_5 :
    b6r2a_02a_evBoxOk 24 ⟨105, 107, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_6 :
    b6r2a_02a_evBoxOk 24 ⟨107, 109, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_7 :
    b6r2a_02a_evBoxOk 24 ⟨109, 111, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_8 :
    b6r2a_02a_evBoxOk 24 ⟨111, 113, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_9 :
    b6r2a_02a_evBoxOk 24 ⟨113, 115, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_10 :
    b6r2a_02a_evBoxOk 24 ⟨115, 117, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_11 :
    b6r2a_02a_evBoxOk 24 ⟨117, 119, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_12 :
    b6r2a_02a_evBoxOk 24 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_13 :
    b6r2a_02a_evBoxOk 24 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_14 :
    b6r2a_02a_evBoxOk 24 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_15 :
    b6r2a_02a_evBoxOk 24 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_16 :
    b6r2a_02a_evBoxOk 24 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_17 :
    b6r2a_02a_evBoxOk 24 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_18 :
    b6r2a_02a_evBoxOk 24 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_19 :
    b6r2a_02a_evBoxOk 24 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_20 :
    b6r2a_02a_evBoxOk 24 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_21 :
    b6r2a_02a_evBoxOk 24 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_22 :
    b6r2a_02a_evBoxOk 24 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_23 :
    b6r2a_02a_evBoxOk 24 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_24 :
    b6r2a_02a_evBoxOk 24 ⟨143, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_25 :
    b6r2a_02a_evBoxOk 24 ⟨145, 147, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_26 :
    b6r2a_02a_evBoxOk 24 ⟨147, 149, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_27 :
    b6r2a_02a_evBoxOk 24 ⟨149, 151, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_28 :
    b6r2a_02a_evBoxOk 24 ⟨151, 153, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_29 :
    b6r2a_02a_evBoxOk 24 ⟨153, 155, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_30 :
    b6r2a_02a_evBoxOk 24 ⟨155, 157, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_31 :
    b6r2a_02a_evBoxOk 24 ⟨157, 159, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_32 :
    b6r2a_02a_evBoxOk 24 ⟨159, 161, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_33 :
    b6r2a_02a_evBoxOk 24 ⟨161, 163, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_34 :
    b6r2a_02a_evBoxOk 24 ⟨163, 165, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_35 :
    b6r2a_02a_evBoxOk 24 ⟨165, 167, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_36 :
    b6r2a_02a_evBoxOk 24 ⟨167, 169, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_37 :
    b6r2a_02a_evBoxOk 24 ⟨169, 171, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_38 :
    b6r2a_02a_evBoxOk 24 ⟨171, 173, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_39 :
    b6r2a_02a_evBoxOk 24 ⟨173, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_40 :
    b6r2a_02a_evBoxOk 24 ⟨175, 177, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_41 :
    b6r2a_02a_evBoxOk 24 ⟨177, 179, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_42 :
    b6r2a_02a_evBoxOk 24 ⟨179, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_43 :
    b6r2a_02a_evBoxOk 24 ⟨181, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_44 :
    b6r2a_02a_evBoxOk 24 ⟨183, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_45 :
    b6r2a_02a_evBoxOk 24 ⟨185, 187, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_46 :
    b6r2a_02a_evBoxOk 24 ⟨187, 191, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev24_47 :
    b6r2a_02a_evBoxOk 24 ⟨191, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r2a_02a_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_m11 b6r2a_02a_m12 b6r2a_02a_m22
      b6r2a_02a_m11Col b6r2a_02a_m12Col b6r2a_02a_m22Col
      b6r2a_02a_hsI b6r2a_02a_hσI b6r2a_02a_heI
      24 48 1 25 1 b6r2a_02a_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev24_47 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r2a_02a_ev26_0 :
    b6r2a_02a_evBoxOk 26 ⟨108, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_1 :
    b6r2a_02a_evBoxOk 26 ⟨109, 110, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_2 :
    b6r2a_02a_evBoxOk 26 ⟨110, 111, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_3 :
    b6r2a_02a_evBoxOk 26 ⟨111, 113, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_4 :
    b6r2a_02a_evBoxOk 26 ⟨113, 115, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_5 :
    b6r2a_02a_evBoxOk 26 ⟨115, 117, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_6 :
    b6r2a_02a_evBoxOk 26 ⟨117, 119, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_7 :
    b6r2a_02a_evBoxOk 26 ⟨119, 121, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_8 :
    b6r2a_02a_evBoxOk 26 ⟨121, 123, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_9 :
    b6r2a_02a_evBoxOk 26 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_10 :
    b6r2a_02a_evBoxOk 26 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_11 :
    b6r2a_02a_evBoxOk 26 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_12 :
    b6r2a_02a_evBoxOk 26 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_13 :
    b6r2a_02a_evBoxOk 26 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_14 :
    b6r2a_02a_evBoxOk 26 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_15 :
    b6r2a_02a_evBoxOk 26 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_16 :
    b6r2a_02a_evBoxOk 26 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_17 :
    b6r2a_02a_evBoxOk 26 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_18 :
    b6r2a_02a_evBoxOk 26 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_19 :
    b6r2a_02a_evBoxOk 26 ⟨143, 145, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_20 :
    b6r2a_02a_evBoxOk 26 ⟨145, 147, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_21 :
    b6r2a_02a_evBoxOk 26 ⟨147, 151, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_22 :
    b6r2a_02a_evBoxOk 26 ⟨151, 155, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_23 :
    b6r2a_02a_evBoxOk 26 ⟨155, 159, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_24 :
    b6r2a_02a_evBoxOk 26 ⟨159, 163, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_25 :
    b6r2a_02a_evBoxOk 26 ⟨163, 167, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_26 :
    b6r2a_02a_evBoxOk 26 ⟨167, 171, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_27 :
    b6r2a_02a_evBoxOk 26 ⟨171, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_28 :
    b6r2a_02a_evBoxOk 26 ⟨175, 179, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_29 :
    b6r2a_02a_evBoxOk 26 ⟨179, 183, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_30 :
    b6r2a_02a_evBoxOk 26 ⟨183, 187, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_31 :
    b6r2a_02a_evBoxOk 26 ⟨374, 379, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev26_32 :
    b6r2a_02a_evBoxOk 26 ⟨379, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r2a_02a_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_m11 b6r2a_02a_m12 b6r2a_02a_m22
      b6r2a_02a_m11Col b6r2a_02a_m12Col b6r2a_02a_m22Col
      b6r2a_02a_hsI b6r2a_02a_hσI b6r2a_02a_heI
      26 48 1 27 1 b6r2a_02a_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev26_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r2a_02a_ev28_0 :
    b6r2a_02a_evBoxOk 28 ⟨116, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_1 :
    b6r2a_02a_evBoxOk 28 ⟨117, 119, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_2 :
    b6r2a_02a_evBoxOk 28 ⟨119, 121, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_3 :
    b6r2a_02a_evBoxOk 28 ⟨121, 123, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_4 :
    b6r2a_02a_evBoxOk 28 ⟨123, 125, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_5 :
    b6r2a_02a_evBoxOk 28 ⟨125, 127, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_6 :
    b6r2a_02a_evBoxOk 28 ⟨127, 129, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_7 :
    b6r2a_02a_evBoxOk 28 ⟨129, 131, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_8 :
    b6r2a_02a_evBoxOk 28 ⟨131, 133, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_9 :
    b6r2a_02a_evBoxOk 28 ⟨133, 135, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_10 :
    b6r2a_02a_evBoxOk 28 ⟨135, 137, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_11 :
    b6r2a_02a_evBoxOk 28 ⟨137, 139, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_12 :
    b6r2a_02a_evBoxOk 28 ⟨139, 141, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_13 :
    b6r2a_02a_evBoxOk 28 ⟨141, 143, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_14 :
    b6r2a_02a_evBoxOk 28 ⟨143, 147, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_15 :
    b6r2a_02a_evBoxOk 28 ⟨147, 151, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_16 :
    b6r2a_02a_evBoxOk 28 ⟨151, 155, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_17 :
    b6r2a_02a_evBoxOk 28 ⟨155, 159, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_18 :
    b6r2a_02a_evBoxOk 28 ⟨159, 163, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_19 :
    b6r2a_02a_evBoxOk 28 ⟨163, 167, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_20 :
    b6r2a_02a_evBoxOk 28 ⟨167, 171, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_21 :
    b6r2a_02a_evBoxOk 28 ⟨171, 175, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_22 :
    b6r2a_02a_evBoxOk 28 ⟨175, 179, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_23 :
    b6r2a_02a_evBoxOk 28 ⟨179, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_24 :
    b6r2a_02a_evBoxOk 28 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_25 :
    b6r2a_02a_evBoxOk 28 ⟨374, 379, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev28_26 :
    b6r2a_02a_evBoxOk 28 ⟨379, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r2a_02a_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_m11 b6r2a_02a_m12 b6r2a_02a_m22
      b6r2a_02a_m11Col b6r2a_02a_m12Col b6r2a_02a_m22Col
      b6r2a_02a_hsI b6r2a_02a_hσI b6r2a_02a_heI
      28 48 1 29 1 b6r2a_02a_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev28_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r2a_02a_ev30_0 :
    b6r2a_02a_evBoxOk 30 ⟨62, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_1 :
    b6r2a_02a_evBoxOk 30 ⟨63, 64, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_2 :
    b6r2a_02a_evBoxOk 30 ⟨64, 65, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_3 :
    b6r2a_02a_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_4 :
    b6r2a_02a_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_5 :
    b6r2a_02a_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_6 :
    b6r2a_02a_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_7 :
    b6r2a_02a_evBoxOk 30 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_8 :
    b6r2a_02a_evBoxOk 30 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_9 :
    b6r2a_02a_evBoxOk 30 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_10 :
    b6r2a_02a_evBoxOk 30 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_11 :
    b6r2a_02a_evBoxOk 30 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_12 :
    b6r2a_02a_evBoxOk 30 ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_13 :
    b6r2a_02a_evBoxOk 30 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_14 :
    b6r2a_02a_evBoxOk 30 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_15 :
    b6r2a_02a_evBoxOk 30 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_16 :
    b6r2a_02a_evBoxOk 30 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_17 :
    b6r2a_02a_evBoxOk 30 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_18 :
    b6r2a_02a_evBoxOk 30 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_19 :
    b6r2a_02a_evBoxOk 30 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_20 :
    b6r2a_02a_evBoxOk 30 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_02a_ev30_21 :
    b6r2a_02a_evBoxOk 30 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r2a_02a_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_02a_m11 b6r2a_02a_m12 b6r2a_02a_m22
      b6r2a_02a_m11Col b6r2a_02a_m12Col b6r2a_02a_m22Col
      b6r2a_02a_hsI b6r2a_02a_hσI b6r2a_02a_heI
      30 48 1 31 1 b6r2a_02a_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_02a_ev30_21 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
