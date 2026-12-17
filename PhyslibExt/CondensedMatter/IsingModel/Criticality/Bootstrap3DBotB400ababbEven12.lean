/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Even Chunk 12 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..26]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_ev24_0 :
    b4_00ababb_evBoxOk 24 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_1 :
    b4_00ababb_evBoxOk 24 ⟨101, 103, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_2 :
    b4_00ababb_evBoxOk 24 ⟨103, 105, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_3 :
    b4_00ababb_evBoxOk 24 ⟨105, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_4 :
    b4_00ababb_evBoxOk 24 ⟨107, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_5 :
    b4_00ababb_evBoxOk 24 ⟨109, 111, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_6 :
    b4_00ababb_evBoxOk 24 ⟨111, 113, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_7 :
    b4_00ababb_evBoxOk 24 ⟨113, 115, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_8 :
    b4_00ababb_evBoxOk 24 ⟨115, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_9 :
    b4_00ababb_evBoxOk 24 ⟨117, 119, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_10 :
    b4_00ababb_evBoxOk 24 ⟨119, 121, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_11 :
    b4_00ababb_evBoxOk 24 ⟨121, 123, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_12 :
    b4_00ababb_evBoxOk 24 ⟨123, 125, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_13 :
    b4_00ababb_evBoxOk 24 ⟨125, 127, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_14 :
    b4_00ababb_evBoxOk 24 ⟨127, 129, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_15 :
    b4_00ababb_evBoxOk 24 ⟨129, 131, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_16 :
    b4_00ababb_evBoxOk 24 ⟨131, 133, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_17 :
    b4_00ababb_evBoxOk 24 ⟨133, 135, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_18 :
    b4_00ababb_evBoxOk 24 ⟨135, 137, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_19 :
    b4_00ababb_evBoxOk 24 ⟨137, 139, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_20 :
    b4_00ababb_evBoxOk 24 ⟨139, 141, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_21 :
    b4_00ababb_evBoxOk 24 ⟨141, 143, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_22 :
    b4_00ababb_evBoxOk 24 ⟨143, 145, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_23 :
    b4_00ababb_evBoxOk 24 ⟨145, 147, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_24 :
    b4_00ababb_evBoxOk 24 ⟨147, 149, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_25 :
    b4_00ababb_evBoxOk 24 ⟨149, 151, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_26 :
    b4_00ababb_evBoxOk 24 ⟨151, 153, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_27 :
    b4_00ababb_evBoxOk 24 ⟨153, 155, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_28 :
    b4_00ababb_evBoxOk 24 ⟨155, 157, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_29 :
    b4_00ababb_evBoxOk 24 ⟨157, 159, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_30 :
    b4_00ababb_evBoxOk 24 ⟨159, 161, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_31 :
    b4_00ababb_evBoxOk 24 ⟨161, 163, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_32 :
    b4_00ababb_evBoxOk 24 ⟨163, 165, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_33 :
    b4_00ababb_evBoxOk 24 ⟨165, 167, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_34 :
    b4_00ababb_evBoxOk 24 ⟨167, 169, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_35 :
    b4_00ababb_evBoxOk 24 ⟨169, 171, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_36 :
    b4_00ababb_evBoxOk 24 ⟨171, 173, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_37 :
    b4_00ababb_evBoxOk 24 ⟨173, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_38 :
    b4_00ababb_evBoxOk 24 ⟨175, 177, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_39 :
    b4_00ababb_evBoxOk 24 ⟨177, 179, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_40 :
    b4_00ababb_evBoxOk 24 ⟨179, 181, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_41 :
    b4_00ababb_evBoxOk 24 ⟨181, 183, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_42 :
    b4_00ababb_evBoxOk 24 ⟨183, 185, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_43 :
    b4_00ababb_evBoxOk 24 ⟨185, 187, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_44 :
    b4_00ababb_evBoxOk 24 ⟨187, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev24_45 :
    b4_00ababb_evBoxOk 24 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababb_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_m11 b4_00ababb_m12 b4_00ababb_m22
      b4_00ababb_m11Col b4_00ababb_m12Col b4_00ababb_m22Col
      b4_00ababb_hsI b4_00ababb_hσI b4_00ababb_heI
      24 48 1 25 1 b4_00ababb_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev24_45 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_ev26_0 :
    b4_00ababb_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_1 :
    b4_00ababb_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_2 :
    b4_00ababb_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_3 :
    b4_00ababb_evBoxOk 26 ⟨57, 58, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_4 :
    b4_00ababb_evBoxOk 26 ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_5 :
    b4_00ababb_evBoxOk 26 ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_6 :
    b4_00ababb_evBoxOk 26 ⟨60, 61, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_7 :
    b4_00ababb_evBoxOk 26 ⟨61, 62, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_8 :
    b4_00ababb_evBoxOk 26 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_9 :
    b4_00ababb_evBoxOk 26 ⟨63, 64, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_10 :
    b4_00ababb_evBoxOk 26 ⟨64, 65, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_11 :
    b4_00ababb_evBoxOk 26 ⟨65, 66, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_12 :
    b4_00ababb_evBoxOk 26 ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_13 :
    b4_00ababb_evBoxOk 26 ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_14 :
    b4_00ababb_evBoxOk 26 ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_15 :
    b4_00ababb_evBoxOk 26 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_16 :
    b4_00ababb_evBoxOk 26 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_17 :
    b4_00ababb_evBoxOk 26 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_18 :
    b4_00ababb_evBoxOk 26 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_19 :
    b4_00ababb_evBoxOk 26 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_20 :
    b4_00ababb_evBoxOk 26 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_21 :
    b4_00ababb_evBoxOk 26 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_22 :
    b4_00ababb_evBoxOk 26 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_23 :
    b4_00ababb_evBoxOk 26 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_24 :
    b4_00ababb_evBoxOk 26 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_25 :
    b4_00ababb_evBoxOk 26 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_26 :
    b4_00ababb_evBoxOk 26 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_27 :
    b4_00ababb_evBoxOk 26 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_28 :
    b4_00ababb_evBoxOk 26 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_29 :
    b4_00ababb_evBoxOk 26 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_30 :
    b4_00ababb_evBoxOk 26 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_31 :
    b4_00ababb_evBoxOk 26 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_32 :
    b4_00ababb_evBoxOk 26 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_33 :
    b4_00ababb_evBoxOk 26 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_34 :
    b4_00ababb_evBoxOk 26 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_35 :
    b4_00ababb_evBoxOk 26 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_36 :
    b4_00ababb_evBoxOk 26 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_37 :
    b4_00ababb_evBoxOk 26 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_38 :
    b4_00ababb_evBoxOk 26 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_39 :
    b4_00ababb_evBoxOk 26 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_40 :
    b4_00ababb_evBoxOk 26 ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababb_ev26_41 :
    b4_00ababb_evBoxOk 26 ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababb_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_m11 b4_00ababb_m12 b4_00ababb_m22
      b4_00ababb_m11Col b4_00ababb_m12Col b4_00ababb_m22Col
      b4_00ababb_hsI b4_00ababb_hσI b4_00ababb_heI
      26 48 1 27 1 b4_00ababb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_ev26_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
