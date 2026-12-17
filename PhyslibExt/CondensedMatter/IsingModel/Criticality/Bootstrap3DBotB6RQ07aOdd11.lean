/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ07aCore

/-!
# Mixed Odd Chunk 11 for `[0.51735,0.517525]x[1.3962,1.3964]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..17]` for `b6rq_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_07a_od12_0 :
    b6rq_07a_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_1 :
    b6rq_07a_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_2 :
    b6rq_07a_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_3 :
    b6rq_07a_odBoxOk 12
      ⟨109, 111, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_4 :
    b6rq_07a_odBoxOk 12
      ⟨111, 113, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_5 :
    b6rq_07a_odBoxOk 12
      ⟨113, 115, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_6 :
    b6rq_07a_odBoxOk 12
      ⟨115, 117, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_7 :
    b6rq_07a_odBoxOk 12
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_8 :
    b6rq_07a_odBoxOk 12
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_9 :
    b6rq_07a_odBoxOk 12
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_10 :
    b6rq_07a_odBoxOk 12
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_11 :
    b6rq_07a_odBoxOk 12
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_12 :
    b6rq_07a_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_13 :
    b6rq_07a_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_14 :
    b6rq_07a_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_15 :
    b6rq_07a_odBoxOk 12
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_16 :
    b6rq_07a_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_17 :
    b6rq_07a_odBoxOk 12
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_18 :
    b6rq_07a_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_19 :
    b6rq_07a_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_20 :
    b6rq_07a_odBoxOk 12
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_21 :
    b6rq_07a_odBoxOk 12
      ⟨145, 149, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_22 :
    b6rq_07a_odBoxOk 12
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_23 :
    b6rq_07a_odBoxOk 12
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_24 :
    b6rq_07a_odBoxOk 12
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_25 :
    b6rq_07a_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_26 :
    b6rq_07a_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_27 :
    b6rq_07a_odBoxOk 12
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_28 :
    b6rq_07a_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_29 :
    b6rq_07a_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_30 :
    b6rq_07a_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_31 :
    b6rq_07a_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_32 :
    b6rq_07a_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_33 :
    b6rq_07a_odBoxOk 12
      ⟨193, 201, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_34 :
    b6rq_07a_odBoxOk 12
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_35 :
    b6rq_07a_odBoxOk 12
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_36 :
    b6rq_07a_odBoxOk 12
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_37 :
    b6rq_07a_odBoxOk 12
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_38 :
    b6rq_07a_odBoxOk 12
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_39 :
    b6rq_07a_odBoxOk 12
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_40 :
    b6rq_07a_odBoxOk 12
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_41 :
    b6rq_07a_odBoxOk 12
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_42 :
    b6rq_07a_odBoxOk 12
      ⟨265, 273, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_43 :
    b6rq_07a_odBoxOk 12
      ⟨273, 281, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_44 :
    b6rq_07a_odBoxOk 12
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_45 :
    b6rq_07a_odBoxOk 12
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_46 :
    b6rq_07a_odBoxOk 12
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_47 :
    b6rq_07a_odBoxOk 12
      ⟨305, 321, 8, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_48 :
    b6rq_07a_odBoxOk 12
      ⟨321, 337, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_49 :
    b6rq_07a_odBoxOk 12
      ⟨337, 353, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_50 :
    b6rq_07a_odBoxOk 12
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od12_51 :
    b6rq_07a_odBoxOk 12
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_07a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 12
      48 1 13 1 b6rq_07a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od12_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rq_07a_od13_0 :
    b6rq_07a_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_1 :
    b6rq_07a_odBoxOk 13
      ⟨57, 58, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_2 :
    b6rq_07a_odBoxOk 13
      ⟨58, 59, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_3 :
    b6rq_07a_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_4 :
    b6rq_07a_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_5 :
    b6rq_07a_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_6 :
    b6rq_07a_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_7 :
    b6rq_07a_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_8 :
    b6rq_07a_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_9 :
    b6rq_07a_odBoxOk 13
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_10 :
    b6rq_07a_odBoxOk 13
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_11 :
    b6rq_07a_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_12 :
    b6rq_07a_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_13 :
    b6rq_07a_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_14 :
    b6rq_07a_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_15 :
    b6rq_07a_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_16 :
    b6rq_07a_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_17 :
    b6rq_07a_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_18 :
    b6rq_07a_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_19 :
    b6rq_07a_odBoxOk 13
      ⟨85, 89, 4, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_20 :
    b6rq_07a_odBoxOk 13
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_21 :
    b6rq_07a_odBoxOk 13
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_22 :
    b6rq_07a_odBoxOk 13
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_23 :
    b6rq_07a_odBoxOk 13
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_24 :
    b6rq_07a_odBoxOk 13
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_25 :
    b6rq_07a_odBoxOk 13
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_26 :
    b6rq_07a_odBoxOk 13
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_27 :
    b6rq_07a_odBoxOk 13
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_28 :
    b6rq_07a_odBoxOk 13
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_29 :
    b6rq_07a_odBoxOk 13
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_30 :
    b6rq_07a_odBoxOk 13
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_31 :
    b6rq_07a_odBoxOk 13
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_32 :
    b6rq_07a_odBoxOk 13
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_33 :
    b6rq_07a_odBoxOk 13
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_34 :
    b6rq_07a_odBoxOk 13
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_35 :
    b6rq_07a_odBoxOk 13
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_36 :
    b6rq_07a_odBoxOk 13
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_37 :
    b6rq_07a_odBoxOk 13
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_38 :
    b6rq_07a_odBoxOk 13
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_39 :
    b6rq_07a_odBoxOk 13
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od13_40 :
    b6rq_07a_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_07a_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 13
      48 1 14 1 b6rq_07a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od13_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rq_07a_od14_0 :
    b6rq_07a_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_1 :
    b6rq_07a_odBoxOk 14
      ⟨61, 62, 4, 33, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_2 :
    b6rq_07a_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_3 :
    b6rq_07a_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_4 :
    b6rq_07a_odBoxOk 14
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_5 :
    b6rq_07a_odBoxOk 14
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_6 :
    b6rq_07a_odBoxOk 14
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_7 :
    b6rq_07a_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_8 :
    b6rq_07a_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_9 :
    b6rq_07a_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_10 :
    b6rq_07a_odBoxOk 14
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_11 :
    b6rq_07a_odBoxOk 14
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_12 :
    b6rq_07a_odBoxOk 14
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_13 :
    b6rq_07a_odBoxOk 14
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_14 :
    b6rq_07a_odBoxOk 14
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_15 :
    b6rq_07a_odBoxOk 14
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_16 :
    b6rq_07a_odBoxOk 14
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_17 :
    b6rq_07a_odBoxOk 14
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_18 :
    b6rq_07a_odBoxOk 14
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_19 :
    b6rq_07a_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_20 :
    b6rq_07a_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_21 :
    b6rq_07a_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_22 :
    b6rq_07a_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_23 :
    b6rq_07a_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_24 :
    b6rq_07a_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_25 :
    b6rq_07a_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_26 :
    b6rq_07a_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_27 :
    b6rq_07a_odBoxOk 14
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_28 :
    b6rq_07a_odBoxOk 14
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_29 :
    b6rq_07a_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_30 :
    b6rq_07a_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_31 :
    b6rq_07a_odBoxOk 14
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_32 :
    b6rq_07a_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_33 :
    b6rq_07a_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_34 :
    b6rq_07a_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_35 :
    b6rq_07a_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_36 :
    b6rq_07a_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_37 :
    b6rq_07a_odBoxOk 14
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_38 :
    b6rq_07a_odBoxOk 14
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_39 :
    b6rq_07a_odBoxOk 14
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_40 :
    b6rq_07a_odBoxOk 14
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_41 :
    b6rq_07a_odBoxOk 14
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_42 :
    b6rq_07a_odBoxOk 14
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_43 :
    b6rq_07a_odBoxOk 14
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od14_44 :
    b6rq_07a_odBoxOk 14
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_07a_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 14
      48 1 15 1 b6rq_07a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od14_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rq_07a_od15_0 :
    b6rq_07a_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_1 :
    b6rq_07a_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_2 :
    b6rq_07a_odBoxOk 15
      ⟨66, 67, 4, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_3 :
    b6rq_07a_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_4 :
    b6rq_07a_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_5 :
    b6rq_07a_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_6 :
    b6rq_07a_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_7 :
    b6rq_07a_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_8 :
    b6rq_07a_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_9 :
    b6rq_07a_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_10 :
    b6rq_07a_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_11 :
    b6rq_07a_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_12 :
    b6rq_07a_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_13 :
    b6rq_07a_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_14 :
    b6rq_07a_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_15 :
    b6rq_07a_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_16 :
    b6rq_07a_odBoxOk 15
      ⟨89, 93, 4, 26, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_17 :
    b6rq_07a_odBoxOk 15
      ⟨93, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_18 :
    b6rq_07a_odBoxOk 15
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_19 :
    b6rq_07a_odBoxOk 15
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_20 :
    b6rq_07a_odBoxOk 15
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_21 :
    b6rq_07a_odBoxOk 15
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_22 :
    b6rq_07a_odBoxOk 15
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_23 :
    b6rq_07a_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_24 :
    b6rq_07a_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_25 :
    b6rq_07a_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_26 :
    b6rq_07a_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_27 :
    b6rq_07a_odBoxOk 15
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_28 :
    b6rq_07a_odBoxOk 15
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_29 :
    b6rq_07a_odBoxOk 15
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_30 :
    b6rq_07a_odBoxOk 15
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_31 :
    b6rq_07a_odBoxOk 15
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_32 :
    b6rq_07a_odBoxOk 15
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_33 :
    b6rq_07a_odBoxOk 15
      ⟨157, 165, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_34 :
    b6rq_07a_odBoxOk 15
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_35 :
    b6rq_07a_odBoxOk 15
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_36 :
    b6rq_07a_odBoxOk 15
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od15_37 :
    b6rq_07a_odBoxOk 15
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_07a_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 15
      48 1 16 1 b6rq_07a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rq_07a_od16_0 :
    b6rq_07a_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_1 :
    b6rq_07a_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_2 :
    b6rq_07a_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_3 :
    b6rq_07a_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_4 :
    b6rq_07a_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_5 :
    b6rq_07a_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_6 :
    b6rq_07a_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_7 :
    b6rq_07a_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_8 :
    b6rq_07a_odBoxOk 16
      ⟨76, 77, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_9 :
    b6rq_07a_odBoxOk 16
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_10 :
    b6rq_07a_odBoxOk 16
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_11 :
    b6rq_07a_odBoxOk 16
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_12 :
    b6rq_07a_odBoxOk 16
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_13 :
    b6rq_07a_odBoxOk 16
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_14 :
    b6rq_07a_odBoxOk 16
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_15 :
    b6rq_07a_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_16 :
    b6rq_07a_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_17 :
    b6rq_07a_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_18 :
    b6rq_07a_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_19 :
    b6rq_07a_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_20 :
    b6rq_07a_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_21 :
    b6rq_07a_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_22 :
    b6rq_07a_odBoxOk 16
      ⟨101, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_23 :
    b6rq_07a_odBoxOk 16
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_24 :
    b6rq_07a_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_25 :
    b6rq_07a_odBoxOk 16
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_26 :
    b6rq_07a_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_27 :
    b6rq_07a_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_28 :
    b6rq_07a_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_29 :
    b6rq_07a_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_30 :
    b6rq_07a_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_31 :
    b6rq_07a_odBoxOk 16
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_32 :
    b6rq_07a_odBoxOk 16
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_33 :
    b6rq_07a_odBoxOk 16
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_34 :
    b6rq_07a_odBoxOk 16
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_35 :
    b6rq_07a_odBoxOk 16
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_36 :
    b6rq_07a_odBoxOk 16
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_37 :
    b6rq_07a_odBoxOk 16
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_38 :
    b6rq_07a_odBoxOk 16
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od16_39 :
    b6rq_07a_odBoxOk 16
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_07a_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 16
      48 1 17 1 b6rq_07a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od16_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rq_07a_od17_0 :
    b6rq_07a_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_1 :
    b6rq_07a_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_2 :
    b6rq_07a_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_3 :
    b6rq_07a_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_4 :
    b6rq_07a_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_5 :
    b6rq_07a_odBoxOk 17
      ⟨77, 79, 4, 29, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_6 :
    b6rq_07a_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_7 :
    b6rq_07a_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_8 :
    b6rq_07a_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_9 :
    b6rq_07a_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_10 :
    b6rq_07a_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_11 :
    b6rq_07a_odBoxOk 17
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_12 :
    b6rq_07a_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_13 :
    b6rq_07a_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_14 :
    b6rq_07a_odBoxOk 17
      ⟨95, 99, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_15 :
    b6rq_07a_odBoxOk 17
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_16 :
    b6rq_07a_odBoxOk 17
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_17 :
    b6rq_07a_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_18 :
    b6rq_07a_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_19 :
    b6rq_07a_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_20 :
    b6rq_07a_odBoxOk 17
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_21 :
    b6rq_07a_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_22 :
    b6rq_07a_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_23 :
    b6rq_07a_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_24 :
    b6rq_07a_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_25 :
    b6rq_07a_odBoxOk 17
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_26 :
    b6rq_07a_odBoxOk 17
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_27 :
    b6rq_07a_odBoxOk 17
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_28 :
    b6rq_07a_odBoxOk 17
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_29 :
    b6rq_07a_odBoxOk 17
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_30 :
    b6rq_07a_odBoxOk 17
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_31 :
    b6rq_07a_odBoxOk 17
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_32 :
    b6rq_07a_odBoxOk 17
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_07a_od17_33 :
    b6rq_07a_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6rq_07a_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_07a_pPos b6rq_07a_pNeg b6rq_07a_pPosCol b6rq_07a_pNegCol
      20694 20701 55848 55856 40000 17
      48 1 18 1 b6rq_07a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_07a_od17_33 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
