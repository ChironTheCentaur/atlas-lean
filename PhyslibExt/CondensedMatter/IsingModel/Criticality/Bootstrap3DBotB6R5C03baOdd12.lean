/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03baCore

/-!
# Mixed Odd Chunk 12 for `[0.517525,0.517613]x[1.3992,1.3994]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [14..18]` for `b6r5c_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03ba_od14_0 :
    b6r5c_03ba_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_1 :
    b6r5c_03ba_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_2 :
    b6r5c_03ba_odBoxOk 14
      ⟨62, 63, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_3 :
    b6r5c_03ba_odBoxOk 14
      ⟨63, 64, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_4 :
    b6r5c_03ba_odBoxOk 14
      ⟨64, 65, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_5 :
    b6r5c_03ba_odBoxOk 14
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_6 :
    b6r5c_03ba_odBoxOk 14
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_7 :
    b6r5c_03ba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_8 :
    b6r5c_03ba_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_9 :
    b6r5c_03ba_odBoxOk 14
      ⟨69, 70, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_10 :
    b6r5c_03ba_odBoxOk 14
      ⟨70, 71, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_11 :
    b6r5c_03ba_odBoxOk 14
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_12 :
    b6r5c_03ba_odBoxOk 14
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_13 :
    b6r5c_03ba_odBoxOk 14
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_14 :
    b6r5c_03ba_odBoxOk 14
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_15 :
    b6r5c_03ba_odBoxOk 14
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_16 :
    b6r5c_03ba_odBoxOk 14
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_17 :
    b6r5c_03ba_odBoxOk 14
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_18 :
    b6r5c_03ba_odBoxOk 14
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_19 :
    b6r5c_03ba_odBoxOk 14
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_20 :
    b6r5c_03ba_odBoxOk 14
      ⟨80, 81, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_21 :
    b6r5c_03ba_odBoxOk 14
      ⟨81, 83, 4, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_22 :
    b6r5c_03ba_odBoxOk 14
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_23 :
    b6r5c_03ba_odBoxOk 14
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_24 :
    b6r5c_03ba_odBoxOk 14
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_25 :
    b6r5c_03ba_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_26 :
    b6r5c_03ba_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_27 :
    b6r5c_03ba_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_28 :
    b6r5c_03ba_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_29 :
    b6r5c_03ba_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_30 :
    b6r5c_03ba_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_31 :
    b6r5c_03ba_odBoxOk 14
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_32 :
    b6r5c_03ba_odBoxOk 14
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_33 :
    b6r5c_03ba_odBoxOk 14
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_34 :
    b6r5c_03ba_odBoxOk 14
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_35 :
    b6r5c_03ba_odBoxOk 14
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_36 :
    b6r5c_03ba_odBoxOk 14
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_37 :
    b6r5c_03ba_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_38 :
    b6r5c_03ba_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_39 :
    b6r5c_03ba_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_40 :
    b6r5c_03ba_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_41 :
    b6r5c_03ba_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_42 :
    b6r5c_03ba_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_43 :
    b6r5c_03ba_odBoxOk 14
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_44 :
    b6r5c_03ba_odBoxOk 14
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_45 :
    b6r5c_03ba_odBoxOk 14
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_46 :
    b6r5c_03ba_odBoxOk 14
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_47 :
    b6r5c_03ba_odBoxOk 14
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_48 :
    b6r5c_03ba_odBoxOk 14
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_49 :
    b6r5c_03ba_odBoxOk 14
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_50 :
    b6r5c_03ba_odBoxOk 14
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_51 :
    b6r5c_03ba_odBoxOk 14
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od14_52 :
    b6r5c_03ba_odBoxOk 14
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03ba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_pPos b6r5c_03ba_pNeg b6r5c_03ba_pPosCol b6r5c_03ba_pNegCol
      41402 41409 111936 111952 80000 14
      48 1 15 1 b6r5c_03ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od14_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03ba_od15_0 :
    b6r5c_03ba_odBoxOk 15
      ⟨128, 129, 8, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_1 :
    b6r5c_03ba_odBoxOk 15
      ⟨129, 130, 8, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_2 :
    b6r5c_03ba_odBoxOk 15
      ⟨130, 131, 8, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_3 :
    b6r5c_03ba_odBoxOk 15
      ⟨131, 133, 8, 32, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_4 :
    b6r5c_03ba_odBoxOk 15
      ⟨133, 135, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_5 :
    b6r5c_03ba_odBoxOk 15
      ⟨135, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_6 :
    b6r5c_03ba_odBoxOk 15
      ⟨137, 139, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_7 :
    b6r5c_03ba_odBoxOk 15
      ⟨139, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_8 :
    b6r5c_03ba_odBoxOk 15
      ⟨141, 143, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_9 :
    b6r5c_03ba_odBoxOk 15
      ⟨143, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_10 :
    b6r5c_03ba_odBoxOk 15
      ⟨145, 147, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_11 :
    b6r5c_03ba_odBoxOk 15
      ⟨147, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_12 :
    b6r5c_03ba_odBoxOk 15
      ⟨149, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_13 :
    b6r5c_03ba_odBoxOk 15
      ⟨151, 155, 8, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_14 :
    b6r5c_03ba_odBoxOk 15
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_15 :
    b6r5c_03ba_odBoxOk 15
      ⟨159, 163, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_16 :
    b6r5c_03ba_odBoxOk 15
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_17 :
    b6r5c_03ba_odBoxOk 15
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_18 :
    b6r5c_03ba_odBoxOk 15
      ⟨171, 175, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_19 :
    b6r5c_03ba_odBoxOk 15
      ⟨175, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_20 :
    b6r5c_03ba_odBoxOk 15
      ⟨179, 183, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_21 :
    b6r5c_03ba_odBoxOk 15
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_22 :
    b6r5c_03ba_odBoxOk 15
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_23 :
    b6r5c_03ba_odBoxOk 15
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_24 :
    b6r5c_03ba_odBoxOk 15
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_25 :
    b6r5c_03ba_odBoxOk 15
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_26 :
    b6r5c_03ba_odBoxOk 15
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_27 :
    b6r5c_03ba_odBoxOk 15
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_28 :
    b6r5c_03ba_odBoxOk 15
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_29 :
    b6r5c_03ba_odBoxOk 15
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_30 :
    b6r5c_03ba_odBoxOk 15
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_31 :
    b6r5c_03ba_odBoxOk 15
      ⟨223, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_32 :
    b6r5c_03ba_odBoxOk 15
      ⟨227, 235, 8, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_33 :
    b6r5c_03ba_odBoxOk 15
      ⟨235, 243, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_34 :
    b6r5c_03ba_odBoxOk 15
      ⟨243, 251, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_35 :
    b6r5c_03ba_odBoxOk 15
      ⟨251, 259, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_36 :
    b6r5c_03ba_odBoxOk 15
      ⟨259, 267, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_37 :
    b6r5c_03ba_odBoxOk 15
      ⟨267, 275, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_38 :
    b6r5c_03ba_odBoxOk 15
      ⟨275, 283, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_39 :
    b6r5c_03ba_odBoxOk 15
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_40 :
    b6r5c_03ba_odBoxOk 15
      ⟨291, 299, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_41 :
    b6r5c_03ba_odBoxOk 15
      ⟨299, 307, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_42 :
    b6r5c_03ba_odBoxOk 15
      ⟨307, 315, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_43 :
    b6r5c_03ba_odBoxOk 15
      ⟨315, 323, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_44 :
    b6r5c_03ba_odBoxOk 15
      ⟨323, 331, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_45 :
    b6r5c_03ba_odBoxOk 15
      ⟨331, 339, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_46 :
    b6r5c_03ba_odBoxOk 15
      ⟨339, 347, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_47 :
    b6r5c_03ba_odBoxOk 15
      ⟨347, 355, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_48 :
    b6r5c_03ba_odBoxOk 15
      ⟨355, 363, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_49 :
    b6r5c_03ba_odBoxOk 15
      ⟨363, 371, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od15_50 :
    b6r5c_03ba_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03ba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_pPos b6r5c_03ba_pNeg b6r5c_03ba_pPosCol b6r5c_03ba_pNegCol
      41402 41409 111936 111952 80000 15
      48 1 16 1 b6r5c_03ba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od15_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03ba_od16_0 :
    b6r5c_03ba_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_1 :
    b6r5c_03ba_odBoxOk 16
      ⟨69, 70, 4, 31, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_2 :
    b6r5c_03ba_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_3 :
    b6r5c_03ba_odBoxOk 16
      ⟨71, 72, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_4 :
    b6r5c_03ba_odBoxOk 16
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_5 :
    b6r5c_03ba_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_6 :
    b6r5c_03ba_odBoxOk 16
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_7 :
    b6r5c_03ba_odBoxOk 16
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_8 :
    b6r5c_03ba_odBoxOk 16
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_9 :
    b6r5c_03ba_odBoxOk 16
      ⟨77, 78, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_10 :
    b6r5c_03ba_odBoxOk 16
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_11 :
    b6r5c_03ba_odBoxOk 16
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_12 :
    b6r5c_03ba_odBoxOk 16
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_13 :
    b6r5c_03ba_odBoxOk 16
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_14 :
    b6r5c_03ba_odBoxOk 16
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_15 :
    b6r5c_03ba_odBoxOk 16
      ⟨83, 84, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_16 :
    b6r5c_03ba_odBoxOk 16
      ⟨84, 85, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_17 :
    b6r5c_03ba_odBoxOk 16
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_18 :
    b6r5c_03ba_odBoxOk 16
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_19 :
    b6r5c_03ba_odBoxOk 16
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_20 :
    b6r5c_03ba_odBoxOk 16
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_21 :
    b6r5c_03ba_odBoxOk 16
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_22 :
    b6r5c_03ba_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_23 :
    b6r5c_03ba_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_24 :
    b6r5c_03ba_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_25 :
    b6r5c_03ba_odBoxOk 16
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_26 :
    b6r5c_03ba_odBoxOk 16
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_27 :
    b6r5c_03ba_odBoxOk 16
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_28 :
    b6r5c_03ba_odBoxOk 16
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_29 :
    b6r5c_03ba_odBoxOk 16
      ⟨109, 113, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_30 :
    b6r5c_03ba_odBoxOk 16
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_31 :
    b6r5c_03ba_odBoxOk 16
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_32 :
    b6r5c_03ba_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_33 :
    b6r5c_03ba_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_34 :
    b6r5c_03ba_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_35 :
    b6r5c_03ba_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_36 :
    b6r5c_03ba_odBoxOk 16
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_37 :
    b6r5c_03ba_odBoxOk 16
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_38 :
    b6r5c_03ba_odBoxOk 16
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_39 :
    b6r5c_03ba_odBoxOk 16
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_40 :
    b6r5c_03ba_odBoxOk 16
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_41 :
    b6r5c_03ba_odBoxOk 16
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_42 :
    b6r5c_03ba_odBoxOk 16
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_43 :
    b6r5c_03ba_odBoxOk 16
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_44 :
    b6r5c_03ba_odBoxOk 16
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_45 :
    b6r5c_03ba_odBoxOk 16
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od16_46 :
    b6r5c_03ba_odBoxOk 16
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03ba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_pPos b6r5c_03ba_pNeg b6r5c_03ba_pPosCol b6r5c_03ba_pNegCol
      41402 41409 111936 111952 80000 16
      48 1 17 1 b6r5c_03ba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od16_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03ba_od17_0 :
    b6r5c_03ba_odBoxOk 17
      ⟨72, 73, 4, 30, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_1 :
    b6r5c_03ba_odBoxOk 17
      ⟨73, 74, 4, 30, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_2 :
    b6r5c_03ba_odBoxOk 17
      ⟨74, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_3 :
    b6r5c_03ba_odBoxOk 17
      ⟨75, 76, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_4 :
    b6r5c_03ba_odBoxOk 17
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_5 :
    b6r5c_03ba_odBoxOk 17
      ⟨77, 78, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_6 :
    b6r5c_03ba_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_7 :
    b6r5c_03ba_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_8 :
    b6r5c_03ba_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_9 :
    b6r5c_03ba_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_10 :
    b6r5c_03ba_odBoxOk 17
      ⟨41, 42, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_11 :
    b6r5c_03ba_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_12 :
    b6r5c_03ba_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_13 :
    b6r5c_03ba_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_14 :
    b6r5c_03ba_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_15 :
    b6r5c_03ba_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_16 :
    b6r5c_03ba_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_17 :
    b6r5c_03ba_odBoxOk 17
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_18 :
    b6r5c_03ba_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_19 :
    b6r5c_03ba_odBoxOk 17
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_20 :
    b6r5c_03ba_odBoxOk 17
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_21 :
    b6r5c_03ba_odBoxOk 17
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_22 :
    b6r5c_03ba_odBoxOk 17
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_23 :
    b6r5c_03ba_odBoxOk 17
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_24 :
    b6r5c_03ba_odBoxOk 17
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_25 :
    b6r5c_03ba_odBoxOk 17
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_26 :
    b6r5c_03ba_odBoxOk 17
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_27 :
    b6r5c_03ba_odBoxOk 17
      ⟨29, 30, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_28 :
    b6r5c_03ba_odBoxOk 17
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_29 :
    b6r5c_03ba_odBoxOk 17
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_30 :
    b6r5c_03ba_odBoxOk 17
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_31 :
    b6r5c_03ba_odBoxOk 17
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_32 :
    b6r5c_03ba_odBoxOk 17
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_33 :
    b6r5c_03ba_odBoxOk 17
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_34 :
    b6r5c_03ba_odBoxOk 17
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_35 :
    b6r5c_03ba_odBoxOk 17
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_36 :
    b6r5c_03ba_odBoxOk 17
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_37 :
    b6r5c_03ba_odBoxOk 17
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_38 :
    b6r5c_03ba_odBoxOk 17
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_39 :
    b6r5c_03ba_odBoxOk 17
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_40 :
    b6r5c_03ba_odBoxOk 17
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_41 :
    b6r5c_03ba_odBoxOk 17
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_42 :
    b6r5c_03ba_odBoxOk 17
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_43 :
    b6r5c_03ba_odBoxOk 17
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_44 :
    b6r5c_03ba_odBoxOk 17
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od17_45 :
    b6r5c_03ba_odBoxOk 17
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03ba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_pPos b6r5c_03ba_pNeg b6r5c_03ba_pPosCol b6r5c_03ba_pNegCol
      41402 41409 111936 111952 80000 17
      48 1 18 1 b6r5c_03ba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od17_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_03ba_od18_0 :
    b6r5c_03ba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_1 :
    b6r5c_03ba_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_2 :
    b6r5c_03ba_odBoxOk 18
      ⟨78, 79, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_3 :
    b6r5c_03ba_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_4 :
    b6r5c_03ba_odBoxOk 18
      ⟨80, 81, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_5 :
    b6r5c_03ba_odBoxOk 18
      ⟨81, 82, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_6 :
    b6r5c_03ba_odBoxOk 18
      ⟨82, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_7 :
    b6r5c_03ba_odBoxOk 18
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_8 :
    b6r5c_03ba_odBoxOk 18
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_9 :
    b6r5c_03ba_odBoxOk 18
      ⟨85, 86, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_10 :
    b6r5c_03ba_odBoxOk 18
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_11 :
    b6r5c_03ba_odBoxOk 18
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_12 :
    b6r5c_03ba_odBoxOk 18
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_13 :
    b6r5c_03ba_odBoxOk 18
      ⟨89, 90, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_14 :
    b6r5c_03ba_odBoxOk 18
      ⟨45, 46, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_15 :
    b6r5c_03ba_odBoxOk 18
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_16 :
    b6r5c_03ba_odBoxOk 18
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_17 :
    b6r5c_03ba_odBoxOk 18
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_18 :
    b6r5c_03ba_odBoxOk 18
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_19 :
    b6r5c_03ba_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_20 :
    b6r5c_03ba_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_21 :
    b6r5c_03ba_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_22 :
    b6r5c_03ba_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_23 :
    b6r5c_03ba_odBoxOk 18
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_24 :
    b6r5c_03ba_odBoxOk 18
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_25 :
    b6r5c_03ba_odBoxOk 18
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_26 :
    b6r5c_03ba_odBoxOk 18
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_27 :
    b6r5c_03ba_odBoxOk 18
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_28 :
    b6r5c_03ba_odBoxOk 18
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_29 :
    b6r5c_03ba_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_30 :
    b6r5c_03ba_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_31 :
    b6r5c_03ba_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_32 :
    b6r5c_03ba_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_33 :
    b6r5c_03ba_odBoxOk 18
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_34 :
    b6r5c_03ba_odBoxOk 18
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_35 :
    b6r5c_03ba_odBoxOk 18
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_36 :
    b6r5c_03ba_odBoxOk 18
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_37 :
    b6r5c_03ba_odBoxOk 18
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_38 :
    b6r5c_03ba_odBoxOk 18
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_39 :
    b6r5c_03ba_odBoxOk 18
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_40 :
    b6r5c_03ba_odBoxOk 18
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_41 :
    b6r5c_03ba_odBoxOk 18
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_od18_42 :
    b6r5c_03ba_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r5c_03ba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_pPos b6r5c_03ba_pNeg b6r5c_03ba_pPosCol b6r5c_03ba_pNegCol
      41402 41409 111936 111952 80000 18
      48 1 19 1 b6r5c_03ba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_od18_42 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
