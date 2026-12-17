/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00aCore

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5184]x[1.2,1.203]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..13]` for `b3a_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_00a_od10_0 :
    b3a_00a_odBoxOk 10
      ⟨44, 45, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_1 :
    b3a_00a_odBoxOk 10
      ⟨45, 46, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_2 :
    b3a_00a_odBoxOk 10
      ⟨46, 47, 4, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_3 :
    b3a_00a_odBoxOk 10
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_4 :
    b3a_00a_odBoxOk 10
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_5 :
    b3a_00a_odBoxOk 10
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_6 :
    b3a_00a_odBoxOk 10
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_7 :
    b3a_00a_odBoxOk 10
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_8 :
    b3a_00a_odBoxOk 10
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_9 :
    b3a_00a_odBoxOk 10
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_10 :
    b3a_00a_odBoxOk 10
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_11 :
    b3a_00a_odBoxOk 10
      ⟨55, 57, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_12 :
    b3a_00a_odBoxOk 10
      ⟨57, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_13 :
    b3a_00a_odBoxOk 10
      ⟨59, 61, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_14 :
    b3a_00a_odBoxOk 10
      ⟨61, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_15 :
    b3a_00a_odBoxOk 10
      ⟨63, 65, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_16 :
    b3a_00a_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_17 :
    b3a_00a_odBoxOk 10
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_18 :
    b3a_00a_odBoxOk 10
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_19 :
    b3a_00a_odBoxOk 10
      ⟨71, 75, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_20 :
    b3a_00a_odBoxOk 10
      ⟨75, 79, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_21 :
    b3a_00a_odBoxOk 10
      ⟨79, 83, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_22 :
    b3a_00a_odBoxOk 10
      ⟨83, 87, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_23 :
    b3a_00a_odBoxOk 10
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_24 :
    b3a_00a_odBoxOk 10
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_25 :
    b3a_00a_odBoxOk 10
      ⟨95, 99, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_26 :
    b3a_00a_odBoxOk 10
      ⟨99, 103, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_27 :
    b3a_00a_odBoxOk 10
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_28 :
    b3a_00a_odBoxOk 10
      ⟨107, 115, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_29 :
    b3a_00a_odBoxOk 10
      ⟨115, 123, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_30 :
    b3a_00a_odBoxOk 10
      ⟨123, 131, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_31 :
    b3a_00a_odBoxOk 10
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_32 :
    b3a_00a_odBoxOk 10
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_33 :
    b3a_00a_odBoxOk 10
      ⟨147, 155, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_34 :
    b3a_00a_odBoxOk 10
      ⟨155, 163, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_35 :
    b3a_00a_odBoxOk 10
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_36 :
    b3a_00a_odBoxOk 10
      ⟨171, 187, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od10_37 :
    b3a_00a_odBoxOk 10
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_00a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 10
      48 1 11 1 b3a_00a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od10_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_00a_od11_0 :
    b3a_00a_odBoxOk 11
      ⟨48, 49, 4, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_1 :
    b3a_00a_odBoxOk 11
      ⟨49, 50, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_2 :
    b3a_00a_odBoxOk 11
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_3 :
    b3a_00a_odBoxOk 11
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_4 :
    b3a_00a_odBoxOk 11
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_5 :
    b3a_00a_odBoxOk 11
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_6 :
    b3a_00a_odBoxOk 11
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_7 :
    b3a_00a_odBoxOk 11
      ⟨55, 57, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_8 :
    b3a_00a_odBoxOk 11
      ⟨57, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_9 :
    b3a_00a_odBoxOk 11
      ⟨59, 61, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_10 :
    b3a_00a_odBoxOk 11
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_11 :
    b3a_00a_odBoxOk 11
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_12 :
    b3a_00a_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_13 :
    b3a_00a_odBoxOk 11
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_14 :
    b3a_00a_odBoxOk 11
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_15 :
    b3a_00a_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_16 :
    b3a_00a_odBoxOk 11
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_17 :
    b3a_00a_odBoxOk 11
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_18 :
    b3a_00a_odBoxOk 11
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_19 :
    b3a_00a_odBoxOk 11
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_20 :
    b3a_00a_odBoxOk 11
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_21 :
    b3a_00a_odBoxOk 11
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_22 :
    b3a_00a_odBoxOk 11
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_23 :
    b3a_00a_odBoxOk 11
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_24 :
    b3a_00a_odBoxOk 11
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_25 :
    b3a_00a_odBoxOk 11
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_26 :
    b3a_00a_odBoxOk 11
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_27 :
    b3a_00a_odBoxOk 11
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_28 :
    b3a_00a_odBoxOk 11
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_29 :
    b3a_00a_odBoxOk 11
      ⟨121, 129, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_30 :
    b3a_00a_odBoxOk 11
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_31 :
    b3a_00a_odBoxOk 11
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_32 :
    b3a_00a_odBoxOk 11
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_33 :
    b3a_00a_odBoxOk 11
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_34 :
    b3a_00a_odBoxOk 11
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_35 :
    b3a_00a_odBoxOk 11
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_36 :
    b3a_00a_odBoxOk 11
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od11_37 :
    b3a_00a_odBoxOk 11
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_00a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 11
      48 1 12 1 b3a_00a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od11_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_00a_od12_0 :
    b3a_00a_odBoxOk 12
      ⟨52, 53, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_1 :
    b3a_00a_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_2 :
    b3a_00a_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_3 :
    b3a_00a_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_4 :
    b3a_00a_odBoxOk 12
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_5 :
    b3a_00a_odBoxOk 12
      ⟨57, 59, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_6 :
    b3a_00a_odBoxOk 12
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_7 :
    b3a_00a_odBoxOk 12
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_8 :
    b3a_00a_odBoxOk 12
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_9 :
    b3a_00a_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_10 :
    b3a_00a_odBoxOk 12
      ⟨67, 69, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_11 :
    b3a_00a_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_12 :
    b3a_00a_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_13 :
    b3a_00a_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_14 :
    b3a_00a_odBoxOk 12
      ⟨75, 79, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_15 :
    b3a_00a_odBoxOk 12
      ⟨79, 83, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_16 :
    b3a_00a_odBoxOk 12
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_17 :
    b3a_00a_odBoxOk 12
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_18 :
    b3a_00a_odBoxOk 12
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_19 :
    b3a_00a_odBoxOk 12
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_20 :
    b3a_00a_odBoxOk 12
      ⟨99, 103, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_21 :
    b3a_00a_odBoxOk 12
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_22 :
    b3a_00a_odBoxOk 12
      ⟨107, 115, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_23 :
    b3a_00a_odBoxOk 12
      ⟨115, 123, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_24 :
    b3a_00a_odBoxOk 12
      ⟨123, 131, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_25 :
    b3a_00a_odBoxOk 12
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_26 :
    b3a_00a_odBoxOk 12
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_27 :
    b3a_00a_odBoxOk 12
      ⟨147, 155, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_28 :
    b3a_00a_odBoxOk 12
      ⟨155, 163, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_29 :
    b3a_00a_odBoxOk 12
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_30 :
    b3a_00a_odBoxOk 12
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od12_31 :
    b3a_00a_odBoxOk 12
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3a_00a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 12
      48 1 13 1 b3a_00a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od12_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_00a_od13_0 :
    b3a_00a_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_1 :
    b3a_00a_odBoxOk 13
      ⟨57, 59, 4, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_2 :
    b3a_00a_odBoxOk 13
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_3 :
    b3a_00a_odBoxOk 13
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_4 :
    b3a_00a_odBoxOk 13
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_5 :
    b3a_00a_odBoxOk 13
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_6 :
    b3a_00a_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_7 :
    b3a_00a_odBoxOk 13
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_8 :
    b3a_00a_odBoxOk 13
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_9 :
    b3a_00a_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_10 :
    b3a_00a_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_11 :
    b3a_00a_odBoxOk 13
      ⟨77, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_12 :
    b3a_00a_odBoxOk 13
      ⟨81, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_13 :
    b3a_00a_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_14 :
    b3a_00a_odBoxOk 13
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_15 :
    b3a_00a_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_16 :
    b3a_00a_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_17 :
    b3a_00a_odBoxOk 13
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_18 :
    b3a_00a_odBoxOk 13
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_19 :
    b3a_00a_odBoxOk 13
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_20 :
    b3a_00a_odBoxOk 13
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_21 :
    b3a_00a_odBoxOk 13
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_22 :
    b3a_00a_odBoxOk 13
      ⟨121, 129, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_23 :
    b3a_00a_odBoxOk 13
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_24 :
    b3a_00a_odBoxOk 13
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_25 :
    b3a_00a_odBoxOk 13
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_26 :
    b3a_00a_odBoxOk 13
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_27 :
    b3a_00a_odBoxOk 13
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_28 :
    b3a_00a_odBoxOk 13
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_29 :
    b3a_00a_odBoxOk 13
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od13_30 :
    b3a_00a_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_00a_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 13
      48 1 14 1 b3a_00a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_00a_od13_30 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
