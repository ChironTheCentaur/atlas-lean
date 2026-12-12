/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00abCore

/-!
# Mixed Odd Chunk 10 for `[0.517,0.5184]x[1.2615,1.263]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `b3b_00ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00ab_od10_0 :
    b3b_00ab_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_1 :
    b3b_00ab_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_2 :
    b3b_00ab_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_3 :
    b3b_00ab_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_4 :
    b3b_00ab_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_5 :
    b3b_00ab_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_6 :
    b3b_00ab_odBoxOk 10
      ⟨47, 48, 4, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_7 :
    b3b_00ab_odBoxOk 10
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_8 :
    b3b_00ab_odBoxOk 10
      ⟨49, 50, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_9 :
    b3b_00ab_odBoxOk 10
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_10 :
    b3b_00ab_odBoxOk 10
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_11 :
    b3b_00ab_odBoxOk 10
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_12 :
    b3b_00ab_odBoxOk 10
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_13 :
    b3b_00ab_odBoxOk 10
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_14 :
    b3b_00ab_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_15 :
    b3b_00ab_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_16 :
    b3b_00ab_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_17 :
    b3b_00ab_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_18 :
    b3b_00ab_odBoxOk 10
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_19 :
    b3b_00ab_odBoxOk 10
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_20 :
    b3b_00ab_odBoxOk 10
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_21 :
    b3b_00ab_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_22 :
    b3b_00ab_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_23 :
    b3b_00ab_odBoxOk 10
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_24 :
    b3b_00ab_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_25 :
    b3b_00ab_odBoxOk 10
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_26 :
    b3b_00ab_odBoxOk 10
      ⟨75, 79, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_27 :
    b3b_00ab_odBoxOk 10
      ⟨79, 83, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_28 :
    b3b_00ab_odBoxOk 10
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_29 :
    b3b_00ab_odBoxOk 10
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_30 :
    b3b_00ab_odBoxOk 10
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_31 :
    b3b_00ab_odBoxOk 10
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_32 :
    b3b_00ab_odBoxOk 10
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_33 :
    b3b_00ab_odBoxOk 10
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_34 :
    b3b_00ab_odBoxOk 10
      ⟨107, 115, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_35 :
    b3b_00ab_odBoxOk 10
      ⟨115, 123, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_36 :
    b3b_00ab_odBoxOk 10
      ⟨123, 131, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_37 :
    b3b_00ab_odBoxOk 10
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_38 :
    b3b_00ab_odBoxOk 10
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_39 :
    b3b_00ab_odBoxOk 10
      ⟨147, 155, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_40 :
    b3b_00ab_odBoxOk 10
      ⟨155, 163, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_41 :
    b3b_00ab_odBoxOk 10
      ⟨163, 179, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od10_42 :
    b3b_00ab_odBoxOk 10
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_00ab_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 10
      48 1 11 1 b3b_00ab_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od10_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_00ab_od11_0 :
    b3b_00ab_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_1 :
    b3b_00ab_odBoxOk 11
      ⟨49, 50, 4, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_2 :
    b3b_00ab_odBoxOk 11
      ⟨50, 51, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_3 :
    b3b_00ab_odBoxOk 11
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_4 :
    b3b_00ab_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_5 :
    b3b_00ab_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_6 :
    b3b_00ab_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_7 :
    b3b_00ab_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_8 :
    b3b_00ab_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_9 :
    b3b_00ab_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_10 :
    b3b_00ab_odBoxOk 11
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_11 :
    b3b_00ab_odBoxOk 11
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_12 :
    b3b_00ab_odBoxOk 11
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_13 :
    b3b_00ab_odBoxOk 11
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_14 :
    b3b_00ab_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_15 :
    b3b_00ab_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_16 :
    b3b_00ab_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_17 :
    b3b_00ab_odBoxOk 11
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_18 :
    b3b_00ab_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_19 :
    b3b_00ab_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_20 :
    b3b_00ab_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_21 :
    b3b_00ab_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_22 :
    b3b_00ab_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_23 :
    b3b_00ab_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_24 :
    b3b_00ab_odBoxOk 11
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_25 :
    b3b_00ab_odBoxOk 11
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_26 :
    b3b_00ab_odBoxOk 11
      ⟨43, 45, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_27 :
    b3b_00ab_odBoxOk 11
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_28 :
    b3b_00ab_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_29 :
    b3b_00ab_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_30 :
    b3b_00ab_odBoxOk 11
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_31 :
    b3b_00ab_odBoxOk 11
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_32 :
    b3b_00ab_odBoxOk 11
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_33 :
    b3b_00ab_odBoxOk 11
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_34 :
    b3b_00ab_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_35 :
    b3b_00ab_odBoxOk 11
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_36 :
    b3b_00ab_odBoxOk 11
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_37 :
    b3b_00ab_odBoxOk 11
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_38 :
    b3b_00ab_odBoxOk 11
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_39 :
    b3b_00ab_odBoxOk 11
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_40 :
    b3b_00ab_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_41 :
    b3b_00ab_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_42 :
    b3b_00ab_odBoxOk 11
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_43 :
    b3b_00ab_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_44 :
    b3b_00ab_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od11_45 :
    b3b_00ab_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_00ab_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 11
      48 1 12 1 b3b_00ab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od11_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_00ab_od12_0 :
    b3b_00ab_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_1 :
    b3b_00ab_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_2 :
    b3b_00ab_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_3 :
    b3b_00ab_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_4 :
    b3b_00ab_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_5 :
    b3b_00ab_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_6 :
    b3b_00ab_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_7 :
    b3b_00ab_odBoxOk 12
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_8 :
    b3b_00ab_odBoxOk 12
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_9 :
    b3b_00ab_odBoxOk 12
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_10 :
    b3b_00ab_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_11 :
    b3b_00ab_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_12 :
    b3b_00ab_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_13 :
    b3b_00ab_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_14 :
    b3b_00ab_odBoxOk 12
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_15 :
    b3b_00ab_odBoxOk 12
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_16 :
    b3b_00ab_odBoxOk 12
      ⟨77, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_17 :
    b3b_00ab_odBoxOk 12
      ⟨81, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_18 :
    b3b_00ab_odBoxOk 12
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_19 :
    b3b_00ab_odBoxOk 12
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_20 :
    b3b_00ab_odBoxOk 12
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_21 :
    b3b_00ab_odBoxOk 12
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_22 :
    b3b_00ab_odBoxOk 12
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_23 :
    b3b_00ab_odBoxOk 12
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_24 :
    b3b_00ab_odBoxOk 12
      ⟨109, 117, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_25 :
    b3b_00ab_odBoxOk 12
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_26 :
    b3b_00ab_odBoxOk 12
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_27 :
    b3b_00ab_odBoxOk 12
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_28 :
    b3b_00ab_odBoxOk 12
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_29 :
    b3b_00ab_odBoxOk 12
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_30 :
    b3b_00ab_odBoxOk 12
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_31 :
    b3b_00ab_odBoxOk 12
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_32 :
    b3b_00ab_odBoxOk 12
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od12_33 :
    b3b_00ab_odBoxOk 12
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3b_00ab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 12
      48 1 13 1 b3b_00ab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od12_33 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
