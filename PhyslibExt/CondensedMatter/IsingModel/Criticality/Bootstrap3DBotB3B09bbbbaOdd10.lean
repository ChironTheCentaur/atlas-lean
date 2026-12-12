/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbaCore

/-!
# Mixed Odd Chunk 10 for `[0.5177,0.51805]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..16]` for `b3b_09bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbba_od11_0 :
    b3b_09bbbba_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_1 :
    b3b_09bbbba_odBoxOk 11
      ⟨49, 50, 4, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_2 :
    b3b_09bbbba_odBoxOk 11
      ⟨50, 51, 4, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_3 :
    b3b_09bbbba_odBoxOk 11
      ⟨51, 52, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_4 :
    b3b_09bbbba_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_5 :
    b3b_09bbbba_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_6 :
    b3b_09bbbba_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_7 :
    b3b_09bbbba_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_8 :
    b3b_09bbbba_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_9 :
    b3b_09bbbba_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_10 :
    b3b_09bbbba_odBoxOk 11
      ⟨58, 59, 4, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_11 :
    b3b_09bbbba_odBoxOk 11
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_12 :
    b3b_09bbbba_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_13 :
    b3b_09bbbba_odBoxOk 11
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_14 :
    b3b_09bbbba_odBoxOk 11
      ⟨31, 32, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_15 :
    b3b_09bbbba_odBoxOk 11
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_16 :
    b3b_09bbbba_odBoxOk 11
      ⟨33, 34, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_17 :
    b3b_09bbbba_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_18 :
    b3b_09bbbba_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_19 :
    b3b_09bbbba_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_20 :
    b3b_09bbbba_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_21 :
    b3b_09bbbba_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_22 :
    b3b_09bbbba_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_23 :
    b3b_09bbbba_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_24 :
    b3b_09bbbba_odBoxOk 11
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_25 :
    b3b_09bbbba_odBoxOk 11
      ⟨42, 43, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_26 :
    b3b_09bbbba_odBoxOk 11
      ⟨43, 45, 2, 27, 13, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_27 :
    b3b_09bbbba_odBoxOk 11
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_28 :
    b3b_09bbbba_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_29 :
    b3b_09bbbba_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_30 :
    b3b_09bbbba_odBoxOk 11
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_31 :
    b3b_09bbbba_odBoxOk 11
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_32 :
    b3b_09bbbba_odBoxOk 11
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_33 :
    b3b_09bbbba_odBoxOk 11
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_34 :
    b3b_09bbbba_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_35 :
    b3b_09bbbba_odBoxOk 11
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_36 :
    b3b_09bbbba_odBoxOk 11
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_37 :
    b3b_09bbbba_odBoxOk 11
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_38 :
    b3b_09bbbba_odBoxOk 11
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_39 :
    b3b_09bbbba_odBoxOk 11
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_40 :
    b3b_09bbbba_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_41 :
    b3b_09bbbba_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_42 :
    b3b_09bbbba_odBoxOk 11
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_43 :
    b3b_09bbbba_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_44 :
    b3b_09bbbba_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od11_45 :
    b3b_09bbbba_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 11
      48 1 12 1 b3b_09bbbba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od11_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbbba_od12_0 :
    b3b_09bbbba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_1 :
    b3b_09bbbba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_2 :
    b3b_09bbbba_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_3 :
    b3b_09bbbba_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_4 :
    b3b_09bbbba_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_5 :
    b3b_09bbbba_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_6 :
    b3b_09bbbba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_7 :
    b3b_09bbbba_odBoxOk 12
      ⟨59, 61, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_8 :
    b3b_09bbbba_odBoxOk 12
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_9 :
    b3b_09bbbba_odBoxOk 12
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_10 :
    b3b_09bbbba_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_11 :
    b3b_09bbbba_odBoxOk 12
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_12 :
    b3b_09bbbba_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_13 :
    b3b_09bbbba_odBoxOk 12
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_14 :
    b3b_09bbbba_odBoxOk 12
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_15 :
    b3b_09bbbba_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_16 :
    b3b_09bbbba_odBoxOk 12
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_17 :
    b3b_09bbbba_odBoxOk 12
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_18 :
    b3b_09bbbba_odBoxOk 12
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_19 :
    b3b_09bbbba_odBoxOk 12
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_20 :
    b3b_09bbbba_odBoxOk 12
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_21 :
    b3b_09bbbba_odBoxOk 12
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_22 :
    b3b_09bbbba_odBoxOk 12
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_23 :
    b3b_09bbbba_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_24 :
    b3b_09bbbba_odBoxOk 12
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_25 :
    b3b_09bbbba_odBoxOk 12
      ⟨111, 119, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_26 :
    b3b_09bbbba_odBoxOk 12
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_27 :
    b3b_09bbbba_odBoxOk 12
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_28 :
    b3b_09bbbba_odBoxOk 12
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_29 :
    b3b_09bbbba_odBoxOk 12
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_30 :
    b3b_09bbbba_odBoxOk 12
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_31 :
    b3b_09bbbba_odBoxOk 12
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_32 :
    b3b_09bbbba_odBoxOk 12
      ⟨167, 183, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od12_33 :
    b3b_09bbbba_odBoxOk 12
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 12
      48 1 13 1 b3b_09bbbba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od12_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbbba_od13_0 :
    b3b_09bbbba_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_1 :
    b3b_09bbbba_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_2 :
    b3b_09bbbba_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_3 :
    b3b_09bbbba_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_4 :
    b3b_09bbbba_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_5 :
    b3b_09bbbba_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_6 :
    b3b_09bbbba_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_7 :
    b3b_09bbbba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_8 :
    b3b_09bbbba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_9 :
    b3b_09bbbba_odBoxOk 13
      ⟨65, 67, 4, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_10 :
    b3b_09bbbba_odBoxOk 13
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_11 :
    b3b_09bbbba_odBoxOk 13
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_12 :
    b3b_09bbbba_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_13 :
    b3b_09bbbba_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_14 :
    b3b_09bbbba_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_15 :
    b3b_09bbbba_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_16 :
    b3b_09bbbba_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_17 :
    b3b_09bbbba_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_18 :
    b3b_09bbbba_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_19 :
    b3b_09bbbba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_20 :
    b3b_09bbbba_odBoxOk 13
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_21 :
    b3b_09bbbba_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_22 :
    b3b_09bbbba_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_23 :
    b3b_09bbbba_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_24 :
    b3b_09bbbba_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_25 :
    b3b_09bbbba_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_26 :
    b3b_09bbbba_odBoxOk 13
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_27 :
    b3b_09bbbba_odBoxOk 13
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_28 :
    b3b_09bbbba_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_29 :
    b3b_09bbbba_odBoxOk 13
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_30 :
    b3b_09bbbba_odBoxOk 13
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_31 :
    b3b_09bbbba_odBoxOk 13
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_32 :
    b3b_09bbbba_odBoxOk 13
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_33 :
    b3b_09bbbba_odBoxOk 13
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_34 :
    b3b_09bbbba_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_35 :
    b3b_09bbbba_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_36 :
    b3b_09bbbba_odBoxOk 13
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_37 :
    b3b_09bbbba_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_38 :
    b3b_09bbbba_odBoxOk 13
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od13_39 :
    b3b_09bbbba_odBoxOk 13
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 13
      48 1 14 1 b3b_09bbbba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od13_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbbba_od14_0 :
    b3b_09bbbba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_1 :
    b3b_09bbbba_odBoxOk 14
      ⟨61, 63, 4, 33, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_2 :
    b3b_09bbbba_odBoxOk 14
      ⟨63, 65, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_3 :
    b3b_09bbbba_odBoxOk 14
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_4 :
    b3b_09bbbba_odBoxOk 14
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_5 :
    b3b_09bbbba_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_6 :
    b3b_09bbbba_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_7 :
    b3b_09bbbba_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_8 :
    b3b_09bbbba_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_9 :
    b3b_09bbbba_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_10 :
    b3b_09bbbba_odBoxOk 14
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_11 :
    b3b_09bbbba_odBoxOk 14
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_12 :
    b3b_09bbbba_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_13 :
    b3b_09bbbba_odBoxOk 14
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_14 :
    b3b_09bbbba_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_15 :
    b3b_09bbbba_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_16 :
    b3b_09bbbba_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_17 :
    b3b_09bbbba_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_18 :
    b3b_09bbbba_odBoxOk 14
      ⟨111, 119, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_19 :
    b3b_09bbbba_odBoxOk 14
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_20 :
    b3b_09bbbba_odBoxOk 14
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_21 :
    b3b_09bbbba_odBoxOk 14
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_22 :
    b3b_09bbbba_odBoxOk 14
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_23 :
    b3b_09bbbba_odBoxOk 14
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_24 :
    b3b_09bbbba_odBoxOk 14
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_25 :
    b3b_09bbbba_odBoxOk 14
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_26 :
    b3b_09bbbba_odBoxOk 14
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od14_27 :
    b3b_09bbbba_odBoxOk 14
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 14
      48 1 15 1 b3b_09bbbba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od14_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbbba_od15_0 :
    b3b_09bbbba_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_1 :
    b3b_09bbbba_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_2 :
    b3b_09bbbba_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_3 :
    b3b_09bbbba_odBoxOk 15
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_4 :
    b3b_09bbbba_odBoxOk 15
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_5 :
    b3b_09bbbba_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_6 :
    b3b_09bbbba_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_7 :
    b3b_09bbbba_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_8 :
    b3b_09bbbba_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_9 :
    b3b_09bbbba_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_10 :
    b3b_09bbbba_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_11 :
    b3b_09bbbba_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_12 :
    b3b_09bbbba_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_13 :
    b3b_09bbbba_odBoxOk 15
      ⟨89, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_14 :
    b3b_09bbbba_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_15 :
    b3b_09bbbba_odBoxOk 15
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_16 :
    b3b_09bbbba_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_17 :
    b3b_09bbbba_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_18 :
    b3b_09bbbba_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_19 :
    b3b_09bbbba_odBoxOk 15
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_20 :
    b3b_09bbbba_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_21 :
    b3b_09bbbba_odBoxOk 15
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_22 :
    b3b_09bbbba_odBoxOk 15
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_23 :
    b3b_09bbbba_odBoxOk 15
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_24 :
    b3b_09bbbba_odBoxOk 15
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_25 :
    b3b_09bbbba_odBoxOk 15
      ⟨137, 145, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_26 :
    b3b_09bbbba_odBoxOk 15
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_27 :
    b3b_09bbbba_odBoxOk 15
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_28 :
    b3b_09bbbba_odBoxOk 15
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_29 :
    b3b_09bbbba_odBoxOk 15
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_30 :
    b3b_09bbbba_odBoxOk 15
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od15_31 :
    b3b_09bbbba_odBoxOk 15
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 15
      48 1 16 1 b3b_09bbbba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od15_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbbba_od16_0 :
    b3b_09bbbba_odBoxOk 16
      ⟨34, 35, 2, 31, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_1 :
    b3b_09bbbba_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_2 :
    b3b_09bbbba_odBoxOk 16
      ⟨71, 73, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_3 :
    b3b_09bbbba_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_4 :
    b3b_09bbbba_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_5 :
    b3b_09bbbba_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_6 :
    b3b_09bbbba_odBoxOk 16
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_7 :
    b3b_09bbbba_odBoxOk 16
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_8 :
    b3b_09bbbba_odBoxOk 16
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_9 :
    b3b_09bbbba_odBoxOk 16
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_10 :
    b3b_09bbbba_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_11 :
    b3b_09bbbba_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_12 :
    b3b_09bbbba_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_13 :
    b3b_09bbbba_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_14 :
    b3b_09bbbba_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_15 :
    b3b_09bbbba_odBoxOk 16
      ⟨115, 123, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_16 :
    b3b_09bbbba_odBoxOk 16
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_17 :
    b3b_09bbbba_odBoxOk 16
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_18 :
    b3b_09bbbba_odBoxOk 16
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_19 :
    b3b_09bbbba_odBoxOk 16
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_20 :
    b3b_09bbbba_odBoxOk 16
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_21 :
    b3b_09bbbba_odBoxOk 16
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_22 :
    b3b_09bbbba_odBoxOk 16
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od16_23 :
    b3b_09bbbba_odBoxOk 16
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbbba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 16
      48 1 17 1 b3b_09bbbba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od16_23 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
