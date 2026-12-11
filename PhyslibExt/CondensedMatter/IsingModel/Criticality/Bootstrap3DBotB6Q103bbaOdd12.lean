/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Odd Chunk 12 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..24]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_od16_0 :
    b6q1_03bba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_1 :
    b6q1_03bba_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_2 :
    b6q1_03bba_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_3 :
    b6q1_03bba_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_4 :
    b6q1_03bba_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_5 :
    b6q1_03bba_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_6 :
    b6q1_03bba_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_7 :
    b6q1_03bba_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_8 :
    b6q1_03bba_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_9 :
    b6q1_03bba_odBoxOk 16
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_10 :
    b6q1_03bba_odBoxOk 16
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_11 :
    b6q1_03bba_odBoxOk 16
      ⟨79, 81, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_12 :
    b6q1_03bba_odBoxOk 16
      ⟨81, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_13 :
    b6q1_03bba_odBoxOk 16
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_14 :
    b6q1_03bba_odBoxOk 16
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_15 :
    b6q1_03bba_odBoxOk 16
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_16 :
    b6q1_03bba_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_17 :
    b6q1_03bba_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_18 :
    b6q1_03bba_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_19 :
    b6q1_03bba_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_20 :
    b6q1_03bba_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_21 :
    b6q1_03bba_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_22 :
    b6q1_03bba_odBoxOk 16
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_23 :
    b6q1_03bba_odBoxOk 16
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_24 :
    b6q1_03bba_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_25 :
    b6q1_03bba_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_26 :
    b6q1_03bba_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_27 :
    b6q1_03bba_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_28 :
    b6q1_03bba_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_29 :
    b6q1_03bba_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_30 :
    b6q1_03bba_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_31 :
    b6q1_03bba_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_32 :
    b6q1_03bba_odBoxOk 16
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_33 :
    b6q1_03bba_odBoxOk 16
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_34 :
    b6q1_03bba_odBoxOk 16
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_35 :
    b6q1_03bba_odBoxOk 16
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_36 :
    b6q1_03bba_odBoxOk 16
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_37 :
    b6q1_03bba_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_38 :
    b6q1_03bba_odBoxOk 16
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od16_39 :
    b6q1_03bba_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 16
      48 1 17 1 b6q1_03bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od16_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od17_0 :
    b6q1_03bba_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_1 :
    b6q1_03bba_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_2 :
    b6q1_03bba_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_3 :
    b6q1_03bba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_4 :
    b6q1_03bba_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_5 :
    b6q1_03bba_odBoxOk 17
      ⟨77, 79, 4, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_6 :
    b6q1_03bba_odBoxOk 17
      ⟨79, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_7 :
    b6q1_03bba_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_8 :
    b6q1_03bba_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_9 :
    b6q1_03bba_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_10 :
    b6q1_03bba_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_11 :
    b6q1_03bba_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_12 :
    b6q1_03bba_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_13 :
    b6q1_03bba_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_14 :
    b6q1_03bba_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_15 :
    b6q1_03bba_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_16 :
    b6q1_03bba_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_17 :
    b6q1_03bba_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_18 :
    b6q1_03bba_odBoxOk 17
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_19 :
    b6q1_03bba_odBoxOk 17
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_20 :
    b6q1_03bba_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_21 :
    b6q1_03bba_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_22 :
    b6q1_03bba_odBoxOk 17
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_23 :
    b6q1_03bba_odBoxOk 17
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_24 :
    b6q1_03bba_odBoxOk 17
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_25 :
    b6q1_03bba_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_26 :
    b6q1_03bba_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_27 :
    b6q1_03bba_odBoxOk 17
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_28 :
    b6q1_03bba_odBoxOk 17
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_29 :
    b6q1_03bba_odBoxOk 17
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_30 :
    b6q1_03bba_odBoxOk 17
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_31 :
    b6q1_03bba_odBoxOk 17
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_32 :
    b6q1_03bba_odBoxOk 17
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_33 :
    b6q1_03bba_odBoxOk 17
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_34 :
    b6q1_03bba_odBoxOk 17
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_35 :
    b6q1_03bba_odBoxOk 17
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_36 :
    b6q1_03bba_odBoxOk 17
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_37 :
    b6q1_03bba_odBoxOk 17
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od17_38 :
    b6q1_03bba_odBoxOk 17
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 17
      48 1 18 1 b6q1_03bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od17_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od18_0 :
    b6q1_03bba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_1 :
    b6q1_03bba_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_2 :
    b6q1_03bba_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_3 :
    b6q1_03bba_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_4 :
    b6q1_03bba_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_5 :
    b6q1_03bba_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_6 :
    b6q1_03bba_odBoxOk 18
      ⟨41, 42, 2, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_7 :
    b6q1_03bba_odBoxOk 18
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_8 :
    b6q1_03bba_odBoxOk 18
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_9 :
    b6q1_03bba_odBoxOk 18
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_10 :
    b6q1_03bba_odBoxOk 18
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_11 :
    b6q1_03bba_odBoxOk 18
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_12 :
    b6q1_03bba_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_13 :
    b6q1_03bba_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_14 :
    b6q1_03bba_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_15 :
    b6q1_03bba_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_16 :
    b6q1_03bba_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_17 :
    b6q1_03bba_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_18 :
    b6q1_03bba_odBoxOk 18
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_19 :
    b6q1_03bba_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_20 :
    b6q1_03bba_odBoxOk 18
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_21 :
    b6q1_03bba_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_22 :
    b6q1_03bba_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_23 :
    b6q1_03bba_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_24 :
    b6q1_03bba_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_25 :
    b6q1_03bba_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_26 :
    b6q1_03bba_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_27 :
    b6q1_03bba_odBoxOk 18
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_28 :
    b6q1_03bba_odBoxOk 18
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_29 :
    b6q1_03bba_odBoxOk 18
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_30 :
    b6q1_03bba_odBoxOk 18
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_31 :
    b6q1_03bba_odBoxOk 18
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_32 :
    b6q1_03bba_odBoxOk 18
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_33 :
    b6q1_03bba_odBoxOk 18
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od18_34 :
    b6q1_03bba_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 18
      48 1 19 1 b6q1_03bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od18_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od19_0 :
    b6q1_03bba_odBoxOk 19
      ⟨40, 41, 2, 28, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_1 :
    b6q1_03bba_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_2 :
    b6q1_03bba_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_3 :
    b6q1_03bba_odBoxOk 19
      ⟨42, 43, 2, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_4 :
    b6q1_03bba_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_5 :
    b6q1_03bba_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_6 :
    b6q1_03bba_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_7 :
    b6q1_03bba_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_8 :
    b6q1_03bba_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_9 :
    b6q1_03bba_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_10 :
    b6q1_03bba_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_11 :
    b6q1_03bba_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_12 :
    b6q1_03bba_odBoxOk 19
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_13 :
    b6q1_03bba_odBoxOk 19
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_14 :
    b6q1_03bba_odBoxOk 19
      ⟨53, 55, 2, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_15 :
    b6q1_03bba_odBoxOk 19
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_16 :
    b6q1_03bba_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_17 :
    b6q1_03bba_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_18 :
    b6q1_03bba_odBoxOk 19
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_19 :
    b6q1_03bba_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_20 :
    b6q1_03bba_odBoxOk 19
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_21 :
    b6q1_03bba_odBoxOk 19
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_22 :
    b6q1_03bba_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_23 :
    b6q1_03bba_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_24 :
    b6q1_03bba_odBoxOk 19
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_25 :
    b6q1_03bba_odBoxOk 19
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_26 :
    b6q1_03bba_odBoxOk 19
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_27 :
    b6q1_03bba_odBoxOk 19
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_28 :
    b6q1_03bba_odBoxOk 19
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_29 :
    b6q1_03bba_odBoxOk 19
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_30 :
    b6q1_03bba_odBoxOk 19
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_31 :
    b6q1_03bba_odBoxOk 19
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_32 :
    b6q1_03bba_odBoxOk 19
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_33 :
    b6q1_03bba_odBoxOk 19
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od19_34 :
    b6q1_03bba_odBoxOk 19
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 19
      48 1 20 1 b6q1_03bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od19_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od20_0 :
    b6q1_03bba_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_1 :
    b6q1_03bba_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_2 :
    b6q1_03bba_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_3 :
    b6q1_03bba_odBoxOk 20
      ⟨87, 89, 4, 27, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_4 :
    b6q1_03bba_odBoxOk 20
      ⟨89, 91, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_5 :
    b6q1_03bba_odBoxOk 20
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_6 :
    b6q1_03bba_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_7 :
    b6q1_03bba_odBoxOk 20
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_8 :
    b6q1_03bba_odBoxOk 20
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_9 :
    b6q1_03bba_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_10 :
    b6q1_03bba_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_11 :
    b6q1_03bba_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_12 :
    b6q1_03bba_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_13 :
    b6q1_03bba_odBoxOk 20
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_14 :
    b6q1_03bba_odBoxOk 20
      ⟨109, 113, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_15 :
    b6q1_03bba_odBoxOk 20
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_16 :
    b6q1_03bba_odBoxOk 20
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_17 :
    b6q1_03bba_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_18 :
    b6q1_03bba_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_19 :
    b6q1_03bba_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_20 :
    b6q1_03bba_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_21 :
    b6q1_03bba_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_22 :
    b6q1_03bba_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_23 :
    b6q1_03bba_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_24 :
    b6q1_03bba_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_25 :
    b6q1_03bba_odBoxOk 20
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_26 :
    b6q1_03bba_odBoxOk 20
      ⟨157, 165, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_27 :
    b6q1_03bba_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_28 :
    b6q1_03bba_odBoxOk 20
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_29 :
    b6q1_03bba_odBoxOk 20
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od20_30 :
    b6q1_03bba_odBoxOk 20
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 20
      48 1 21 1 b6q1_03bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od20_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od21_0 :
    b6q1_03bba_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_1 :
    b6q1_03bba_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_2 :
    b6q1_03bba_odBoxOk 21
      ⟨91, 93, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_3 :
    b6q1_03bba_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_4 :
    b6q1_03bba_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_5 :
    b6q1_03bba_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_6 :
    b6q1_03bba_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_7 :
    b6q1_03bba_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_8 :
    b6q1_03bba_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_9 :
    b6q1_03bba_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_10 :
    b6q1_03bba_odBoxOk 21
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_11 :
    b6q1_03bba_odBoxOk 21
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_12 :
    b6q1_03bba_odBoxOk 21
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_13 :
    b6q1_03bba_odBoxOk 21
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_14 :
    b6q1_03bba_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_15 :
    b6q1_03bba_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_16 :
    b6q1_03bba_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_17 :
    b6q1_03bba_odBoxOk 21
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_18 :
    b6q1_03bba_odBoxOk 21
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_19 :
    b6q1_03bba_odBoxOk 21
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_20 :
    b6q1_03bba_odBoxOk 21
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_21 :
    b6q1_03bba_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_22 :
    b6q1_03bba_odBoxOk 21
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_23 :
    b6q1_03bba_odBoxOk 21
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_24 :
    b6q1_03bba_odBoxOk 21
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_25 :
    b6q1_03bba_odBoxOk 21
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_26 :
    b6q1_03bba_odBoxOk 21
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_27 :
    b6q1_03bba_odBoxOk 21
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_28 :
    b6q1_03bba_odBoxOk 21
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_29 :
    b6q1_03bba_odBoxOk 21
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_30 :
    b6q1_03bba_odBoxOk 21
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od21_31 :
    b6q1_03bba_odBoxOk 21
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 21
      48 1 22 1 b6q1_03bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od21_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od22_0 :
    b6q1_03bba_odBoxOk 22
      ⟨46, 47, 2, 25, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_1 :
    b6q1_03bba_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_2 :
    b6q1_03bba_odBoxOk 22
      ⟨95, 97, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_3 :
    b6q1_03bba_odBoxOk 22
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_4 :
    b6q1_03bba_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_5 :
    b6q1_03bba_odBoxOk 22
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_6 :
    b6q1_03bba_odBoxOk 22
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_7 :
    b6q1_03bba_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_8 :
    b6q1_03bba_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_9 :
    b6q1_03bba_odBoxOk 22
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_10 :
    b6q1_03bba_odBoxOk 22
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_11 :
    b6q1_03bba_odBoxOk 22
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_12 :
    b6q1_03bba_odBoxOk 22
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_13 :
    b6q1_03bba_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_14 :
    b6q1_03bba_odBoxOk 22
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_15 :
    b6q1_03bba_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_16 :
    b6q1_03bba_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_17 :
    b6q1_03bba_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_18 :
    b6q1_03bba_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_19 :
    b6q1_03bba_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_20 :
    b6q1_03bba_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_21 :
    b6q1_03bba_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_22 :
    b6q1_03bba_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_23 :
    b6q1_03bba_odBoxOk 22
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_24 :
    b6q1_03bba_odBoxOk 22
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_25 :
    b6q1_03bba_odBoxOk 22
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od22_26 :
    b6q1_03bba_odBoxOk 22
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 22
      48 1 23 1 b6q1_03bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od22_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od23_0 :
    b6q1_03bba_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_1 :
    b6q1_03bba_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_2 :
    b6q1_03bba_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_3 :
    b6q1_03bba_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_4 :
    b6q1_03bba_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_5 :
    b6q1_03bba_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_6 :
    b6q1_03bba_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_7 :
    b6q1_03bba_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_8 :
    b6q1_03bba_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_9 :
    b6q1_03bba_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_10 :
    b6q1_03bba_odBoxOk 23
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_11 :
    b6q1_03bba_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_12 :
    b6q1_03bba_odBoxOk 23
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_13 :
    b6q1_03bba_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_14 :
    b6q1_03bba_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_15 :
    b6q1_03bba_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_16 :
    b6q1_03bba_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_17 :
    b6q1_03bba_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_18 :
    b6q1_03bba_odBoxOk 23
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_19 :
    b6q1_03bba_odBoxOk 23
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_20 :
    b6q1_03bba_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_21 :
    b6q1_03bba_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_22 :
    b6q1_03bba_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_23 :
    b6q1_03bba_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_24 :
    b6q1_03bba_odBoxOk 23
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_25 :
    b6q1_03bba_odBoxOk 23
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_26 :
    b6q1_03bba_odBoxOk 23
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_27 :
    b6q1_03bba_odBoxOk 23
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od23_28 :
    b6q1_03bba_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 23
      48 1 24 1 b6q1_03bba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od23_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bba_od24_0 :
    b6q1_03bba_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_1 :
    b6q1_03bba_odBoxOk 24
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_2 :
    b6q1_03bba_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_3 :
    b6q1_03bba_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_4 :
    b6q1_03bba_odBoxOk 24
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_5 :
    b6q1_03bba_odBoxOk 24
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_6 :
    b6q1_03bba_odBoxOk 24
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_7 :
    b6q1_03bba_odBoxOk 24
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_8 :
    b6q1_03bba_odBoxOk 24
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_9 :
    b6q1_03bba_odBoxOk 24
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_10 :
    b6q1_03bba_odBoxOk 24
      ⟨119, 123, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_11 :
    b6q1_03bba_odBoxOk 24
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_12 :
    b6q1_03bba_odBoxOk 24
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_13 :
    b6q1_03bba_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_14 :
    b6q1_03bba_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_15 :
    b6q1_03bba_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_16 :
    b6q1_03bba_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_17 :
    b6q1_03bba_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_18 :
    b6q1_03bba_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_19 :
    b6q1_03bba_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_20 :
    b6q1_03bba_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_21 :
    b6q1_03bba_odBoxOk 24
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_22 :
    b6q1_03bba_odBoxOk 24
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_23 :
    b6q1_03bba_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od24_24 :
    b6q1_03bba_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6q1_03bba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 24
      48 1 25 1 b6q1_03bba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_od24_24 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
