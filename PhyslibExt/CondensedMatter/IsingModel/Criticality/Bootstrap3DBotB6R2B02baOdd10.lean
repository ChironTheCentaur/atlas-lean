/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02baCore

/-!
# Mixed Odd Chunk 10 for `[0.518225,0.5184]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `b6r2b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02ba_od10_0 :
    b6r2b_02ba_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_1 :
    b6r2b_02ba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_2 :
    b6r2b_02ba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_3 :
    b6r2b_02ba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_4 :
    b6r2b_02ba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_5 :
    b6r2b_02ba_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_6 :
    b6r2b_02ba_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_7 :
    b6r2b_02ba_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_8 :
    b6r2b_02ba_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_9 :
    b6r2b_02ba_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_10 :
    b6r2b_02ba_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_11 :
    b6r2b_02ba_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_12 :
    b6r2b_02ba_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_13 :
    b6r2b_02ba_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_14 :
    b6r2b_02ba_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_15 :
    b6r2b_02ba_odBoxOk 10
      ⟨52, 53, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_16 :
    b6r2b_02ba_odBoxOk 10
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_17 :
    b6r2b_02ba_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_18 :
    b6r2b_02ba_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_19 :
    b6r2b_02ba_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_20 :
    b6r2b_02ba_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_21 :
    b6r2b_02ba_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_22 :
    b6r2b_02ba_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_23 :
    b6r2b_02ba_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_24 :
    b6r2b_02ba_odBoxOk 10
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_25 :
    b6r2b_02ba_odBoxOk 10
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_26 :
    b6r2b_02ba_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_27 :
    b6r2b_02ba_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_28 :
    b6r2b_02ba_odBoxOk 10
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_29 :
    b6r2b_02ba_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_30 :
    b6r2b_02ba_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_31 :
    b6r2b_02ba_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_32 :
    b6r2b_02ba_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_33 :
    b6r2b_02ba_odBoxOk 10
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_34 :
    b6r2b_02ba_odBoxOk 10
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_35 :
    b6r2b_02ba_odBoxOk 10
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_36 :
    b6r2b_02ba_odBoxOk 10
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_37 :
    b6r2b_02ba_odBoxOk 10
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_38 :
    b6r2b_02ba_odBoxOk 10
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_39 :
    b6r2b_02ba_odBoxOk 10
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_40 :
    b6r2b_02ba_odBoxOk 10
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_41 :
    b6r2b_02ba_odBoxOk 10
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_42 :
    b6r2b_02ba_odBoxOk 10
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_43 :
    b6r2b_02ba_odBoxOk 10
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_44 :
    b6r2b_02ba_odBoxOk 10
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_45 :
    b6r2b_02ba_odBoxOk 10
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_46 :
    b6r2b_02ba_odBoxOk 10
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_47 :
    b6r2b_02ba_odBoxOk 10
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_48 :
    b6r2b_02ba_odBoxOk 10
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_49 :
    b6r2b_02ba_odBoxOk 10
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_50 :
    b6r2b_02ba_odBoxOk 10
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od10_51 :
    b6r2b_02ba_odBoxOk 10
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r2b_02ba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 10
      48 1 11 1 b6r2b_02ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od10_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2b_02ba_od11_0 :
    b6r2b_02ba_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_1 :
    b6r2b_02ba_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_2 :
    b6r2b_02ba_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_3 :
    b6r2b_02ba_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_4 :
    b6r2b_02ba_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_5 :
    b6r2b_02ba_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_6 :
    b6r2b_02ba_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_7 :
    b6r2b_02ba_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_8 :
    b6r2b_02ba_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_9 :
    b6r2b_02ba_odBoxOk 11
      ⟨105, 107, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_10 :
    b6r2b_02ba_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_11 :
    b6r2b_02ba_odBoxOk 11
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_12 :
    b6r2b_02ba_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_13 :
    b6r2b_02ba_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_14 :
    b6r2b_02ba_odBoxOk 11
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_15 :
    b6r2b_02ba_odBoxOk 11
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_16 :
    b6r2b_02ba_odBoxOk 11
      ⟨119, 123, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_17 :
    b6r2b_02ba_odBoxOk 11
      ⟨123, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_18 :
    b6r2b_02ba_odBoxOk 11
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_19 :
    b6r2b_02ba_odBoxOk 11
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_20 :
    b6r2b_02ba_odBoxOk 11
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_21 :
    b6r2b_02ba_odBoxOk 11
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_22 :
    b6r2b_02ba_odBoxOk 11
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_23 :
    b6r2b_02ba_odBoxOk 11
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_24 :
    b6r2b_02ba_odBoxOk 11
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_25 :
    b6r2b_02ba_odBoxOk 11
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_26 :
    b6r2b_02ba_odBoxOk 11
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_27 :
    b6r2b_02ba_odBoxOk 11
      ⟨163, 167, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_28 :
    b6r2b_02ba_odBoxOk 11
      ⟨167, 175, 8, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_29 :
    b6r2b_02ba_odBoxOk 11
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_30 :
    b6r2b_02ba_odBoxOk 11
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_31 :
    b6r2b_02ba_odBoxOk 11
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_32 :
    b6r2b_02ba_odBoxOk 11
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_33 :
    b6r2b_02ba_odBoxOk 11
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_34 :
    b6r2b_02ba_odBoxOk 11
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_35 :
    b6r2b_02ba_odBoxOk 11
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_36 :
    b6r2b_02ba_odBoxOk 11
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_37 :
    b6r2b_02ba_odBoxOk 11
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_38 :
    b6r2b_02ba_odBoxOk 11
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_39 :
    b6r2b_02ba_odBoxOk 11
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_40 :
    b6r2b_02ba_odBoxOk 11
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_41 :
    b6r2b_02ba_odBoxOk 11
      ⟨271, 287, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_42 :
    b6r2b_02ba_odBoxOk 11
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_43 :
    b6r2b_02ba_odBoxOk 11
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_44 :
    b6r2b_02ba_odBoxOk 11
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_45 :
    b6r2b_02ba_odBoxOk 11
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_46 :
    b6r2b_02ba_odBoxOk 11
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od11_47 :
    b6r2b_02ba_odBoxOk 11
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r2b_02ba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 11
      48 1 12 1 b6r2b_02ba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od11_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2b_02ba_od12_0 :
    b6r2b_02ba_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_1 :
    b6r2b_02ba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_2 :
    b6r2b_02ba_odBoxOk 12
      ⟨54, 55, 4, 35, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_3 :
    b6r2b_02ba_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_4 :
    b6r2b_02ba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_5 :
    b6r2b_02ba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_6 :
    b6r2b_02ba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_7 :
    b6r2b_02ba_odBoxOk 12
      ⟨59, 60, 4, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_8 :
    b6r2b_02ba_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_9 :
    b6r2b_02ba_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_10 :
    b6r2b_02ba_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_11 :
    b6r2b_02ba_odBoxOk 12
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_12 :
    b6r2b_02ba_odBoxOk 12
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_13 :
    b6r2b_02ba_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_14 :
    b6r2b_02ba_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_15 :
    b6r2b_02ba_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_16 :
    b6r2b_02ba_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_17 :
    b6r2b_02ba_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_18 :
    b6r2b_02ba_odBoxOk 12
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_19 :
    b6r2b_02ba_odBoxOk 12
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_20 :
    b6r2b_02ba_odBoxOk 12
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_21 :
    b6r2b_02ba_odBoxOk 12
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_22 :
    b6r2b_02ba_odBoxOk 12
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_23 :
    b6r2b_02ba_odBoxOk 12
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_24 :
    b6r2b_02ba_odBoxOk 12
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_25 :
    b6r2b_02ba_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_26 :
    b6r2b_02ba_odBoxOk 12
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_27 :
    b6r2b_02ba_odBoxOk 12
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_28 :
    b6r2b_02ba_odBoxOk 12
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_29 :
    b6r2b_02ba_odBoxOk 12
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_30 :
    b6r2b_02ba_odBoxOk 12
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_31 :
    b6r2b_02ba_odBoxOk 12
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_32 :
    b6r2b_02ba_odBoxOk 12
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_33 :
    b6r2b_02ba_odBoxOk 12
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_34 :
    b6r2b_02ba_odBoxOk 12
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_35 :
    b6r2b_02ba_odBoxOk 12
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_36 :
    b6r2b_02ba_odBoxOk 12
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od12_37 :
    b6r2b_02ba_odBoxOk 12
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r2b_02ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 12
      48 1 13 1 b6r2b_02ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od12_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
