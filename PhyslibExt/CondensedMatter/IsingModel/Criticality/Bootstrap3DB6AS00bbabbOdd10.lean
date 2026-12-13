/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCore

/-!
# Mixed Odd Chunk 10 for `[0.518312,0.5184]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `b6as_00bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbabb_od10_0 :
    b6as_00bbabb_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_1 :
    b6as_00bbabb_odBoxOk 10
      ⟨89, 90, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_2 :
    b6as_00bbabb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_3 :
    b6as_00bbabb_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_4 :
    b6as_00bbabb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_5 :
    b6as_00bbabb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_6 :
    b6as_00bbabb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_7 :
    b6as_00bbabb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_8 :
    b6as_00bbabb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_9 :
    b6as_00bbabb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_10 :
    b6as_00bbabb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_11 :
    b6as_00bbabb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_12 :
    b6as_00bbabb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_13 :
    b6as_00bbabb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_14 :
    b6as_00bbabb_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_15 :
    b6as_00bbabb_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_16 :
    b6as_00bbabb_odBoxOk 10
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_17 :
    b6as_00bbabb_odBoxOk 10
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_18 :
    b6as_00bbabb_odBoxOk 10
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_19 :
    b6as_00bbabb_odBoxOk 10
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_20 :
    b6as_00bbabb_odBoxOk 10
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_21 :
    b6as_00bbabb_odBoxOk 10
      ⟨109, 110, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_22 :
    b6as_00bbabb_odBoxOk 10
      ⟨110, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_23 :
    b6as_00bbabb_odBoxOk 10
      ⟨111, 112, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_24 :
    b6as_00bbabb_odBoxOk 10
      ⟨56, 57, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_25 :
    b6as_00bbabb_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_26 :
    b6as_00bbabb_odBoxOk 10
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_27 :
    b6as_00bbabb_odBoxOk 10
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_28 :
    b6as_00bbabb_odBoxOk 10
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_29 :
    b6as_00bbabb_odBoxOk 10
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_30 :
    b6as_00bbabb_odBoxOk 10
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_31 :
    b6as_00bbabb_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_32 :
    b6as_00bbabb_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_33 :
    b6as_00bbabb_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_34 :
    b6as_00bbabb_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_35 :
    b6as_00bbabb_odBoxOk 10
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_36 :
    b6as_00bbabb_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_37 :
    b6as_00bbabb_odBoxOk 10
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_38 :
    b6as_00bbabb_odBoxOk 10
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_39 :
    b6as_00bbabb_odBoxOk 10
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_40 :
    b6as_00bbabb_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_41 :
    b6as_00bbabb_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_42 :
    b6as_00bbabb_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_43 :
    b6as_00bbabb_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_44 :
    b6as_00bbabb_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_45 :
    b6as_00bbabb_odBoxOk 10
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_46 :
    b6as_00bbabb_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_47 :
    b6as_00bbabb_odBoxOk 10
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_48 :
    b6as_00bbabb_odBoxOk 10
      ⟨91, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_49 :
    b6as_00bbabb_odBoxOk 10
      ⟨93, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_50 :
    b6as_00bbabb_odBoxOk 10
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_51 :
    b6as_00bbabb_odBoxOk 10
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_52 :
    b6as_00bbabb_odBoxOk 10
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_53 :
    b6as_00bbabb_odBoxOk 10
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_54 :
    b6as_00bbabb_odBoxOk 10
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_55 :
    b6as_00bbabb_odBoxOk 10
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_56 :
    b6as_00bbabb_odBoxOk 10
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_57 :
    b6as_00bbabb_odBoxOk 10
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_58 :
    b6as_00bbabb_odBoxOk 10
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_59 :
    b6as_00bbabb_odBoxOk 10
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_60 :
    b6as_00bbabb_odBoxOk 10
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_61 :
    b6as_00bbabb_odBoxOk 10
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_62 :
    b6as_00bbabb_odBoxOk 10
      ⟨145, 153, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_63 :
    b6as_00bbabb_odBoxOk 10
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_64 :
    b6as_00bbabb_odBoxOk 10
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_65 :
    b6as_00bbabb_odBoxOk 10
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_66 :
    b6as_00bbabb_odBoxOk 10
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od10_67 :
    b6as_00bbabb_odBoxOk 10
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6as_00bbabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 10
      48 1 11 1 b6as_00bbabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od10_67 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od11_0 :
    b6as_00bbabb_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_1 :
    b6as_00bbabb_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_2 :
    b6as_00bbabb_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_3 :
    b6as_00bbabb_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_4 :
    b6as_00bbabb_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_5 :
    b6as_00bbabb_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_6 :
    b6as_00bbabb_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_7 :
    b6as_00bbabb_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_8 :
    b6as_00bbabb_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_9 :
    b6as_00bbabb_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_10 :
    b6as_00bbabb_odBoxOk 11
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_11 :
    b6as_00bbabb_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_12 :
    b6as_00bbabb_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_13 :
    b6as_00bbabb_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_14 :
    b6as_00bbabb_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_15 :
    b6as_00bbabb_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_16 :
    b6as_00bbabb_odBoxOk 11
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_17 :
    b6as_00bbabb_odBoxOk 11
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_18 :
    b6as_00bbabb_odBoxOk 11
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_19 :
    b6as_00bbabb_odBoxOk 11
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_20 :
    b6as_00bbabb_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_21 :
    b6as_00bbabb_odBoxOk 11
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_22 :
    b6as_00bbabb_odBoxOk 11
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_23 :
    b6as_00bbabb_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_24 :
    b6as_00bbabb_odBoxOk 11
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_25 :
    b6as_00bbabb_odBoxOk 11
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_26 :
    b6as_00bbabb_odBoxOk 11
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_27 :
    b6as_00bbabb_odBoxOk 11
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_28 :
    b6as_00bbabb_odBoxOk 11
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_29 :
    b6as_00bbabb_odBoxOk 11
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_30 :
    b6as_00bbabb_odBoxOk 11
      ⟨85, 87, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_31 :
    b6as_00bbabb_odBoxOk 11
      ⟨87, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_32 :
    b6as_00bbabb_odBoxOk 11
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_33 :
    b6as_00bbabb_odBoxOk 11
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_34 :
    b6as_00bbabb_odBoxOk 11
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_35 :
    b6as_00bbabb_odBoxOk 11
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_36 :
    b6as_00bbabb_odBoxOk 11
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_37 :
    b6as_00bbabb_odBoxOk 11
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_38 :
    b6as_00bbabb_odBoxOk 11
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_39 :
    b6as_00bbabb_odBoxOk 11
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_40 :
    b6as_00bbabb_odBoxOk 11
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_41 :
    b6as_00bbabb_odBoxOk 11
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_42 :
    b6as_00bbabb_odBoxOk 11
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_43 :
    b6as_00bbabb_odBoxOk 11
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_44 :
    b6as_00bbabb_odBoxOk 11
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_45 :
    b6as_00bbabb_odBoxOk 11
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_46 :
    b6as_00bbabb_odBoxOk 11
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_47 :
    b6as_00bbabb_odBoxOk 11
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_48 :
    b6as_00bbabb_odBoxOk 11
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_49 :
    b6as_00bbabb_odBoxOk 11
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_50 :
    b6as_00bbabb_odBoxOk 11
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_51 :
    b6as_00bbabb_odBoxOk 11
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od11_52 :
    b6as_00bbabb_odBoxOk 11
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6as_00bbabb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 11
      48 1 12 1 b6as_00bbabb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od11_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6as_00bbabb_od12_0 :
    b6as_00bbabb_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_1 :
    b6as_00bbabb_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_2 :
    b6as_00bbabb_odBoxOk 12
      ⟨54, 55, 4, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_3 :
    b6as_00bbabb_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_4 :
    b6as_00bbabb_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_5 :
    b6as_00bbabb_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_6 :
    b6as_00bbabb_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_7 :
    b6as_00bbabb_odBoxOk 12
      ⟨59, 60, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_8 :
    b6as_00bbabb_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_9 :
    b6as_00bbabb_odBoxOk 12
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_10 :
    b6as_00bbabb_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_11 :
    b6as_00bbabb_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_12 :
    b6as_00bbabb_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_13 :
    b6as_00bbabb_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_14 :
    b6as_00bbabb_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_15 :
    b6as_00bbabb_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_16 :
    b6as_00bbabb_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_17 :
    b6as_00bbabb_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_18 :
    b6as_00bbabb_odBoxOk 12
      ⟨35, 36, 2, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_19 :
    b6as_00bbabb_odBoxOk 12
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_20 :
    b6as_00bbabb_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_21 :
    b6as_00bbabb_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_22 :
    b6as_00bbabb_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_23 :
    b6as_00bbabb_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_24 :
    b6as_00bbabb_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_25 :
    b6as_00bbabb_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_26 :
    b6as_00bbabb_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_27 :
    b6as_00bbabb_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_28 :
    b6as_00bbabb_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_29 :
    b6as_00bbabb_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_30 :
    b6as_00bbabb_odBoxOk 12
      ⟨47, 49, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_31 :
    b6as_00bbabb_odBoxOk 12
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_32 :
    b6as_00bbabb_odBoxOk 12
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_33 :
    b6as_00bbabb_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_34 :
    b6as_00bbabb_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_35 :
    b6as_00bbabb_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_36 :
    b6as_00bbabb_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_37 :
    b6as_00bbabb_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_38 :
    b6as_00bbabb_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_39 :
    b6as_00bbabb_odBoxOk 12
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_40 :
    b6as_00bbabb_odBoxOk 12
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_41 :
    b6as_00bbabb_odBoxOk 12
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_42 :
    b6as_00bbabb_odBoxOk 12
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_43 :
    b6as_00bbabb_odBoxOk 12
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_44 :
    b6as_00bbabb_odBoxOk 12
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_45 :
    b6as_00bbabb_odBoxOk 12
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_46 :
    b6as_00bbabb_odBoxOk 12
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_47 :
    b6as_00bbabb_odBoxOk 12
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od12_48 :
    b6as_00bbabb_odBoxOk 12
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6as_00bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 12
      48 1 13 1 b6as_00bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od12_48 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
