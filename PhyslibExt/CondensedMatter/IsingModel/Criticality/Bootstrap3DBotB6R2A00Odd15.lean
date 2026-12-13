/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A00Core

/-!
# Mixed Odd Chunk 15 for `[0.517,0.51735]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..22]` for `b6r2a_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_00_od19_0 :
    b6r2a_00_odBoxOk 19
      ⟨80, 81, 4, 28, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_1 :
    b6r2a_00_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_2 :
    b6r2a_00_odBoxOk 19
      ⟨82, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_3 :
    b6r2a_00_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_4 :
    b6r2a_00_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_5 :
    b6r2a_00_odBoxOk 19
      ⟨85, 86, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_6 :
    b6r2a_00_odBoxOk 19
      ⟨86, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_7 :
    b6r2a_00_odBoxOk 19
      ⟨87, 88, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_8 :
    b6r2a_00_odBoxOk 19
      ⟨44, 45, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_9 :
    b6r2a_00_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_10 :
    b6r2a_00_odBoxOk 19
      ⟨46, 47, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_11 :
    b6r2a_00_odBoxOk 19
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_12 :
    b6r2a_00_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_13 :
    b6r2a_00_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_14 :
    b6r2a_00_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_15 :
    b6r2a_00_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_16 :
    b6r2a_00_odBoxOk 19
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_17 :
    b6r2a_00_odBoxOk 19
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_18 :
    b6r2a_00_odBoxOk 19
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_19 :
    b6r2a_00_odBoxOk 19
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_20 :
    b6r2a_00_odBoxOk 19
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_21 :
    b6r2a_00_odBoxOk 19
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_22 :
    b6r2a_00_odBoxOk 19
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_23 :
    b6r2a_00_odBoxOk 19
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_24 :
    b6r2a_00_odBoxOk 19
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_25 :
    b6r2a_00_odBoxOk 19
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_26 :
    b6r2a_00_odBoxOk 19
      ⟨31, 32, 1, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_27 :
    b6r2a_00_odBoxOk 19
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_28 :
    b6r2a_00_odBoxOk 19
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_29 :
    b6r2a_00_odBoxOk 19
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_30 :
    b6r2a_00_odBoxOk 19
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_31 :
    b6r2a_00_odBoxOk 19
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_32 :
    b6r2a_00_odBoxOk 19
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_33 :
    b6r2a_00_odBoxOk 19
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_34 :
    b6r2a_00_odBoxOk 19
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_35 :
    b6r2a_00_odBoxOk 19
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_36 :
    b6r2a_00_odBoxOk 19
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_37 :
    b6r2a_00_odBoxOk 19
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_38 :
    b6r2a_00_odBoxOk 19
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_39 :
    b6r2a_00_odBoxOk 19
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_40 :
    b6r2a_00_odBoxOk 19
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_41 :
    b6r2a_00_odBoxOk 19
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od19_42 :
    b6r2a_00_odBoxOk 19
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 19
      48 1 20 1 b6r2a_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od19_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_00_od20_0 :
    b6r2a_00_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_1 :
    b6r2a_00_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_2 :
    b6r2a_00_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_3 :
    b6r2a_00_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_4 :
    b6r2a_00_odBoxOk 20
      ⟨88, 89, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_5 :
    b6r2a_00_odBoxOk 20
      ⟨89, 90, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_6 :
    b6r2a_00_odBoxOk 20
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_7 :
    b6r2a_00_odBoxOk 20
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_8 :
    b6r2a_00_odBoxOk 20
      ⟨92, 93, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_9 :
    b6r2a_00_odBoxOk 20
      ⟨93, 94, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_10 :
    b6r2a_00_odBoxOk 20
      ⟨94, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_11 :
    b6r2a_00_odBoxOk 20
      ⟨95, 96, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_12 :
    b6r2a_00_odBoxOk 20
      ⟨96, 97, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_13 :
    b6r2a_00_odBoxOk 20
      ⟨97, 98, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_14 :
    b6r2a_00_odBoxOk 20
      ⟨49, 50, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_15 :
    b6r2a_00_odBoxOk 20
      ⟨50, 51, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_16 :
    b6r2a_00_odBoxOk 20
      ⟨51, 52, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_17 :
    b6r2a_00_odBoxOk 20
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_18 :
    b6r2a_00_odBoxOk 20
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_19 :
    b6r2a_00_odBoxOk 20
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_20 :
    b6r2a_00_odBoxOk 20
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_21 :
    b6r2a_00_odBoxOk 20
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_22 :
    b6r2a_00_odBoxOk 20
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_23 :
    b6r2a_00_odBoxOk 20
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_24 :
    b6r2a_00_odBoxOk 20
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_25 :
    b6r2a_00_odBoxOk 20
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_26 :
    b6r2a_00_odBoxOk 20
      ⟨61, 63, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_27 :
    b6r2a_00_odBoxOk 20
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_28 :
    b6r2a_00_odBoxOk 20
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_29 :
    b6r2a_00_odBoxOk 20
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_30 :
    b6r2a_00_odBoxOk 20
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_31 :
    b6r2a_00_odBoxOk 20
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_32 :
    b6r2a_00_odBoxOk 20
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_33 :
    b6r2a_00_odBoxOk 20
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_34 :
    b6r2a_00_odBoxOk 20
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_35 :
    b6r2a_00_odBoxOk 20
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_36 :
    b6r2a_00_odBoxOk 20
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_37 :
    b6r2a_00_odBoxOk 20
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_38 :
    b6r2a_00_odBoxOk 20
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_39 :
    b6r2a_00_odBoxOk 20
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_40 :
    b6r2a_00_odBoxOk 20
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od20_41 :
    b6r2a_00_odBoxOk 20
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 20
      48 1 21 1 b6r2a_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od20_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_00_od21_0 :
    b6r2a_00_odBoxOk 21
      ⟨88, 89, 4, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_1 :
    b6r2a_00_odBoxOk 21
      ⟨89, 90, 4, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_2 :
    b6r2a_00_odBoxOk 21
      ⟨90, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_3 :
    b6r2a_00_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_4 :
    b6r2a_00_odBoxOk 21
      ⟨92, 93, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_5 :
    b6r2a_00_odBoxOk 21
      ⟨93, 94, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_6 :
    b6r2a_00_odBoxOk 21
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_7 :
    b6r2a_00_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_8 :
    b6r2a_00_odBoxOk 21
      ⟨49, 50, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_9 :
    b6r2a_00_odBoxOk 21
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_10 :
    b6r2a_00_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_11 :
    b6r2a_00_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_12 :
    b6r2a_00_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_13 :
    b6r2a_00_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_14 :
    b6r2a_00_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_15 :
    b6r2a_00_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_16 :
    b6r2a_00_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_17 :
    b6r2a_00_odBoxOk 21
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_18 :
    b6r2a_00_odBoxOk 21
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_19 :
    b6r2a_00_odBoxOk 21
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_20 :
    b6r2a_00_odBoxOk 21
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_21 :
    b6r2a_00_odBoxOk 21
      ⟨31, 32, 1, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_22 :
    b6r2a_00_odBoxOk 21
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_23 :
    b6r2a_00_odBoxOk 21
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_24 :
    b6r2a_00_odBoxOk 21
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_25 :
    b6r2a_00_odBoxOk 21
      ⟨35, 36, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_26 :
    b6r2a_00_odBoxOk 21
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_27 :
    b6r2a_00_odBoxOk 21
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_28 :
    b6r2a_00_odBoxOk 21
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_29 :
    b6r2a_00_odBoxOk 21
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_30 :
    b6r2a_00_odBoxOk 21
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_31 :
    b6r2a_00_odBoxOk 21
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_32 :
    b6r2a_00_odBoxOk 21
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_33 :
    b6r2a_00_odBoxOk 21
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_34 :
    b6r2a_00_odBoxOk 21
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_35 :
    b6r2a_00_odBoxOk 21
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_36 :
    b6r2a_00_odBoxOk 21
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od21_37 :
    b6r2a_00_odBoxOk 21
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 21
      48 1 22 1 b6r2a_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od21_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_00_od22_0 :
    b6r2a_00_odBoxOk 22
      ⟨92, 93, 4, 25, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_1 :
    b6r2a_00_odBoxOk 22
      ⟨93, 94, 4, 25, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_2 :
    b6r2a_00_odBoxOk 22
      ⟨94, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_3 :
    b6r2a_00_odBoxOk 22
      ⟨95, 96, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_4 :
    b6r2a_00_odBoxOk 22
      ⟨96, 97, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_5 :
    b6r2a_00_odBoxOk 22
      ⟨97, 98, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_6 :
    b6r2a_00_odBoxOk 22
      ⟨98, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_7 :
    b6r2a_00_odBoxOk 22
      ⟨99, 100, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_8 :
    b6r2a_00_odBoxOk 22
      ⟨100, 101, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_9 :
    b6r2a_00_odBoxOk 22
      ⟨101, 102, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_10 :
    b6r2a_00_odBoxOk 22
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_11 :
    b6r2a_00_odBoxOk 22
      ⟨52, 53, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_12 :
    b6r2a_00_odBoxOk 22
      ⟨53, 54, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_13 :
    b6r2a_00_odBoxOk 22
      ⟨54, 55, 2, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_14 :
    b6r2a_00_odBoxOk 22
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_15 :
    b6r2a_00_odBoxOk 22
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_16 :
    b6r2a_00_odBoxOk 22
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_17 :
    b6r2a_00_odBoxOk 22
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_18 :
    b6r2a_00_odBoxOk 22
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_19 :
    b6r2a_00_odBoxOk 22
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_20 :
    b6r2a_00_odBoxOk 22
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_21 :
    b6r2a_00_odBoxOk 22
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_22 :
    b6r2a_00_odBoxOk 22
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_23 :
    b6r2a_00_odBoxOk 22
      ⟨32, 33, 1, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_24 :
    b6r2a_00_odBoxOk 22
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_25 :
    b6r2a_00_odBoxOk 22
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_26 :
    b6r2a_00_odBoxOk 22
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_27 :
    b6r2a_00_odBoxOk 22
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_28 :
    b6r2a_00_odBoxOk 22
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_29 :
    b6r2a_00_odBoxOk 22
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_30 :
    b6r2a_00_odBoxOk 22
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_31 :
    b6r2a_00_odBoxOk 22
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_32 :
    b6r2a_00_odBoxOk 22
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_33 :
    b6r2a_00_odBoxOk 22
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_34 :
    b6r2a_00_odBoxOk 22
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_35 :
    b6r2a_00_odBoxOk 22
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_36 :
    b6r2a_00_odBoxOk 22
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od22_37 :
    b6r2a_00_odBoxOk 22
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 22
      48 1 23 1 b6r2a_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od22_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
