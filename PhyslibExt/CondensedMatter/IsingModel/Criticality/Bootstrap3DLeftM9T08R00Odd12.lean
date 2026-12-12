/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T08R00Core

/-!
# Mixed Odd Chunk 12 for `[0.516875,0.516938]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..22]` for `m9t08r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08r_00_od16_0 :
    m9t08r_00_odBoxOk 16
      ⟨68, 69, 4, 43, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_1 :
    m9t08r_00_odBoxOk 16
      ⟨69, 70, 4, 43, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_2 :
    m9t08r_00_odBoxOk 16
      ⟨70, 71, 4, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_3 :
    m9t08r_00_odBoxOk 16
      ⟨71, 72, 4, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_4 :
    m9t08r_00_odBoxOk 16
      ⟨72, 73, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_5 :
    m9t08r_00_odBoxOk 16
      ⟨73, 74, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_6 :
    m9t08r_00_odBoxOk 16
      ⟨74, 75, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_7 :
    m9t08r_00_odBoxOk 16
      ⟨75, 76, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_8 :
    m9t08r_00_odBoxOk 16
      ⟨76, 77, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_9 :
    m9t08r_00_odBoxOk 16
      ⟨77, 78, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_10 :
    m9t08r_00_odBoxOk 16
      ⟨78, 79, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_11 :
    m9t08r_00_odBoxOk 16
      ⟨79, 80, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_12 :
    m9t08r_00_odBoxOk 16
      ⟨80, 81, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_13 :
    m9t08r_00_odBoxOk 16
      ⟨81, 82, 4, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_14 :
    m9t08r_00_odBoxOk 16
      ⟨82, 83, 4, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_15 :
    m9t08r_00_odBoxOk 16
      ⟨83, 85, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_16 :
    m9t08r_00_odBoxOk 16
      ⟨85, 87, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_17 :
    m9t08r_00_odBoxOk 16
      ⟨87, 89, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_18 :
    m9t08r_00_odBoxOk 16
      ⟨89, 91, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_19 :
    m9t08r_00_odBoxOk 16
      ⟨91, 93, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_20 :
    m9t08r_00_odBoxOk 16
      ⟨93, 95, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_21 :
    m9t08r_00_odBoxOk 16
      ⟨95, 97, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_22 :
    m9t08r_00_odBoxOk 16
      ⟨97, 99, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_23 :
    m9t08r_00_odBoxOk 16
      ⟨99, 101, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_24 :
    m9t08r_00_odBoxOk 16
      ⟨101, 103, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_25 :
    m9t08r_00_odBoxOk 16
      ⟨103, 105, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_26 :
    m9t08r_00_odBoxOk 16
      ⟨105, 107, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_27 :
    m9t08r_00_odBoxOk 16
      ⟨107, 109, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_28 :
    m9t08r_00_odBoxOk 16
      ⟨109, 113, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_29 :
    m9t08r_00_odBoxOk 16
      ⟨113, 117, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_30 :
    m9t08r_00_odBoxOk 16
      ⟨117, 121, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_31 :
    m9t08r_00_odBoxOk 16
      ⟨121, 125, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_32 :
    m9t08r_00_odBoxOk 16
      ⟨125, 129, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_33 :
    m9t08r_00_odBoxOk 16
      ⟨129, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_34 :
    m9t08r_00_odBoxOk 16
      ⟨133, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_35 :
    m9t08r_00_odBoxOk 16
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_36 :
    m9t08r_00_odBoxOk 16
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_37 :
    m9t08r_00_odBoxOk 16
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_38 :
    m9t08r_00_odBoxOk 16
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_39 :
    m9t08r_00_odBoxOk 16
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_40 :
    m9t08r_00_odBoxOk 16
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_41 :
    m9t08r_00_odBoxOk 16
      ⟨161, 165, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_42 :
    m9t08r_00_odBoxOk 16
      ⟨165, 169, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_43 :
    m9t08r_00_odBoxOk 16
      ⟨169, 177, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_44 :
    m9t08r_00_odBoxOk 16
      ⟨177, 185, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_45 :
    m9t08r_00_odBoxOk 16
      ⟨185, 193, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_46 :
    m9t08r_00_odBoxOk 16
      ⟨193, 201, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_47 :
    m9t08r_00_odBoxOk 16
      ⟨201, 209, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_48 :
    m9t08r_00_odBoxOk 16
      ⟨209, 217, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_49 :
    m9t08r_00_odBoxOk 16
      ⟨217, 225, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_50 :
    m9t08r_00_odBoxOk 16
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od16_51 :
    m9t08r_00_odBoxOk 16
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 16
      60 1 17 1 m9t08r_00_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od16_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od17_0 :
    m9t08r_00_odBoxOk 17
      ⟨72, 73, 4, 42, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_1 :
    m9t08r_00_odBoxOk 17
      ⟨73, 74, 4, 42, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_2 :
    m9t08r_00_odBoxOk 17
      ⟨74, 75, 4, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_3 :
    m9t08r_00_odBoxOk 17
      ⟨75, 76, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_4 :
    m9t08r_00_odBoxOk 17
      ⟨76, 77, 4, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_5 :
    m9t08r_00_odBoxOk 17
      ⟨77, 78, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_6 :
    m9t08r_00_odBoxOk 17
      ⟨78, 79, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_7 :
    m9t08r_00_odBoxOk 17
      ⟨79, 80, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_8 :
    m9t08r_00_odBoxOk 17
      ⟨40, 41, 2, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_9 :
    m9t08r_00_odBoxOk 17
      ⟨41, 42, 2, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_10 :
    m9t08r_00_odBoxOk 17
      ⟨42, 43, 2, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_11 :
    m9t08r_00_odBoxOk 17
      ⟨43, 44, 2, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_12 :
    m9t08r_00_odBoxOk 17
      ⟨44, 45, 2, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_13 :
    m9t08r_00_odBoxOk 17
      ⟨45, 46, 2, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_14 :
    m9t08r_00_odBoxOk 17
      ⟨46, 47, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_15 :
    m9t08r_00_odBoxOk 17
      ⟨47, 48, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_16 :
    m9t08r_00_odBoxOk 17
      ⟨24, 25, 1, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_17 :
    m9t08r_00_odBoxOk 17
      ⟨25, 26, 1, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_18 :
    m9t08r_00_odBoxOk 17
      ⟨26, 27, 1, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_19 :
    m9t08r_00_odBoxOk 17
      ⟨27, 28, 1, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_20 :
    m9t08r_00_odBoxOk 17
      ⟨28, 29, 1, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_21 :
    m9t08r_00_odBoxOk 17
      ⟨29, 30, 1, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_22 :
    m9t08r_00_odBoxOk 17
      ⟨30, 31, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_23 :
    m9t08r_00_odBoxOk 17
      ⟨31, 32, 1, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_24 :
    m9t08r_00_odBoxOk 17
      ⟨32, 33, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_25 :
    m9t08r_00_odBoxOk 17
      ⟨33, 34, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_26 :
    m9t08r_00_odBoxOk 17
      ⟨34, 35, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_27 :
    m9t08r_00_odBoxOk 17
      ⟨35, 36, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_28 :
    m9t08r_00_odBoxOk 17
      ⟨36, 37, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_29 :
    m9t08r_00_odBoxOk 17
      ⟨37, 38, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_30 :
    m9t08r_00_odBoxOk 17
      ⟨38, 39, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_31 :
    m9t08r_00_odBoxOk 17
      ⟨39, 40, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_32 :
    m9t08r_00_odBoxOk 17
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_33 :
    m9t08r_00_odBoxOk 17
      ⟨41, 43, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_34 :
    m9t08r_00_odBoxOk 17
      ⟨43, 45, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_35 :
    m9t08r_00_odBoxOk 17
      ⟨45, 47, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_36 :
    m9t08r_00_odBoxOk 17
      ⟨47, 49, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_37 :
    m9t08r_00_odBoxOk 17
      ⟨49, 51, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_38 :
    m9t08r_00_odBoxOk 17
      ⟨51, 53, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_39 :
    m9t08r_00_odBoxOk 17
      ⟨53, 55, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_40 :
    m9t08r_00_odBoxOk 17
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od17_41 :
    m9t08r_00_odBoxOk 17
      ⟨57, 60, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 17
      60 1 18 1 m9t08r_00_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od17_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od18_0 :
    m9t08r_00_odBoxOk 18
      ⟨76, 77, 4, 41, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_1 :
    m9t08r_00_odBoxOk 18
      ⟨77, 78, 4, 41, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_2 :
    m9t08r_00_odBoxOk 18
      ⟨78, 79, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_3 :
    m9t08r_00_odBoxOk 18
      ⟨79, 80, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_4 :
    m9t08r_00_odBoxOk 18
      ⟨80, 81, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_5 :
    m9t08r_00_odBoxOk 18
      ⟨81, 82, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_6 :
    m9t08r_00_odBoxOk 18
      ⟨82, 83, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_7 :
    m9t08r_00_odBoxOk 18
      ⟨83, 84, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_8 :
    m9t08r_00_odBoxOk 18
      ⟨84, 85, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_9 :
    m9t08r_00_odBoxOk 18
      ⟨85, 86, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_10 :
    m9t08r_00_odBoxOk 18
      ⟨86, 87, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_11 :
    m9t08r_00_odBoxOk 18
      ⟨87, 88, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_12 :
    m9t08r_00_odBoxOk 18
      ⟨44, 45, 2, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_13 :
    m9t08r_00_odBoxOk 18
      ⟨45, 46, 2, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_14 :
    m9t08r_00_odBoxOk 18
      ⟨46, 47, 2, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_15 :
    m9t08r_00_odBoxOk 18
      ⟨47, 48, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_16 :
    m9t08r_00_odBoxOk 18
      ⟨48, 49, 2, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_17 :
    m9t08r_00_odBoxOk 18
      ⟨49, 50, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_18 :
    m9t08r_00_odBoxOk 18
      ⟨50, 51, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_19 :
    m9t08r_00_odBoxOk 18
      ⟨51, 52, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_20 :
    m9t08r_00_odBoxOk 18
      ⟨52, 53, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_21 :
    m9t08r_00_odBoxOk 18
      ⟨53, 54, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_22 :
    m9t08r_00_odBoxOk 18
      ⟨54, 55, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_23 :
    m9t08r_00_odBoxOk 18
      ⟨55, 56, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_24 :
    m9t08r_00_odBoxOk 18
      ⟨28, 29, 1, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_25 :
    m9t08r_00_odBoxOk 18
      ⟨29, 30, 1, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_26 :
    m9t08r_00_odBoxOk 18
      ⟨30, 31, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_27 :
    m9t08r_00_odBoxOk 18
      ⟨31, 32, 1, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_28 :
    m9t08r_00_odBoxOk 18
      ⟨32, 33, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_29 :
    m9t08r_00_odBoxOk 18
      ⟨33, 34, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_30 :
    m9t08r_00_odBoxOk 18
      ⟨34, 35, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_31 :
    m9t08r_00_odBoxOk 18
      ⟨35, 36, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_32 :
    m9t08r_00_odBoxOk 18
      ⟨36, 37, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_33 :
    m9t08r_00_odBoxOk 18
      ⟨37, 38, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_34 :
    m9t08r_00_odBoxOk 18
      ⟨38, 39, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_35 :
    m9t08r_00_odBoxOk 18
      ⟨39, 40, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_36 :
    m9t08r_00_odBoxOk 18
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_37 :
    m9t08r_00_odBoxOk 18
      ⟨41, 42, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_38 :
    m9t08r_00_odBoxOk 18
      ⟨42, 43, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_39 :
    m9t08r_00_odBoxOk 18
      ⟨43, 45, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_40 :
    m9t08r_00_odBoxOk 18
      ⟨45, 47, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_41 :
    m9t08r_00_odBoxOk 18
      ⟨47, 49, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_42 :
    m9t08r_00_odBoxOk 18
      ⟨49, 51, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_43 :
    m9t08r_00_odBoxOk 18
      ⟨51, 53, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_44 :
    m9t08r_00_odBoxOk 18
      ⟨53, 55, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_45 :
    m9t08r_00_odBoxOk 18
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_46 :
    m9t08r_00_odBoxOk 18
      ⟨114, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od18_47 :
    m9t08r_00_odBoxOk 18
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 18
      60 1 19 1 m9t08r_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od18_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od19_0 :
    m9t08r_00_odBoxOk 19
      ⟨80, 81, 4, 40, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_1 :
    m9t08r_00_odBoxOk 19
      ⟨81, 82, 4, 40, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_2 :
    m9t08r_00_odBoxOk 19
      ⟨82, 83, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_3 :
    m9t08r_00_odBoxOk 19
      ⟨83, 84, 4, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_4 :
    m9t08r_00_odBoxOk 19
      ⟨84, 85, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_5 :
    m9t08r_00_odBoxOk 19
      ⟨85, 86, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_6 :
    m9t08r_00_odBoxOk 19
      ⟨86, 87, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_7 :
    m9t08r_00_odBoxOk 19
      ⟨87, 89, 4, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_8 :
    m9t08r_00_odBoxOk 19
      ⟨89, 91, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_9 :
    m9t08r_00_odBoxOk 19
      ⟨91, 93, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_10 :
    m9t08r_00_odBoxOk 19
      ⟨93, 95, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_11 :
    m9t08r_00_odBoxOk 19
      ⟨95, 97, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_12 :
    m9t08r_00_odBoxOk 19
      ⟨97, 99, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_13 :
    m9t08r_00_odBoxOk 19
      ⟨99, 101, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_14 :
    m9t08r_00_odBoxOk 19
      ⟨101, 105, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_15 :
    m9t08r_00_odBoxOk 19
      ⟨105, 109, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_16 :
    m9t08r_00_odBoxOk 19
      ⟨109, 113, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_17 :
    m9t08r_00_odBoxOk 19
      ⟨113, 117, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_18 :
    m9t08r_00_odBoxOk 19
      ⟨117, 121, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_19 :
    m9t08r_00_odBoxOk 19
      ⟨121, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_20 :
    m9t08r_00_odBoxOk 19
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_21 :
    m9t08r_00_odBoxOk 19
      ⟨129, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_22 :
    m9t08r_00_odBoxOk 19
      ⟨133, 137, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_23 :
    m9t08r_00_odBoxOk 19
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_24 :
    m9t08r_00_odBoxOk 19
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_25 :
    m9t08r_00_odBoxOk 19
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_26 :
    m9t08r_00_odBoxOk 19
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_27 :
    m9t08r_00_odBoxOk 19
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_28 :
    m9t08r_00_odBoxOk 19
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_29 :
    m9t08r_00_odBoxOk 19
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_30 :
    m9t08r_00_odBoxOk 19
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_31 :
    m9t08r_00_odBoxOk 19
      ⟨169, 177, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_32 :
    m9t08r_00_odBoxOk 19
      ⟨177, 185, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_33 :
    m9t08r_00_odBoxOk 19
      ⟨185, 193, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_34 :
    m9t08r_00_odBoxOk 19
      ⟨193, 201, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_35 :
    m9t08r_00_odBoxOk 19
      ⟨201, 209, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_36 :
    m9t08r_00_odBoxOk 19
      ⟨209, 217, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_37 :
    m9t08r_00_odBoxOk 19
      ⟨217, 225, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_38 :
    m9t08r_00_odBoxOk 19
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od19_39 :
    m9t08r_00_odBoxOk 19
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 19
      60 1 20 1 m9t08r_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od19_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od20_0 :
    m9t08r_00_odBoxOk 20
      ⟨84, 85, 4, 39, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_1 :
    m9t08r_00_odBoxOk 20
      ⟨85, 86, 4, 39, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_2 :
    m9t08r_00_odBoxOk 20
      ⟨86, 87, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_3 :
    m9t08r_00_odBoxOk 20
      ⟨87, 88, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_4 :
    m9t08r_00_odBoxOk 20
      ⟨88, 89, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_5 :
    m9t08r_00_odBoxOk 20
      ⟨89, 90, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_6 :
    m9t08r_00_odBoxOk 20
      ⟨90, 91, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_7 :
    m9t08r_00_odBoxOk 20
      ⟨91, 92, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_8 :
    m9t08r_00_odBoxOk 20
      ⟨92, 93, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_9 :
    m9t08r_00_odBoxOk 20
      ⟨93, 95, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_10 :
    m9t08r_00_odBoxOk 20
      ⟨95, 97, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_11 :
    m9t08r_00_odBoxOk 20
      ⟨97, 99, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_12 :
    m9t08r_00_odBoxOk 20
      ⟨99, 101, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_13 :
    m9t08r_00_odBoxOk 20
      ⟨101, 103, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_14 :
    m9t08r_00_odBoxOk 20
      ⟨103, 105, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_15 :
    m9t08r_00_odBoxOk 20
      ⟨105, 107, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_16 :
    m9t08r_00_odBoxOk 20
      ⟨107, 109, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_17 :
    m9t08r_00_odBoxOk 20
      ⟨109, 111, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_18 :
    m9t08r_00_odBoxOk 20
      ⟨111, 113, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_19 :
    m9t08r_00_odBoxOk 20
      ⟨113, 115, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_20 :
    m9t08r_00_odBoxOk 20
      ⟨115, 117, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_21 :
    m9t08r_00_odBoxOk 20
      ⟨117, 121, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_22 :
    m9t08r_00_odBoxOk 20
      ⟨121, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_23 :
    m9t08r_00_odBoxOk 20
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_24 :
    m9t08r_00_odBoxOk 20
      ⟨129, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_25 :
    m9t08r_00_odBoxOk 20
      ⟨133, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_26 :
    m9t08r_00_odBoxOk 20
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_27 :
    m9t08r_00_odBoxOk 20
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_28 :
    m9t08r_00_odBoxOk 20
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_29 :
    m9t08r_00_odBoxOk 20
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_30 :
    m9t08r_00_odBoxOk 20
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_31 :
    m9t08r_00_odBoxOk 20
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_32 :
    m9t08r_00_odBoxOk 20
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_33 :
    m9t08r_00_odBoxOk 20
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_34 :
    m9t08r_00_odBoxOk 20
      ⟨169, 173, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_35 :
    m9t08r_00_odBoxOk 20
      ⟨173, 181, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_36 :
    m9t08r_00_odBoxOk 20
      ⟨181, 189, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_37 :
    m9t08r_00_odBoxOk 20
      ⟨189, 197, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_38 :
    m9t08r_00_odBoxOk 20
      ⟨197, 205, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_39 :
    m9t08r_00_odBoxOk 20
      ⟨205, 213, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_40 :
    m9t08r_00_odBoxOk 20
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_41 :
    m9t08r_00_odBoxOk 20
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od20_42 :
    m9t08r_00_odBoxOk 20
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 20
      60 1 21 1 m9t08r_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od20_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od21_0 :
    m9t08r_00_odBoxOk 21
      ⟨88, 89, 4, 38, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_1 :
    m9t08r_00_odBoxOk 21
      ⟨89, 90, 4, 38, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_2 :
    m9t08r_00_odBoxOk 21
      ⟨90, 91, 4, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_3 :
    m9t08r_00_odBoxOk 21
      ⟨91, 92, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_4 :
    m9t08r_00_odBoxOk 21
      ⟨92, 93, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_5 :
    m9t08r_00_odBoxOk 21
      ⟨93, 95, 4, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_6 :
    m9t08r_00_odBoxOk 21
      ⟨95, 97, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_7 :
    m9t08r_00_odBoxOk 21
      ⟨97, 99, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_8 :
    m9t08r_00_odBoxOk 21
      ⟨99, 101, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_9 :
    m9t08r_00_odBoxOk 21
      ⟨101, 103, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_10 :
    m9t08r_00_odBoxOk 21
      ⟨103, 105, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_11 :
    m9t08r_00_odBoxOk 21
      ⟨105, 107, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_12 :
    m9t08r_00_odBoxOk 21
      ⟨107, 111, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_13 :
    m9t08r_00_odBoxOk 21
      ⟨111, 115, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_14 :
    m9t08r_00_odBoxOk 21
      ⟨115, 119, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_15 :
    m9t08r_00_odBoxOk 21
      ⟨119, 123, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_16 :
    m9t08r_00_odBoxOk 21
      ⟨123, 127, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_17 :
    m9t08r_00_odBoxOk 21
      ⟨127, 131, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_18 :
    m9t08r_00_odBoxOk 21
      ⟨131, 135, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_19 :
    m9t08r_00_odBoxOk 21
      ⟨135, 139, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_20 :
    m9t08r_00_odBoxOk 21
      ⟨139, 143, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_21 :
    m9t08r_00_odBoxOk 21
      ⟨143, 147, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_22 :
    m9t08r_00_odBoxOk 21
      ⟨147, 151, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_23 :
    m9t08r_00_odBoxOk 21
      ⟨151, 155, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_24 :
    m9t08r_00_odBoxOk 21
      ⟨155, 159, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_25 :
    m9t08r_00_odBoxOk 21
      ⟨159, 163, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_26 :
    m9t08r_00_odBoxOk 21
      ⟨163, 167, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_27 :
    m9t08r_00_odBoxOk 21
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_28 :
    m9t08r_00_odBoxOk 21
      ⟨171, 179, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_29 :
    m9t08r_00_odBoxOk 21
      ⟨179, 187, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_30 :
    m9t08r_00_odBoxOk 21
      ⟨187, 195, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_31 :
    m9t08r_00_odBoxOk 21
      ⟨195, 203, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_32 :
    m9t08r_00_odBoxOk 21
      ⟨203, 211, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_33 :
    m9t08r_00_odBoxOk 21
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_34 :
    m9t08r_00_odBoxOk 21
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_35 :
    m9t08r_00_odBoxOk 21
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od21_36 :
    m9t08r_00_odBoxOk 21
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 21
      60 1 22 1 m9t08r_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od21_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od22_0 :
    m9t08r_00_odBoxOk 22
      ⟨92, 93, 4, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_1 :
    m9t08r_00_odBoxOk 22
      ⟨93, 94, 4, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_2 :
    m9t08r_00_odBoxOk 22
      ⟨94, 95, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_3 :
    m9t08r_00_odBoxOk 22
      ⟨95, 96, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_4 :
    m9t08r_00_odBoxOk 22
      ⟨96, 97, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_5 :
    m9t08r_00_odBoxOk 22
      ⟨97, 98, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_6 :
    m9t08r_00_odBoxOk 22
      ⟨49, 50, 2, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_7 :
    m9t08r_00_odBoxOk 22
      ⟨50, 51, 2, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_8 :
    m9t08r_00_odBoxOk 22
      ⟨51, 52, 2, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_9 :
    m9t08r_00_odBoxOk 22
      ⟨52, 53, 2, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_10 :
    m9t08r_00_odBoxOk 22
      ⟨53, 54, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_11 :
    m9t08r_00_odBoxOk 22
      ⟨54, 55, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_12 :
    m9t08r_00_odBoxOk 22
      ⟨55, 56, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_13 :
    m9t08r_00_odBoxOk 22
      ⟨56, 57, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_14 :
    m9t08r_00_odBoxOk 22
      ⟨57, 58, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_15 :
    m9t08r_00_odBoxOk 22
      ⟨58, 59, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_16 :
    m9t08r_00_odBoxOk 22
      ⟨59, 60, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_17 :
    m9t08r_00_odBoxOk 22
      ⟨60, 61, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_18 :
    m9t08r_00_odBoxOk 22
      ⟨61, 63, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_19 :
    m9t08r_00_odBoxOk 22
      ⟨63, 65, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_20 :
    m9t08r_00_odBoxOk 22
      ⟨65, 67, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_21 :
    m9t08r_00_odBoxOk 22
      ⟨67, 69, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_22 :
    m9t08r_00_odBoxOk 22
      ⟨69, 71, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_23 :
    m9t08r_00_odBoxOk 22
      ⟨71, 73, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_24 :
    m9t08r_00_odBoxOk 22
      ⟨73, 75, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_25 :
    m9t08r_00_odBoxOk 22
      ⟨75, 77, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_26 :
    m9t08r_00_odBoxOk 22
      ⟨77, 79, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_27 :
    m9t08r_00_odBoxOk 22
      ⟨79, 81, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_28 :
    m9t08r_00_odBoxOk 22
      ⟨81, 83, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_29 :
    m9t08r_00_odBoxOk 22
      ⟨83, 85, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_30 :
    m9t08r_00_odBoxOk 22
      ⟨85, 87, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_31 :
    m9t08r_00_odBoxOk 22
      ⟨87, 91, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_32 :
    m9t08r_00_odBoxOk 22
      ⟨91, 95, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_33 :
    m9t08r_00_odBoxOk 22
      ⟨95, 99, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_34 :
    m9t08r_00_odBoxOk 22
      ⟨99, 103, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_35 :
    m9t08r_00_odBoxOk 22
      ⟨103, 107, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_36 :
    m9t08r_00_odBoxOk 22
      ⟨107, 111, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_37 :
    m9t08r_00_odBoxOk 22
      ⟨111, 115, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od22_38 :
    m9t08r_00_odBoxOk 22
      ⟨115, 120, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 22
      60 1 23 1 m9t08r_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od22_38 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
