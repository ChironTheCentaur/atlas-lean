/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 13 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..20]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od16_0 :
    b4_10bbbbb_odBoxOk 16
      ⟨136, 137, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_1 :
    b4_10bbbbb_odBoxOk 16
      ⟨137, 139, 8, 31, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_2 :
    b4_10bbbbb_odBoxOk 16
      ⟨139, 141, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_3 :
    b4_10bbbbb_odBoxOk 16
      ⟨141, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_4 :
    b4_10bbbbb_odBoxOk 16
      ⟨143, 145, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_5 :
    b4_10bbbbb_odBoxOk 16
      ⟨145, 147, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_6 :
    b4_10bbbbb_odBoxOk 16
      ⟨147, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_7 :
    b4_10bbbbb_odBoxOk 16
      ⟨149, 153, 8, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_8 :
    b4_10bbbbb_odBoxOk 16
      ⟨153, 157, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_9 :
    b4_10bbbbb_odBoxOk 16
      ⟨157, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_10 :
    b4_10bbbbb_odBoxOk 16
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_11 :
    b4_10bbbbb_odBoxOk 16
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_12 :
    b4_10bbbbb_odBoxOk 16
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_13 :
    b4_10bbbbb_odBoxOk 16
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_14 :
    b4_10bbbbb_odBoxOk 16
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_15 :
    b4_10bbbbb_odBoxOk 16
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_16 :
    b4_10bbbbb_odBoxOk 16
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_17 :
    b4_10bbbbb_odBoxOk 16
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_18 :
    b4_10bbbbb_odBoxOk 16
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_19 :
    b4_10bbbbb_odBoxOk 16
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_20 :
    b4_10bbbbb_odBoxOk 16
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_21 :
    b4_10bbbbb_odBoxOk 16
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_22 :
    b4_10bbbbb_odBoxOk 16
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_23 :
    b4_10bbbbb_odBoxOk 16
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_24 :
    b4_10bbbbb_odBoxOk 16
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_25 :
    b4_10bbbbb_odBoxOk 16
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_26 :
    b4_10bbbbb_odBoxOk 16
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_27 :
    b4_10bbbbb_odBoxOk 16
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_28 :
    b4_10bbbbb_odBoxOk 16
      ⟨233, 237, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_29 :
    b4_10bbbbb_odBoxOk 16
      ⟨237, 245, 8, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_30 :
    b4_10bbbbb_odBoxOk 16
      ⟨245, 253, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_31 :
    b4_10bbbbb_odBoxOk 16
      ⟨253, 261, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_32 :
    b4_10bbbbb_odBoxOk 16
      ⟨261, 269, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_33 :
    b4_10bbbbb_odBoxOk 16
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_34 :
    b4_10bbbbb_odBoxOk 16
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_35 :
    b4_10bbbbb_odBoxOk 16
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_36 :
    b4_10bbbbb_odBoxOk 16
      ⟨293, 301, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_37 :
    b4_10bbbbb_odBoxOk 16
      ⟨301, 309, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_38 :
    b4_10bbbbb_odBoxOk 16
      ⟨309, 317, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_39 :
    b4_10bbbbb_odBoxOk 16
      ⟨317, 325, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_40 :
    b4_10bbbbb_odBoxOk 16
      ⟨325, 333, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_41 :
    b4_10bbbbb_odBoxOk 16
      ⟨333, 341, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_42 :
    b4_10bbbbb_odBoxOk 16
      ⟨341, 349, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_43 :
    b4_10bbbbb_odBoxOk 16
      ⟨349, 357, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_44 :
    b4_10bbbbb_odBoxOk 16
      ⟨357, 365, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_45 :
    b4_10bbbbb_odBoxOk 16
      ⟨365, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od16_46 :
    b4_10bbbbb_odBoxOk 16
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 16
      48 1 17 1 b4_10bbbbb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od16_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od17_0 :
    b4_10bbbbb_odBoxOk 17
      ⟨36, 37, 2, 30, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_1 :
    b4_10bbbbb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_2 :
    b4_10bbbbb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_3 :
    b4_10bbbbb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_4 :
    b4_10bbbbb_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_5 :
    b4_10bbbbb_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_6 :
    b4_10bbbbb_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_7 :
    b4_10bbbbb_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_8 :
    b4_10bbbbb_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_9 :
    b4_10bbbbb_odBoxOk 17
      ⟨41, 42, 2, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_10 :
    b4_10bbbbb_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_11 :
    b4_10bbbbb_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_12 :
    b4_10bbbbb_odBoxOk 17
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_13 :
    b4_10bbbbb_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_14 :
    b4_10bbbbb_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_15 :
    b4_10bbbbb_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_16 :
    b4_10bbbbb_odBoxOk 17
      ⟨24, 25, 1, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_17 :
    b4_10bbbbb_odBoxOk 17
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_18 :
    b4_10bbbbb_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_19 :
    b4_10bbbbb_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_20 :
    b4_10bbbbb_odBoxOk 17
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_21 :
    b4_10bbbbb_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_22 :
    b4_10bbbbb_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_23 :
    b4_10bbbbb_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_24 :
    b4_10bbbbb_odBoxOk 17
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_25 :
    b4_10bbbbb_odBoxOk 17
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_26 :
    b4_10bbbbb_odBoxOk 17
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_27 :
    b4_10bbbbb_odBoxOk 17
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_28 :
    b4_10bbbbb_odBoxOk 17
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_29 :
    b4_10bbbbb_odBoxOk 17
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_30 :
    b4_10bbbbb_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od17_31 :
    b4_10bbbbb_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 17
      48 1 18 1 b4_10bbbbb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od17_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od18_0 :
    b4_10bbbbb_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_1 :
    b4_10bbbbb_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_2 :
    b4_10bbbbb_odBoxOk 18
      ⟨78, 79, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_3 :
    b4_10bbbbb_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_4 :
    b4_10bbbbb_odBoxOk 18
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_5 :
    b4_10bbbbb_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_6 :
    b4_10bbbbb_odBoxOk 18
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_7 :
    b4_10bbbbb_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_8 :
    b4_10bbbbb_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_9 :
    b4_10bbbbb_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_10 :
    b4_10bbbbb_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_11 :
    b4_10bbbbb_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_12 :
    b4_10bbbbb_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_13 :
    b4_10bbbbb_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_14 :
    b4_10bbbbb_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_15 :
    b4_10bbbbb_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_16 :
    b4_10bbbbb_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_17 :
    b4_10bbbbb_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_18 :
    b4_10bbbbb_odBoxOk 18
      ⟨27, 28, 1, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_19 :
    b4_10bbbbb_odBoxOk 18
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_20 :
    b4_10bbbbb_odBoxOk 18
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_21 :
    b4_10bbbbb_odBoxOk 18
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_22 :
    b4_10bbbbb_odBoxOk 18
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_23 :
    b4_10bbbbb_odBoxOk 18
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_24 :
    b4_10bbbbb_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_25 :
    b4_10bbbbb_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_26 :
    b4_10bbbbb_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_27 :
    b4_10bbbbb_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_28 :
    b4_10bbbbb_odBoxOk 18
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_29 :
    b4_10bbbbb_odBoxOk 18
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_30 :
    b4_10bbbbb_odBoxOk 18
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_31 :
    b4_10bbbbb_odBoxOk 18
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_32 :
    b4_10bbbbb_odBoxOk 18
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_33 :
    b4_10bbbbb_odBoxOk 18
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_34 :
    b4_10bbbbb_odBoxOk 18
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_35 :
    b4_10bbbbb_odBoxOk 18
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_36 :
    b4_10bbbbb_odBoxOk 18
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_37 :
    b4_10bbbbb_odBoxOk 18
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od18_38 :
    b4_10bbbbb_odBoxOk 18
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 18
      48 1 19 1 b4_10bbbbb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od18_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od19_0 :
    b4_10bbbbb_odBoxOk 19
      ⟨40, 41, 2, 28, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_1 :
    b4_10bbbbb_odBoxOk 19
      ⟨82, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_2 :
    b4_10bbbbb_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_3 :
    b4_10bbbbb_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_4 :
    b4_10bbbbb_odBoxOk 19
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_5 :
    b4_10bbbbb_odBoxOk 19
      ⟨44, 45, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_6 :
    b4_10bbbbb_odBoxOk 19
      ⟨45, 46, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_7 :
    b4_10bbbbb_odBoxOk 19
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_8 :
    b4_10bbbbb_odBoxOk 19
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_9 :
    b4_10bbbbb_odBoxOk 19
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_10 :
    b4_10bbbbb_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_11 :
    b4_10bbbbb_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_12 :
    b4_10bbbbb_odBoxOk 19
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_13 :
    b4_10bbbbb_odBoxOk 19
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_14 :
    b4_10bbbbb_odBoxOk 19
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_15 :
    b4_10bbbbb_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_16 :
    b4_10bbbbb_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_17 :
    b4_10bbbbb_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_18 :
    b4_10bbbbb_odBoxOk 19
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_19 :
    b4_10bbbbb_odBoxOk 19
      ⟨65, 69, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_20 :
    b4_10bbbbb_odBoxOk 19
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_21 :
    b4_10bbbbb_odBoxOk 19
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_22 :
    b4_10bbbbb_odBoxOk 19
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_23 :
    b4_10bbbbb_odBoxOk 19
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_24 :
    b4_10bbbbb_odBoxOk 19
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_25 :
    b4_10bbbbb_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od19_26 :
    b4_10bbbbb_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 19
      48 1 20 1 b4_10bbbbb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od19_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od20_0 :
    b4_10bbbbb_odBoxOk 20
      ⟨84, 85, 4, 27, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_1 :
    b4_10bbbbb_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_2 :
    b4_10bbbbb_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_3 :
    b4_10bbbbb_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_4 :
    b4_10bbbbb_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_5 :
    b4_10bbbbb_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_6 :
    b4_10bbbbb_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_7 :
    b4_10bbbbb_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_8 :
    b4_10bbbbb_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_9 :
    b4_10bbbbb_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_10 :
    b4_10bbbbb_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_11 :
    b4_10bbbbb_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_12 :
    b4_10bbbbb_odBoxOk 20
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_13 :
    b4_10bbbbb_odBoxOk 20
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_14 :
    b4_10bbbbb_odBoxOk 20
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_15 :
    b4_10bbbbb_odBoxOk 20
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_16 :
    b4_10bbbbb_odBoxOk 20
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_17 :
    b4_10bbbbb_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_18 :
    b4_10bbbbb_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_19 :
    b4_10bbbbb_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_20 :
    b4_10bbbbb_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_21 :
    b4_10bbbbb_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_22 :
    b4_10bbbbb_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_23 :
    b4_10bbbbb_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_24 :
    b4_10bbbbb_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_25 :
    b4_10bbbbb_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_26 :
    b4_10bbbbb_odBoxOk 20
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_27 :
    b4_10bbbbb_odBoxOk 20
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_28 :
    b4_10bbbbb_odBoxOk 20
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_29 :
    b4_10bbbbb_odBoxOk 20
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_30 :
    b4_10bbbbb_odBoxOk 20
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_31 :
    b4_10bbbbb_odBoxOk 20
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od20_32 :
    b4_10bbbbb_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 20
      48 1 21 1 b4_10bbbbb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od20_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
