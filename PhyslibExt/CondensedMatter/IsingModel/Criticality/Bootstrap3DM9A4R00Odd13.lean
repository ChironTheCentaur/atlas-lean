/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 13 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..22]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od17_0 :
    m9a4r_00_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_1 :
    m9a4r_00_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_2 :
    m9a4r_00_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_3 :
    m9a4r_00_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_4 :
    m9a4r_00_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_5 :
    m9a4r_00_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_6 :
    m9a4r_00_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_7 :
    m9a4r_00_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_8 :
    m9a4r_00_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_9 :
    m9a4r_00_odBoxOk 17
      ⟨41, 42, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_10 :
    m9a4r_00_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_11 :
    m9a4r_00_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_12 :
    m9a4r_00_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_13 :
    m9a4r_00_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_14 :
    m9a4r_00_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_15 :
    m9a4r_00_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_16 :
    m9a4r_00_odBoxOk 17
      ⟨24, 25, 1, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_17 :
    m9a4r_00_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_18 :
    m9a4r_00_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_19 :
    m9a4r_00_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_20 :
    m9a4r_00_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_21 :
    m9a4r_00_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_22 :
    m9a4r_00_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_23 :
    m9a4r_00_odBoxOk 17
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_24 :
    m9a4r_00_odBoxOk 17
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_25 :
    m9a4r_00_odBoxOk 17
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_26 :
    m9a4r_00_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_27 :
    m9a4r_00_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_28 :
    m9a4r_00_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_29 :
    m9a4r_00_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od17_30 :
    m9a4r_00_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 17
      48 1 18 1 m9a4r_00_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od17_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od18_0 :
    m9a4r_00_odBoxOk 18
      ⟨76, 77, 4, 29, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_1 :
    m9a4r_00_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_2 :
    m9a4r_00_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_3 :
    m9a4r_00_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_4 :
    m9a4r_00_odBoxOk 18
      ⟨81, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_5 :
    m9a4r_00_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_6 :
    m9a4r_00_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_7 :
    m9a4r_00_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_8 :
    m9a4r_00_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_9 :
    m9a4r_00_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_10 :
    m9a4r_00_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_11 :
    m9a4r_00_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_12 :
    m9a4r_00_odBoxOk 18
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_13 :
    m9a4r_00_odBoxOk 18
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_14 :
    m9a4r_00_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_15 :
    m9a4r_00_odBoxOk 18
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_16 :
    m9a4r_00_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_17 :
    m9a4r_00_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_18 :
    m9a4r_00_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_19 :
    m9a4r_00_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_20 :
    m9a4r_00_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_21 :
    m9a4r_00_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_22 :
    m9a4r_00_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_23 :
    m9a4r_00_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_24 :
    m9a4r_00_odBoxOk 18
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_25 :
    m9a4r_00_odBoxOk 18
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_26 :
    m9a4r_00_odBoxOk 18
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_27 :
    m9a4r_00_odBoxOk 18
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_28 :
    m9a4r_00_odBoxOk 18
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_29 :
    m9a4r_00_odBoxOk 18
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_30 :
    m9a4r_00_odBoxOk 18
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_31 :
    m9a4r_00_odBoxOk 18
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od18_32 :
    m9a4r_00_odBoxOk 18
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 18
      48 1 19 1 m9a4r_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od18_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od19_0 :
    m9a4r_00_odBoxOk 19
      ⟨40, 41, 2, 28, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_1 :
    m9a4r_00_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_2 :
    m9a4r_00_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_3 :
    m9a4r_00_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_4 :
    m9a4r_00_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_5 :
    m9a4r_00_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_6 :
    m9a4r_00_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_7 :
    m9a4r_00_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_8 :
    m9a4r_00_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_9 :
    m9a4r_00_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_10 :
    m9a4r_00_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_11 :
    m9a4r_00_odBoxOk 19
      ⟨101, 105, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_12 :
    m9a4r_00_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_13 :
    m9a4r_00_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_14 :
    m9a4r_00_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_15 :
    m9a4r_00_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_16 :
    m9a4r_00_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_17 :
    m9a4r_00_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_18 :
    m9a4r_00_odBoxOk 19
      ⟨129, 137, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_19 :
    m9a4r_00_odBoxOk 19
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_20 :
    m9a4r_00_odBoxOk 19
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_21 :
    m9a4r_00_odBoxOk 19
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_22 :
    m9a4r_00_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_23 :
    m9a4r_00_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_24 :
    m9a4r_00_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od19_25 :
    m9a4r_00_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 19
      48 1 20 1 m9a4r_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od19_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od20_0 :
    m9a4r_00_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_1 :
    m9a4r_00_odBoxOk 20
      ⟨85, 87, 4, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_2 :
    m9a4r_00_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_3 :
    m9a4r_00_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_4 :
    m9a4r_00_odBoxOk 20
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_5 :
    m9a4r_00_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_6 :
    m9a4r_00_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_7 :
    m9a4r_00_odBoxOk 20
      ⟨97, 101, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_8 :
    m9a4r_00_odBoxOk 20
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_9 :
    m9a4r_00_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_10 :
    m9a4r_00_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_11 :
    m9a4r_00_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_12 :
    m9a4r_00_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_13 :
    m9a4r_00_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_14 :
    m9a4r_00_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_15 :
    m9a4r_00_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_16 :
    m9a4r_00_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_17 :
    m9a4r_00_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_18 :
    m9a4r_00_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_19 :
    m9a4r_00_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_20 :
    m9a4r_00_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_21 :
    m9a4r_00_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_22 :
    m9a4r_00_odBoxOk 20
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_23 :
    m9a4r_00_odBoxOk 20
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_24 :
    m9a4r_00_odBoxOk 20
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_25 :
    m9a4r_00_odBoxOk 20
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_26 :
    m9a4r_00_odBoxOk 20
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od20_27 :
    m9a4r_00_odBoxOk 20
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 20
      48 1 21 1 m9a4r_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od20_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od21_0 :
    m9a4r_00_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_1 :
    m9a4r_00_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_2 :
    m9a4r_00_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_3 :
    m9a4r_00_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_4 :
    m9a4r_00_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_5 :
    m9a4r_00_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_6 :
    m9a4r_00_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_7 :
    m9a4r_00_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_8 :
    m9a4r_00_odBoxOk 21
      ⟨103, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_9 :
    m9a4r_00_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_10 :
    m9a4r_00_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_11 :
    m9a4r_00_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_12 :
    m9a4r_00_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_13 :
    m9a4r_00_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_14 :
    m9a4r_00_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_15 :
    m9a4r_00_odBoxOk 21
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_16 :
    m9a4r_00_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_17 :
    m9a4r_00_odBoxOk 21
      ⟨133, 141, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_18 :
    m9a4r_00_odBoxOk 21
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_19 :
    m9a4r_00_odBoxOk 21
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_20 :
    m9a4r_00_odBoxOk 21
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_21 :
    m9a4r_00_odBoxOk 21
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_22 :
    m9a4r_00_odBoxOk 21
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od21_23 :
    m9a4r_00_odBoxOk 21
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 21
      48 1 22 1 m9a4r_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od21_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od22_0 :
    m9a4r_00_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_1 :
    m9a4r_00_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_2 :
    m9a4r_00_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_3 :
    m9a4r_00_odBoxOk 22
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_4 :
    m9a4r_00_odBoxOk 22
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_5 :
    m9a4r_00_odBoxOk 22
      ⟨51, 53, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_6 :
    m9a4r_00_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_7 :
    m9a4r_00_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_8 :
    m9a4r_00_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_9 :
    m9a4r_00_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_10 :
    m9a4r_00_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_11 :
    m9a4r_00_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_12 :
    m9a4r_00_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_13 :
    m9a4r_00_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_14 :
    m9a4r_00_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_15 :
    m9a4r_00_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_16 :
    m9a4r_00_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_17 :
    m9a4r_00_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_18 :
    m9a4r_00_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_19 :
    m9a4r_00_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_20 :
    m9a4r_00_odBoxOk 22
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_21 :
    m9a4r_00_odBoxOk 22
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_22 :
    m9a4r_00_odBoxOk 22
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_23 :
    m9a4r_00_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od22_24 :
    m9a4r_00_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 22
      48 1 23 1 m9a4r_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od22_24 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
