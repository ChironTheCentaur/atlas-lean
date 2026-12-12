/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304baCore

/-!
# Mixed Odd Chunk 12 for `[0.5165,0.51675]x[1.388,1.3885]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..27]` for `m9t03_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04ba_od17_0 :
    m9t03_04ba_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_1 :
    m9t03_04ba_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_2 :
    m9t03_04ba_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_3 :
    m9t03_04ba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_4 :
    m9t03_04ba_odBoxOk 17
      ⟨38, 39, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_5 :
    m9t03_04ba_odBoxOk 17
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_6 :
    m9t03_04ba_odBoxOk 17
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_7 :
    m9t03_04ba_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_8 :
    m9t03_04ba_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_9 :
    m9t03_04ba_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_10 :
    m9t03_04ba_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_11 :
    m9t03_04ba_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_12 :
    m9t03_04ba_odBoxOk 17
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_13 :
    m9t03_04ba_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_14 :
    m9t03_04ba_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_15 :
    m9t03_04ba_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_16 :
    m9t03_04ba_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_17 :
    m9t03_04ba_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_18 :
    m9t03_04ba_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_19 :
    m9t03_04ba_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_20 :
    m9t03_04ba_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_21 :
    m9t03_04ba_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_22 :
    m9t03_04ba_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_23 :
    m9t03_04ba_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_24 :
    m9t03_04ba_odBoxOk 17
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_25 :
    m9t03_04ba_odBoxOk 17
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_26 :
    m9t03_04ba_odBoxOk 17
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_27 :
    m9t03_04ba_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_28 :
    m9t03_04ba_odBoxOk 17
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_29 :
    m9t03_04ba_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od17_30 :
    m9t03_04ba_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 17
      48 1 18 1 m9t03_04ba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od17_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od18_0 :
    m9t03_04ba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_1 :
    m9t03_04ba_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_2 :
    m9t03_04ba_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_3 :
    m9t03_04ba_odBoxOk 18
      ⟨79, 81, 4, 29, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_4 :
    m9t03_04ba_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_5 :
    m9t03_04ba_odBoxOk 18
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_6 :
    m9t03_04ba_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_7 :
    m9t03_04ba_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_8 :
    m9t03_04ba_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_9 :
    m9t03_04ba_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_10 :
    m9t03_04ba_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_11 :
    m9t03_04ba_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_12 :
    m9t03_04ba_odBoxOk 18
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_13 :
    m9t03_04ba_odBoxOk 18
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_14 :
    m9t03_04ba_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_15 :
    m9t03_04ba_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_16 :
    m9t03_04ba_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_17 :
    m9t03_04ba_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_18 :
    m9t03_04ba_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_19 :
    m9t03_04ba_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_20 :
    m9t03_04ba_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_21 :
    m9t03_04ba_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_22 :
    m9t03_04ba_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_23 :
    m9t03_04ba_odBoxOk 18
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_24 :
    m9t03_04ba_odBoxOk 18
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_25 :
    m9t03_04ba_odBoxOk 18
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_26 :
    m9t03_04ba_odBoxOk 18
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_27 :
    m9t03_04ba_odBoxOk 18
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_28 :
    m9t03_04ba_odBoxOk 18
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_29 :
    m9t03_04ba_odBoxOk 18
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od18_30 :
    m9t03_04ba_odBoxOk 18
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 18
      48 1 19 1 m9t03_04ba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od18_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od19_0 :
    m9t03_04ba_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_1 :
    m9t03_04ba_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_2 :
    m9t03_04ba_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_3 :
    m9t03_04ba_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_4 :
    m9t03_04ba_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_5 :
    m9t03_04ba_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_6 :
    m9t03_04ba_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_7 :
    m9t03_04ba_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_8 :
    m9t03_04ba_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_9 :
    m9t03_04ba_odBoxOk 19
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_10 :
    m9t03_04ba_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_11 :
    m9t03_04ba_odBoxOk 19
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_12 :
    m9t03_04ba_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_13 :
    m9t03_04ba_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_14 :
    m9t03_04ba_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_15 :
    m9t03_04ba_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_16 :
    m9t03_04ba_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_17 :
    m9t03_04ba_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_18 :
    m9t03_04ba_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_19 :
    m9t03_04ba_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_20 :
    m9t03_04ba_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_21 :
    m9t03_04ba_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_22 :
    m9t03_04ba_odBoxOk 19
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_23 :
    m9t03_04ba_odBoxOk 19
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_24 :
    m9t03_04ba_odBoxOk 19
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_25 :
    m9t03_04ba_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_26 :
    m9t03_04ba_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od19_27 :
    m9t03_04ba_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 19
      48 1 20 1 m9t03_04ba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od19_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od20_0 :
    m9t03_04ba_odBoxOk 20
      ⟨42, 43, 2, 27, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_1 :
    m9t03_04ba_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_2 :
    m9t03_04ba_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_3 :
    m9t03_04ba_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_4 :
    m9t03_04ba_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_5 :
    m9t03_04ba_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_6 :
    m9t03_04ba_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_7 :
    m9t03_04ba_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_8 :
    m9t03_04ba_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_9 :
    m9t03_04ba_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_10 :
    m9t03_04ba_odBoxOk 20
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_11 :
    m9t03_04ba_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_12 :
    m9t03_04ba_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_13 :
    m9t03_04ba_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_14 :
    m9t03_04ba_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_15 :
    m9t03_04ba_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_16 :
    m9t03_04ba_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_17 :
    m9t03_04ba_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_18 :
    m9t03_04ba_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_19 :
    m9t03_04ba_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_20 :
    m9t03_04ba_odBoxOk 20
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_21 :
    m9t03_04ba_odBoxOk 20
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_22 :
    m9t03_04ba_odBoxOk 20
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_23 :
    m9t03_04ba_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_24 :
    m9t03_04ba_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_25 :
    m9t03_04ba_odBoxOk 20
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od20_26 :
    m9t03_04ba_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 20
      48 1 21 1 m9t03_04ba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od20_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od21_0 :
    m9t03_04ba_odBoxOk 21
      ⟨44, 45, 2, 26, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_1 :
    m9t03_04ba_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_2 :
    m9t03_04ba_odBoxOk 21
      ⟨91, 93, 4, 26, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_3 :
    m9t03_04ba_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_4 :
    m9t03_04ba_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_5 :
    m9t03_04ba_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_6 :
    m9t03_04ba_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_7 :
    m9t03_04ba_odBoxOk 21
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_8 :
    m9t03_04ba_odBoxOk 21
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_9 :
    m9t03_04ba_odBoxOk 21
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_10 :
    m9t03_04ba_odBoxOk 21
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_11 :
    m9t03_04ba_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_12 :
    m9t03_04ba_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_13 :
    m9t03_04ba_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_14 :
    m9t03_04ba_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_15 :
    m9t03_04ba_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_16 :
    m9t03_04ba_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_17 :
    m9t03_04ba_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_18 :
    m9t03_04ba_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_19 :
    m9t03_04ba_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_20 :
    m9t03_04ba_odBoxOk 21
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_21 :
    m9t03_04ba_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_22 :
    m9t03_04ba_odBoxOk 21
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_23 :
    m9t03_04ba_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od21_24 :
    m9t03_04ba_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 21
      48 1 22 1 m9t03_04ba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od21_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od22_0 :
    m9t03_04ba_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_1 :
    m9t03_04ba_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_2 :
    m9t03_04ba_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_3 :
    m9t03_04ba_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_4 :
    m9t03_04ba_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_5 :
    m9t03_04ba_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_6 :
    m9t03_04ba_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_7 :
    m9t03_04ba_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_8 :
    m9t03_04ba_odBoxOk 22
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_9 :
    m9t03_04ba_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_10 :
    m9t03_04ba_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_11 :
    m9t03_04ba_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_12 :
    m9t03_04ba_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_13 :
    m9t03_04ba_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_14 :
    m9t03_04ba_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_15 :
    m9t03_04ba_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_16 :
    m9t03_04ba_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_17 :
    m9t03_04ba_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_18 :
    m9t03_04ba_odBoxOk 22
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_19 :
    m9t03_04ba_odBoxOk 22
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_20 :
    m9t03_04ba_odBoxOk 22
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_21 :
    m9t03_04ba_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_22 :
    m9t03_04ba_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od22_23 :
    m9t03_04ba_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 22
      48 1 23 1 m9t03_04ba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od22_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od23_0 :
    m9t03_04ba_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_1 :
    m9t03_04ba_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_2 :
    m9t03_04ba_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_3 :
    m9t03_04ba_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_4 :
    m9t03_04ba_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_5 :
    m9t03_04ba_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_6 :
    m9t03_04ba_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_7 :
    m9t03_04ba_odBoxOk 23
      ⟨109, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_8 :
    m9t03_04ba_odBoxOk 23
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_9 :
    m9t03_04ba_odBoxOk 23
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_10 :
    m9t03_04ba_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_11 :
    m9t03_04ba_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_12 :
    m9t03_04ba_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_13 :
    m9t03_04ba_odBoxOk 23
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_14 :
    m9t03_04ba_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_15 :
    m9t03_04ba_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_16 :
    m9t03_04ba_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_17 :
    m9t03_04ba_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_18 :
    m9t03_04ba_odBoxOk 23
      ⟨153, 161, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_19 :
    m9t03_04ba_odBoxOk 23
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_20 :
    m9t03_04ba_odBoxOk 23
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_21 :
    m9t03_04ba_odBoxOk 23
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od23_22 :
    m9t03_04ba_odBoxOk 23
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 23
      48 1 24 1 m9t03_04ba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od23_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od24_0 :
    m9t03_04ba_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_1 :
    m9t03_04ba_odBoxOk 24
      ⟨102, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_2 :
    m9t03_04ba_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_3 :
    m9t03_04ba_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_4 :
    m9t03_04ba_odBoxOk 24
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_5 :
    m9t03_04ba_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_6 :
    m9t03_04ba_odBoxOk 24
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_7 :
    m9t03_04ba_odBoxOk 24
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_8 :
    m9t03_04ba_odBoxOk 24
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_9 :
    m9t03_04ba_odBoxOk 24
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_10 :
    m9t03_04ba_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_11 :
    m9t03_04ba_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_12 :
    m9t03_04ba_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_13 :
    m9t03_04ba_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_14 :
    m9t03_04ba_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_15 :
    m9t03_04ba_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_16 :
    m9t03_04ba_odBoxOk 24
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_17 :
    m9t03_04ba_odBoxOk 24
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_18 :
    m9t03_04ba_odBoxOk 24
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_19 :
    m9t03_04ba_odBoxOk 24
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od24_20 :
    m9t03_04ba_odBoxOk 24
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 24
      48 1 25 1 m9t03_04ba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od24_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od25_0 :
    m9t03_04ba_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_1 :
    m9t03_04ba_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_2 :
    m9t03_04ba_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_3 :
    m9t03_04ba_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_4 :
    m9t03_04ba_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_5 :
    m9t03_04ba_odBoxOk 25
      ⟨113, 117, 4, 20, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_6 :
    m9t03_04ba_odBoxOk 25
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_7 :
    m9t03_04ba_odBoxOk 25
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_8 :
    m9t03_04ba_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_9 :
    m9t03_04ba_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_10 :
    m9t03_04ba_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_11 :
    m9t03_04ba_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_12 :
    m9t03_04ba_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_13 :
    m9t03_04ba_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_14 :
    m9t03_04ba_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_15 :
    m9t03_04ba_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_16 :
    m9t03_04ba_odBoxOk 25
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_17 :
    m9t03_04ba_odBoxOk 25
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_18 :
    m9t03_04ba_odBoxOk 25
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_19 :
    m9t03_04ba_odBoxOk 25
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od25_20 :
    m9t03_04ba_odBoxOk 25
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 25
      48 1 26 1 m9t03_04ba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od25_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od26_0 :
    m9t03_04ba_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_1 :
    m9t03_04ba_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_2 :
    m9t03_04ba_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_3 :
    m9t03_04ba_odBoxOk 26
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_4 :
    m9t03_04ba_odBoxOk 26
      ⟨29, 30, 1, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_5 :
    m9t03_04ba_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_6 :
    m9t03_04ba_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_7 :
    m9t03_04ba_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_8 :
    m9t03_04ba_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_9 :
    m9t03_04ba_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_10 :
    m9t03_04ba_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_11 :
    m9t03_04ba_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_12 :
    m9t03_04ba_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_13 :
    m9t03_04ba_odBoxOk 26
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_14 :
    m9t03_04ba_odBoxOk 26
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_15 :
    m9t03_04ba_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_16 :
    m9t03_04ba_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od26_17 :
    m9t03_04ba_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 26
      48 1 27 1 m9t03_04ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od26_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t03_04ba_od27_0 :
    m9t03_04ba_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_1 :
    m9t03_04ba_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_2 :
    m9t03_04ba_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_3 :
    m9t03_04ba_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_4 :
    m9t03_04ba_odBoxOk 27
      ⟨119, 123, 4, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_5 :
    m9t03_04ba_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_6 :
    m9t03_04ba_odBoxOk 27
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_7 :
    m9t03_04ba_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_8 :
    m9t03_04ba_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_9 :
    m9t03_04ba_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_10 :
    m9t03_04ba_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_11 :
    m9t03_04ba_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_12 :
    m9t03_04ba_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_13 :
    m9t03_04ba_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_14 :
    m9t03_04ba_odBoxOk 27
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_15 :
    m9t03_04ba_odBoxOk 27
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_16 :
    m9t03_04ba_odBoxOk 27
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_17 :
    m9t03_04ba_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04ba_od27_18 :
    m9t03_04ba_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04ba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04ba_pPos m9t03_04ba_pNeg m9t03_04ba_pPosCol m9t03_04ba_pNegCol
      2066 2067 5552 5554 4000 27
      48 1 28 1 m9t03_04ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04ba_od27_18 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
