/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17babaaCore

/-!
# Mixed Odd Chunk 11 for `[0.512,0.512375]x[1.28875,1.289375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..40]` for `m7a_17babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babaa_od17_0 :
    m7a_17babaa_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_1 :
    m7a_17babaa_odBoxOk 17
      ⟨37, 38, 2, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_2 :
    m7a_17babaa_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_3 :
    m7a_17babaa_odBoxOk 17
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_4 :
    m7a_17babaa_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_5 :
    m7a_17babaa_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_6 :
    m7a_17babaa_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_7 :
    m7a_17babaa_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_8 :
    m7a_17babaa_odBoxOk 17
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_9 :
    m7a_17babaa_odBoxOk 17
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_10 :
    m7a_17babaa_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_11 :
    m7a_17babaa_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_12 :
    m7a_17babaa_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_13 :
    m7a_17babaa_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_14 :
    m7a_17babaa_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_15 :
    m7a_17babaa_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_16 :
    m7a_17babaa_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_17 :
    m7a_17babaa_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_18 :
    m7a_17babaa_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_19 :
    m7a_17babaa_odBoxOk 17
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_20 :
    m7a_17babaa_odBoxOk 17
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_21 :
    m7a_17babaa_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_22 :
    m7a_17babaa_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_23 :
    m7a_17babaa_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_24 :
    m7a_17babaa_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od17_25 :
    m7a_17babaa_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 17
      48 1 18 1 m7a_17babaa_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od17_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od18_0 :
    m7a_17babaa_odBoxOk 18
      ⟨38, 39, 2, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_1 :
    m7a_17babaa_odBoxOk 18
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_2 :
    m7a_17babaa_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_3 :
    m7a_17babaa_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_4 :
    m7a_17babaa_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_5 :
    m7a_17babaa_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_6 :
    m7a_17babaa_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_7 :
    m7a_17babaa_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_8 :
    m7a_17babaa_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_9 :
    m7a_17babaa_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_10 :
    m7a_17babaa_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_11 :
    m7a_17babaa_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_12 :
    m7a_17babaa_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_13 :
    m7a_17babaa_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_14 :
    m7a_17babaa_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_15 :
    m7a_17babaa_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_16 :
    m7a_17babaa_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_17 :
    m7a_17babaa_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_18 :
    m7a_17babaa_odBoxOk 18
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_19 :
    m7a_17babaa_odBoxOk 18
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_20 :
    m7a_17babaa_odBoxOk 18
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_21 :
    m7a_17babaa_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_22 :
    m7a_17babaa_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_23 :
    m7a_17babaa_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_24 :
    m7a_17babaa_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od18_25 :
    m7a_17babaa_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 18
      48 1 19 1 m7a_17babaa_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od18_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od19_0 :
    m7a_17babaa_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_1 :
    m7a_17babaa_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_2 :
    m7a_17babaa_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_3 :
    m7a_17babaa_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_4 :
    m7a_17babaa_odBoxOk 19
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_5 :
    m7a_17babaa_odBoxOk 19
      ⟨45, 47, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_6 :
    m7a_17babaa_odBoxOk 19
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_7 :
    m7a_17babaa_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_8 :
    m7a_17babaa_odBoxOk 19
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_9 :
    m7a_17babaa_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_10 :
    m7a_17babaa_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_11 :
    m7a_17babaa_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_12 :
    m7a_17babaa_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_13 :
    m7a_17babaa_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_14 :
    m7a_17babaa_odBoxOk 19
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_15 :
    m7a_17babaa_odBoxOk 19
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_16 :
    m7a_17babaa_odBoxOk 19
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_17 :
    m7a_17babaa_odBoxOk 19
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_18 :
    m7a_17babaa_odBoxOk 19
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_19 :
    m7a_17babaa_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_20 :
    m7a_17babaa_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_21 :
    m7a_17babaa_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od19_22 :
    m7a_17babaa_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 19
      48 1 20 1 m7a_17babaa_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od19_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od20_0 :
    m7a_17babaa_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_1 :
    m7a_17babaa_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_2 :
    m7a_17babaa_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_3 :
    m7a_17babaa_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_4 :
    m7a_17babaa_odBoxOk 20
      ⟨23, 24, 1, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_5 :
    m7a_17babaa_odBoxOk 20
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_6 :
    m7a_17babaa_odBoxOk 20
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_7 :
    m7a_17babaa_odBoxOk 20
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_8 :
    m7a_17babaa_odBoxOk 20
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_9 :
    m7a_17babaa_odBoxOk 20
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_10 :
    m7a_17babaa_odBoxOk 20
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_11 :
    m7a_17babaa_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_12 :
    m7a_17babaa_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_13 :
    m7a_17babaa_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_14 :
    m7a_17babaa_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_15 :
    m7a_17babaa_odBoxOk 20
      ⟨34, 36, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_16 :
    m7a_17babaa_odBoxOk 20
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_17 :
    m7a_17babaa_odBoxOk 20
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_18 :
    m7a_17babaa_odBoxOk 20
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_19 :
    m7a_17babaa_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_20 :
    m7a_17babaa_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od20_21 :
    m7a_17babaa_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 20
      48 1 21 1 m7a_17babaa_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od20_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od21_0 :
    m7a_17babaa_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_1 :
    m7a_17babaa_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_2 :
    m7a_17babaa_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_3 :
    m7a_17babaa_odBoxOk 21
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_4 :
    m7a_17babaa_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_5 :
    m7a_17babaa_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_6 :
    m7a_17babaa_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_7 :
    m7a_17babaa_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_8 :
    m7a_17babaa_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_9 :
    m7a_17babaa_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_10 :
    m7a_17babaa_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_11 :
    m7a_17babaa_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_12 :
    m7a_17babaa_odBoxOk 21
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_13 :
    m7a_17babaa_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_14 :
    m7a_17babaa_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_15 :
    m7a_17babaa_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_16 :
    m7a_17babaa_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_17 :
    m7a_17babaa_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_18 :
    m7a_17babaa_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od21_19 :
    m7a_17babaa_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 21
      48 1 22 1 m7a_17babaa_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od21_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od22_0 :
    m7a_17babaa_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_1 :
    m7a_17babaa_odBoxOk 22
      ⟨47, 48, 2, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_2 :
    m7a_17babaa_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_3 :
    m7a_17babaa_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_4 :
    m7a_17babaa_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_5 :
    m7a_17babaa_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_6 :
    m7a_17babaa_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_7 :
    m7a_17babaa_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_8 :
    m7a_17babaa_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_9 :
    m7a_17babaa_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_10 :
    m7a_17babaa_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_11 :
    m7a_17babaa_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_12 :
    m7a_17babaa_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_13 :
    m7a_17babaa_odBoxOk 22
      ⟨69, 73, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_14 :
    m7a_17babaa_odBoxOk 22
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_15 :
    m7a_17babaa_odBoxOk 22
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_16 :
    m7a_17babaa_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_17 :
    m7a_17babaa_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_18 :
    m7a_17babaa_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od22_19 :
    m7a_17babaa_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 22
      48 1 23 1 m7a_17babaa_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od22_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od23_0 :
    m7a_17babaa_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_1 :
    m7a_17babaa_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_2 :
    m7a_17babaa_odBoxOk 23
      ⟨25, 26, 1, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_3 :
    m7a_17babaa_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_4 :
    m7a_17babaa_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_5 :
    m7a_17babaa_odBoxOk 23
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_6 :
    m7a_17babaa_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_7 :
    m7a_17babaa_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_8 :
    m7a_17babaa_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_9 :
    m7a_17babaa_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_10 :
    m7a_17babaa_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_11 :
    m7a_17babaa_odBoxOk 23
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_12 :
    m7a_17babaa_odBoxOk 23
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_13 :
    m7a_17babaa_odBoxOk 23
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_14 :
    m7a_17babaa_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_15 :
    m7a_17babaa_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_16 :
    m7a_17babaa_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od23_17 :
    m7a_17babaa_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 23
      48 1 24 1 m7a_17babaa_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od23_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od24_0 :
    m7a_17babaa_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_1 :
    m7a_17babaa_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_2 :
    m7a_17babaa_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_3 :
    m7a_17babaa_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_4 :
    m7a_17babaa_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_5 :
    m7a_17babaa_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_6 :
    m7a_17babaa_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_7 :
    m7a_17babaa_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_8 :
    m7a_17babaa_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_9 :
    m7a_17babaa_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_10 :
    m7a_17babaa_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_11 :
    m7a_17babaa_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_12 :
    m7a_17babaa_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_13 :
    m7a_17babaa_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_14 :
    m7a_17babaa_odBoxOk 24
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_15 :
    m7a_17babaa_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_16 :
    m7a_17babaa_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od24_17 :
    m7a_17babaa_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 24
      48 1 25 1 m7a_17babaa_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od24_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od25_0 :
    m7a_17babaa_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_1 :
    m7a_17babaa_odBoxOk 25
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_2 :
    m7a_17babaa_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_3 :
    m7a_17babaa_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_4 :
    m7a_17babaa_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_5 :
    m7a_17babaa_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_6 :
    m7a_17babaa_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_7 :
    m7a_17babaa_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_8 :
    m7a_17babaa_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_9 :
    m7a_17babaa_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_10 :
    m7a_17babaa_odBoxOk 25
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_11 :
    m7a_17babaa_odBoxOk 25
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_12 :
    m7a_17babaa_odBoxOk 25
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_13 :
    m7a_17babaa_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_14 :
    m7a_17babaa_odBoxOk 25
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od25_15 :
    m7a_17babaa_odBoxOk 25
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 25
      48 1 26 1 m7a_17babaa_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od25_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od26_0 :
    m7a_17babaa_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_1 :
    m7a_17babaa_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_2 :
    m7a_17babaa_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_3 :
    m7a_17babaa_odBoxOk 26
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_4 :
    m7a_17babaa_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_5 :
    m7a_17babaa_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_6 :
    m7a_17babaa_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_7 :
    m7a_17babaa_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_8 :
    m7a_17babaa_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_9 :
    m7a_17babaa_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_10 :
    m7a_17babaa_odBoxOk 26
      ⟨71, 75, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_11 :
    m7a_17babaa_odBoxOk 26
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_12 :
    m7a_17babaa_odBoxOk 26
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_13 :
    m7a_17babaa_odBoxOk 26
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_14 :
    m7a_17babaa_odBoxOk 26
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od26_15 :
    m7a_17babaa_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 26
      48 1 27 1 m7a_17babaa_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od26_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od27_0 :
    m7a_17babaa_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_1 :
    m7a_17babaa_odBoxOk 27
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_2 :
    m7a_17babaa_odBoxOk 27
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_3 :
    m7a_17babaa_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_4 :
    m7a_17babaa_odBoxOk 27
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_5 :
    m7a_17babaa_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_6 :
    m7a_17babaa_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_7 :
    m7a_17babaa_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_8 :
    m7a_17babaa_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_9 :
    m7a_17babaa_odBoxOk 27
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_10 :
    m7a_17babaa_odBoxOk 27
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_11 :
    m7a_17babaa_odBoxOk 27
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_12 :
    m7a_17babaa_odBoxOk 27
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_13 :
    m7a_17babaa_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od27_14 :
    m7a_17babaa_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 27
      48 1 28 1 m7a_17babaa_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od27_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od28_0 :
    m7a_17babaa_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_1 :
    m7a_17babaa_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_2 :
    m7a_17babaa_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_3 :
    m7a_17babaa_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_4 :
    m7a_17babaa_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_5 :
    m7a_17babaa_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_6 :
    m7a_17babaa_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_7 :
    m7a_17babaa_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_8 :
    m7a_17babaa_odBoxOk 28
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_9 :
    m7a_17babaa_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_10 :
    m7a_17babaa_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_11 :
    m7a_17babaa_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_12 :
    m7a_17babaa_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od28_13 :
    m7a_17babaa_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 28
      48 1 29 1 m7a_17babaa_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od28_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od29_0 :
    m7a_17babaa_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_1 :
    m7a_17babaa_odBoxOk 29
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_2 :
    m7a_17babaa_odBoxOk 29
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_3 :
    m7a_17babaa_odBoxOk 29
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_4 :
    m7a_17babaa_odBoxOk 29
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_5 :
    m7a_17babaa_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_6 :
    m7a_17babaa_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_7 :
    m7a_17babaa_odBoxOk 29
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_8 :
    m7a_17babaa_odBoxOk 29
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_9 :
    m7a_17babaa_odBoxOk 29
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_10 :
    m7a_17babaa_odBoxOk 29
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_11 :
    m7a_17babaa_odBoxOk 29
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od29_12 :
    m7a_17babaa_odBoxOk 29
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 29
      48 1 30 1 m7a_17babaa_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od29_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od30_0 :
    m7a_17babaa_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_1 :
    m7a_17babaa_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_2 :
    m7a_17babaa_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_3 :
    m7a_17babaa_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_4 :
    m7a_17babaa_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_5 :
    m7a_17babaa_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_6 :
    m7a_17babaa_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_7 :
    m7a_17babaa_odBoxOk 30
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_8 :
    m7a_17babaa_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_9 :
    m7a_17babaa_odBoxOk 30
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_10 :
    m7a_17babaa_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_11 :
    m7a_17babaa_odBoxOk 30
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od30_12 :
    m7a_17babaa_odBoxOk 30
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 30
      48 1 31 1 m7a_17babaa_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od30_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od31_0 :
    m7a_17babaa_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_1 :
    m7a_17babaa_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_2 :
    m7a_17babaa_odBoxOk 31
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_3 :
    m7a_17babaa_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_4 :
    m7a_17babaa_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_5 :
    m7a_17babaa_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_6 :
    m7a_17babaa_odBoxOk 31
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_7 :
    m7a_17babaa_odBoxOk 31
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_8 :
    m7a_17babaa_odBoxOk 31
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_9 :
    m7a_17babaa_odBoxOk 31
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_10 :
    m7a_17babaa_odBoxOk 31
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od31_11 :
    m7a_17babaa_odBoxOk 31
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 31
      48 1 32 1 m7a_17babaa_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od31_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od32_0 :
    m7a_17babaa_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_1 :
    m7a_17babaa_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_2 :
    m7a_17babaa_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_3 :
    m7a_17babaa_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_4 :
    m7a_17babaa_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_5 :
    m7a_17babaa_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_6 :
    m7a_17babaa_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_7 :
    m7a_17babaa_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_8 :
    m7a_17babaa_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_9 :
    m7a_17babaa_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od32_10 :
    m7a_17babaa_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 32
      48 1 33 1 m7a_17babaa_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od32_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od33_0 :
    m7a_17babaa_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_1 :
    m7a_17babaa_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_2 :
    m7a_17babaa_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_3 :
    m7a_17babaa_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_4 :
    m7a_17babaa_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_5 :
    m7a_17babaa_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_6 :
    m7a_17babaa_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_7 :
    m7a_17babaa_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_8 :
    m7a_17babaa_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od33_9 :
    m7a_17babaa_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 33
      48 1 34 1 m7a_17babaa_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od33_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od34_0 :
    m7a_17babaa_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_1 :
    m7a_17babaa_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_2 :
    m7a_17babaa_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_3 :
    m7a_17babaa_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_4 :
    m7a_17babaa_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_5 :
    m7a_17babaa_odBoxOk 34
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_6 :
    m7a_17babaa_odBoxOk 34
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_7 :
    m7a_17babaa_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_8 :
    m7a_17babaa_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od34_9 :
    m7a_17babaa_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 34
      48 1 35 1 m7a_17babaa_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od34_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od35_0 :
    m7a_17babaa_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_1 :
    m7a_17babaa_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_2 :
    m7a_17babaa_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_3 :
    m7a_17babaa_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_4 :
    m7a_17babaa_odBoxOk 35
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_5 :
    m7a_17babaa_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_6 :
    m7a_17babaa_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_7 :
    m7a_17babaa_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od35_8 :
    m7a_17babaa_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 35
      48 1 36 1 m7a_17babaa_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od35_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od36_0 :
    m7a_17babaa_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_1 :
    m7a_17babaa_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_2 :
    m7a_17babaa_odBoxOk 36
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_3 :
    m7a_17babaa_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_4 :
    m7a_17babaa_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_5 :
    m7a_17babaa_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_6 :
    m7a_17babaa_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od36_7 :
    m7a_17babaa_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 36
      48 1 37 1 m7a_17babaa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od37_0 :
    m7a_17babaa_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_1 :
    m7a_17babaa_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_2 :
    m7a_17babaa_odBoxOk 37
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_3 :
    m7a_17babaa_odBoxOk 37
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_4 :
    m7a_17babaa_odBoxOk 37
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_5 :
    m7a_17babaa_odBoxOk 37
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_6 :
    m7a_17babaa_odBoxOk 37
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od37_7 :
    m7a_17babaa_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 37
      48 1 38 1 m7a_17babaa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od37_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od38_0 :
    m7a_17babaa_odBoxOk 38
      ⟨78, 79, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od38_1 :
    m7a_17babaa_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od38_2 :
    m7a_17babaa_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od38_3 :
    m7a_17babaa_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od38_4 :
    m7a_17babaa_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od38_5 :
    m7a_17babaa_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od38_6 :
    m7a_17babaa_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 38
      48 1 39 1 m7a_17babaa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od38_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od39_0 :
    m7a_17babaa_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od39_1 :
    m7a_17babaa_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od39_2 :
    m7a_17babaa_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od39_3 :
    m7a_17babaa_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od39_4 :
    m7a_17babaa_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od39_5 :
    m7a_17babaa_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 39
      48 1 40 1 m7a_17babaa_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od39_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babaa_od40_0 :
    m7a_17babaa_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od40_1 :
    m7a_17babaa_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od40_2 :
    m7a_17babaa_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od40_3 :
    m7a_17babaa_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od40_4 :
    m7a_17babaa_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od40_5 :
    m7a_17babaa_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 40
      48 1 41 1 m7a_17babaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
