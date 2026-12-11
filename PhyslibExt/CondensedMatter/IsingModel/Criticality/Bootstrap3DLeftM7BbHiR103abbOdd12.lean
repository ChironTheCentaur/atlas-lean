/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abbCore

/-!
# Mixed Odd Chunk 12 for `[0.514625,0.515]x[1.365375,1.36575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..31]` for `m7hr1_03abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03abb_od17_0 :
    m7hr1_03abb_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_1 :
    m7hr1_03abb_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_2 :
    m7hr1_03abb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_3 :
    m7hr1_03abb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_4 :
    m7hr1_03abb_odBoxOk 17
      ⟨38, 39, 2, 29, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_5 :
    m7hr1_03abb_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_6 :
    m7hr1_03abb_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_7 :
    m7hr1_03abb_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_8 :
    m7hr1_03abb_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_9 :
    m7hr1_03abb_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_10 :
    m7hr1_03abb_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_11 :
    m7hr1_03abb_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_12 :
    m7hr1_03abb_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_13 :
    m7hr1_03abb_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_14 :
    m7hr1_03abb_odBoxOk 17
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_15 :
    m7hr1_03abb_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_16 :
    m7hr1_03abb_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_17 :
    m7hr1_03abb_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_18 :
    m7hr1_03abb_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_19 :
    m7hr1_03abb_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_20 :
    m7hr1_03abb_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_21 :
    m7hr1_03abb_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_22 :
    m7hr1_03abb_odBoxOk 17
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_23 :
    m7hr1_03abb_odBoxOk 17
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_24 :
    m7hr1_03abb_odBoxOk 17
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_25 :
    m7hr1_03abb_odBoxOk 17
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_26 :
    m7hr1_03abb_odBoxOk 17
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_27 :
    m7hr1_03abb_odBoxOk 17
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_28 :
    m7hr1_03abb_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od17_29 :
    m7hr1_03abb_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 17
      48 1 18 1 m7hr1_03abb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od17_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od18_0 :
    m7hr1_03abb_odBoxOk 18
      ⟨38, 39, 2, 29, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_1 :
    m7hr1_03abb_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_2 :
    m7hr1_03abb_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_3 :
    m7hr1_03abb_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_4 :
    m7hr1_03abb_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_5 :
    m7hr1_03abb_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_6 :
    m7hr1_03abb_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_7 :
    m7hr1_03abb_odBoxOk 18
      ⟨89, 93, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_8 :
    m7hr1_03abb_odBoxOk 18
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_9 :
    m7hr1_03abb_odBoxOk 18
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_10 :
    m7hr1_03abb_odBoxOk 18
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_11 :
    m7hr1_03abb_odBoxOk 18
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_12 :
    m7hr1_03abb_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_13 :
    m7hr1_03abb_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_14 :
    m7hr1_03abb_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_15 :
    m7hr1_03abb_odBoxOk 18
      ⟨121, 129, 4, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_16 :
    m7hr1_03abb_odBoxOk 18
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_17 :
    m7hr1_03abb_odBoxOk 18
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_18 :
    m7hr1_03abb_odBoxOk 18
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_19 :
    m7hr1_03abb_odBoxOk 18
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_20 :
    m7hr1_03abb_odBoxOk 18
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_21 :
    m7hr1_03abb_odBoxOk 18
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_22 :
    m7hr1_03abb_odBoxOk 18
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od18_23 :
    m7hr1_03abb_odBoxOk 18
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 18
      48 1 19 1 m7hr1_03abb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od18_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od19_0 :
    m7hr1_03abb_odBoxOk 19
      ⟨40, 41, 2, 28, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_1 :
    m7hr1_03abb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_2 :
    m7hr1_03abb_odBoxOk 19
      ⟨83, 85, 4, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_3 :
    m7hr1_03abb_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_4 :
    m7hr1_03abb_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_5 :
    m7hr1_03abb_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_6 :
    m7hr1_03abb_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_7 :
    m7hr1_03abb_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_8 :
    m7hr1_03abb_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_9 :
    m7hr1_03abb_odBoxOk 19
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_10 :
    m7hr1_03abb_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_11 :
    m7hr1_03abb_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_12 :
    m7hr1_03abb_odBoxOk 19
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_13 :
    m7hr1_03abb_odBoxOk 19
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_14 :
    m7hr1_03abb_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_15 :
    m7hr1_03abb_odBoxOk 19
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_16 :
    m7hr1_03abb_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_17 :
    m7hr1_03abb_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_18 :
    m7hr1_03abb_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_19 :
    m7hr1_03abb_odBoxOk 19
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_20 :
    m7hr1_03abb_odBoxOk 19
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_21 :
    m7hr1_03abb_odBoxOk 19
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_22 :
    m7hr1_03abb_odBoxOk 19
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_23 :
    m7hr1_03abb_odBoxOk 19
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_24 :
    m7hr1_03abb_odBoxOk 19
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_25 :
    m7hr1_03abb_odBoxOk 19
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od19_26 :
    m7hr1_03abb_odBoxOk 19
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 19
      48 1 20 1 m7hr1_03abb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od19_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od20_0 :
    m7hr1_03abb_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_1 :
    m7hr1_03abb_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_2 :
    m7hr1_03abb_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_3 :
    m7hr1_03abb_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_4 :
    m7hr1_03abb_odBoxOk 20
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_5 :
    m7hr1_03abb_odBoxOk 20
      ⟨93, 97, 4, 25, 15, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_6 :
    m7hr1_03abb_odBoxOk 20
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_7 :
    m7hr1_03abb_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_8 :
    m7hr1_03abb_odBoxOk 20
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_9 :
    m7hr1_03abb_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_10 :
    m7hr1_03abb_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_11 :
    m7hr1_03abb_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_12 :
    m7hr1_03abb_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_13 :
    m7hr1_03abb_odBoxOk 20
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_14 :
    m7hr1_03abb_odBoxOk 20
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_15 :
    m7hr1_03abb_odBoxOk 20
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_16 :
    m7hr1_03abb_odBoxOk 20
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_17 :
    m7hr1_03abb_odBoxOk 20
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_18 :
    m7hr1_03abb_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_19 :
    m7hr1_03abb_odBoxOk 20
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od20_20 :
    m7hr1_03abb_odBoxOk 20
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 20
      48 1 21 1 m7hr1_03abb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od20_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od21_0 :
    m7hr1_03abb_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_1 :
    m7hr1_03abb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_2 :
    m7hr1_03abb_odBoxOk 21
      ⟨91, 93, 4, 26, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_3 :
    m7hr1_03abb_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_4 :
    m7hr1_03abb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_5 :
    m7hr1_03abb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_6 :
    m7hr1_03abb_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_7 :
    m7hr1_03abb_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_8 :
    m7hr1_03abb_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_9 :
    m7hr1_03abb_odBoxOk 21
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_10 :
    m7hr1_03abb_odBoxOk 21
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_11 :
    m7hr1_03abb_odBoxOk 21
      ⟨109, 113, 4, 21, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_12 :
    m7hr1_03abb_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_13 :
    m7hr1_03abb_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_14 :
    m7hr1_03abb_odBoxOk 21
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_15 :
    m7hr1_03abb_odBoxOk 21
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_16 :
    m7hr1_03abb_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_17 :
    m7hr1_03abb_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_18 :
    m7hr1_03abb_odBoxOk 21
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_19 :
    m7hr1_03abb_odBoxOk 21
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_20 :
    m7hr1_03abb_odBoxOk 21
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_21 :
    m7hr1_03abb_odBoxOk 21
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_22 :
    m7hr1_03abb_odBoxOk 21
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_23 :
    m7hr1_03abb_odBoxOk 21
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od21_24 :
    m7hr1_03abb_odBoxOk 21
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 21
      48 1 22 1 m7hr1_03abb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od21_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od22_0 :
    m7hr1_03abb_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_1 :
    m7hr1_03abb_odBoxOk 22
      ⟨47, 48, 2, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_2 :
    m7hr1_03abb_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_3 :
    m7hr1_03abb_odBoxOk 22
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_4 :
    m7hr1_03abb_odBoxOk 22
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_5 :
    m7hr1_03abb_odBoxOk 22
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_6 :
    m7hr1_03abb_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_7 :
    m7hr1_03abb_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_8 :
    m7hr1_03abb_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_9 :
    m7hr1_03abb_odBoxOk 22
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_10 :
    m7hr1_03abb_odBoxOk 22
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_11 :
    m7hr1_03abb_odBoxOk 22
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_12 :
    m7hr1_03abb_odBoxOk 22
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_13 :
    m7hr1_03abb_odBoxOk 22
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_14 :
    m7hr1_03abb_odBoxOk 22
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_15 :
    m7hr1_03abb_odBoxOk 22
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_16 :
    m7hr1_03abb_odBoxOk 22
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od22_17 :
    m7hr1_03abb_odBoxOk 22
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 22
      48 1 23 1 m7hr1_03abb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od22_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od23_0 :
    m7hr1_03abb_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_1 :
    m7hr1_03abb_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_2 :
    m7hr1_03abb_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_3 :
    m7hr1_03abb_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_4 :
    m7hr1_03abb_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_5 :
    m7hr1_03abb_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_6 :
    m7hr1_03abb_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_7 :
    m7hr1_03abb_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_8 :
    m7hr1_03abb_odBoxOk 23
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_9 :
    m7hr1_03abb_odBoxOk 23
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_10 :
    m7hr1_03abb_odBoxOk 23
      ⟨115, 119, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_11 :
    m7hr1_03abb_odBoxOk 23
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_12 :
    m7hr1_03abb_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_13 :
    m7hr1_03abb_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_14 :
    m7hr1_03abb_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_15 :
    m7hr1_03abb_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_16 :
    m7hr1_03abb_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_17 :
    m7hr1_03abb_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_18 :
    m7hr1_03abb_odBoxOk 23
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_19 :
    m7hr1_03abb_odBoxOk 23
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_20 :
    m7hr1_03abb_odBoxOk 23
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_21 :
    m7hr1_03abb_odBoxOk 23
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_22 :
    m7hr1_03abb_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od23_23 :
    m7hr1_03abb_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 23
      48 1 24 1 m7hr1_03abb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od23_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od24_0 :
    m7hr1_03abb_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_1 :
    m7hr1_03abb_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_2 :
    m7hr1_03abb_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_3 :
    m7hr1_03abb_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_4 :
    m7hr1_03abb_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_5 :
    m7hr1_03abb_odBoxOk 24
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_6 :
    m7hr1_03abb_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_7 :
    m7hr1_03abb_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_8 :
    m7hr1_03abb_odBoxOk 24
      ⟨63, 67, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_9 :
    m7hr1_03abb_odBoxOk 24
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_10 :
    m7hr1_03abb_odBoxOk 24
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_11 :
    m7hr1_03abb_odBoxOk 24
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_12 :
    m7hr1_03abb_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_13 :
    m7hr1_03abb_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_14 :
    m7hr1_03abb_odBoxOk 24
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od24_15 :
    m7hr1_03abb_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 24
      48 1 25 1 m7hr1_03abb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od24_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od25_0 :
    m7hr1_03abb_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_1 :
    m7hr1_03abb_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_2 :
    m7hr1_03abb_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_3 :
    m7hr1_03abb_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_4 :
    m7hr1_03abb_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_5 :
    m7hr1_03abb_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_6 :
    m7hr1_03abb_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_7 :
    m7hr1_03abb_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_8 :
    m7hr1_03abb_odBoxOk 25
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_9 :
    m7hr1_03abb_odBoxOk 25
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_10 :
    m7hr1_03abb_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_11 :
    m7hr1_03abb_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_12 :
    m7hr1_03abb_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_13 :
    m7hr1_03abb_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_14 :
    m7hr1_03abb_odBoxOk 25
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_15 :
    m7hr1_03abb_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_16 :
    m7hr1_03abb_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_17 :
    m7hr1_03abb_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_18 :
    m7hr1_03abb_odBoxOk 25
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_19 :
    m7hr1_03abb_odBoxOk 25
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_20 :
    m7hr1_03abb_odBoxOk 25
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_21 :
    m7hr1_03abb_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od25_22 :
    m7hr1_03abb_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 25
      48 1 26 1 m7hr1_03abb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od25_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od26_0 :
    m7hr1_03abb_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_1 :
    m7hr1_03abb_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_2 :
    m7hr1_03abb_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_3 :
    m7hr1_03abb_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_4 :
    m7hr1_03abb_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_5 :
    m7hr1_03abb_odBoxOk 26
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_6 :
    m7hr1_03abb_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_7 :
    m7hr1_03abb_odBoxOk 26
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_8 :
    m7hr1_03abb_odBoxOk 26
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_9 :
    m7hr1_03abb_odBoxOk 26
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_10 :
    m7hr1_03abb_odBoxOk 26
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_11 :
    m7hr1_03abb_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_12 :
    m7hr1_03abb_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od26_13 :
    m7hr1_03abb_odBoxOk 26
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 26
      48 1 27 1 m7hr1_03abb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od26_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od27_0 :
    m7hr1_03abb_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_1 :
    m7hr1_03abb_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_2 :
    m7hr1_03abb_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_3 :
    m7hr1_03abb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_4 :
    m7hr1_03abb_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_5 :
    m7hr1_03abb_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_6 :
    m7hr1_03abb_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_7 :
    m7hr1_03abb_odBoxOk 27
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_8 :
    m7hr1_03abb_odBoxOk 27
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_9 :
    m7hr1_03abb_odBoxOk 27
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_10 :
    m7hr1_03abb_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_11 :
    m7hr1_03abb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_12 :
    m7hr1_03abb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_13 :
    m7hr1_03abb_odBoxOk 27
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_14 :
    m7hr1_03abb_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_15 :
    m7hr1_03abb_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_16 :
    m7hr1_03abb_odBoxOk 27
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_17 :
    m7hr1_03abb_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_18 :
    m7hr1_03abb_odBoxOk 27
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_19 :
    m7hr1_03abb_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od27_20 :
    m7hr1_03abb_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 27
      48 1 28 1 m7hr1_03abb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od28_0 :
    m7hr1_03abb_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_1 :
    m7hr1_03abb_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_2 :
    m7hr1_03abb_odBoxOk 28
      ⟨30, 31, 1, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_3 :
    m7hr1_03abb_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_4 :
    m7hr1_03abb_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_5 :
    m7hr1_03abb_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_6 :
    m7hr1_03abb_odBoxOk 28
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_7 :
    m7hr1_03abb_odBoxOk 28
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_8 :
    m7hr1_03abb_odBoxOk 28
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_9 :
    m7hr1_03abb_odBoxOk 28
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_10 :
    m7hr1_03abb_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_11 :
    m7hr1_03abb_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od28_12 :
    m7hr1_03abb_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 28
      48 1 29 1 m7hr1_03abb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od28_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od29_0 :
    m7hr1_03abb_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_1 :
    m7hr1_03abb_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_2 :
    m7hr1_03abb_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_3 :
    m7hr1_03abb_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_4 :
    m7hr1_03abb_odBoxOk 29
      ⟨127, 131, 4, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_5 :
    m7hr1_03abb_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_6 :
    m7hr1_03abb_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_7 :
    m7hr1_03abb_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_8 :
    m7hr1_03abb_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_9 :
    m7hr1_03abb_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_10 :
    m7hr1_03abb_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_11 :
    m7hr1_03abb_odBoxOk 29
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_12 :
    m7hr1_03abb_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_13 :
    m7hr1_03abb_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_14 :
    m7hr1_03abb_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_15 :
    m7hr1_03abb_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_16 :
    m7hr1_03abb_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od29_17 :
    m7hr1_03abb_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 29
      48 1 30 1 m7hr1_03abb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od29_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od30_0 :
    m7hr1_03abb_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_1 :
    m7hr1_03abb_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_2 :
    m7hr1_03abb_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_3 :
    m7hr1_03abb_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_4 :
    m7hr1_03abb_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_5 :
    m7hr1_03abb_odBoxOk 30
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_6 :
    m7hr1_03abb_odBoxOk 30
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_7 :
    m7hr1_03abb_odBoxOk 30
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_8 :
    m7hr1_03abb_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_9 :
    m7hr1_03abb_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od30_10 :
    m7hr1_03abb_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 30
      48 1 31 1 m7hr1_03abb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od30_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od31_0 :
    m7hr1_03abb_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_1 :
    m7hr1_03abb_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_2 :
    m7hr1_03abb_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_3 :
    m7hr1_03abb_odBoxOk 31
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_4 :
    m7hr1_03abb_odBoxOk 31
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_5 :
    m7hr1_03abb_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_6 :
    m7hr1_03abb_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_7 :
    m7hr1_03abb_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_8 :
    m7hr1_03abb_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_9 :
    m7hr1_03abb_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_10 :
    m7hr1_03abb_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_11 :
    m7hr1_03abb_odBoxOk 31
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_12 :
    m7hr1_03abb_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_13 :
    m7hr1_03abb_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_14 :
    m7hr1_03abb_odBoxOk 31
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_15 :
    m7hr1_03abb_odBoxOk 31
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od31_16 :
    m7hr1_03abb_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 31
      48 1 32 1 m7hr1_03abb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od31_16 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
