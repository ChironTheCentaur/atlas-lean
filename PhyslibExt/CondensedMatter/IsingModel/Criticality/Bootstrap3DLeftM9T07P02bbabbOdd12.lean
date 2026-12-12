/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbabbCore

/-!
# Mixed Odd Chunk 12 for `[0.516875,0.517]x[1.396625,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..33]` for `m9t07p_02bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbabb_od20_0 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_1 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_2 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_3 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_4 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_5 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨89, 91, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_6 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_7 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_8 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_9 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_10 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_11 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_12 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_13 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_14 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_15 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_16 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_17 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_18 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_19 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_20 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_21 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_22 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_23 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_24 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_25 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_26 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_27 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_28 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_29 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_30 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_31 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od20_32 :
    m9t07p_02bbabb_odBoxOk 20
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 20
      48 1 21 1 m9t07p_02bbabb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od20_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od21_0 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨88, 89, 4, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_1 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨89, 90, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_2 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_3 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_4 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨46, 47, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_5 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_6 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_7 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_8 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_9 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_10 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨26, 27, 1, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_11 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_12 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_13 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_14 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_15 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_16 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_17 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_18 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_19 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_20 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_21 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_22 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_23 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_24 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_25 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_26 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_27 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od21_28 :
    m9t07p_02bbabb_odBoxOk 21
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 21
      48 1 22 1 m9t07p_02bbabb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od21_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od22_0 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨92, 93, 4, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_1 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨93, 94, 4, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_2 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_3 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_4 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨48, 49, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_5 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_6 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_7 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_8 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_9 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_10 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_11 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_12 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_13 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_14 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_15 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨59, 61, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_16 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_17 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_18 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_19 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_20 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_21 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_22 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_23 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_24 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_25 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_26 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_27 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_28 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od22_29 :
    m9t07p_02bbabb_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 22
      48 1 23 1 m9t07p_02bbabb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od22_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od23_0 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨96, 97, 4, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_1 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨97, 99, 4, 24, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_2 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨99, 101, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_3 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_4 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_5 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_6 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_7 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_8 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_9 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_10 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_11 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_12 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_13 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_14 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_15 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_16 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_17 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_18 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_19 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_20 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_21 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_22 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_23 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_24 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od23_25 :
    m9t07p_02bbabb_odBoxOk 23
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 23
      48 1 24 1 m9t07p_02bbabb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od23_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od24_0 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨100, 101, 4, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_1 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨101, 103, 4, 23, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_2 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨103, 105, 4, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_3 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_4 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_5 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_6 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_7 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_8 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_9 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_10 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_11 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_12 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨123, 127, 4, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_13 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_14 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_15 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_16 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_17 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_18 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_19 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_20 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_21 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_22 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_23 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_24 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od24_25 :
    m9t07p_02bbabb_odBoxOk 24
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 24
      48 1 25 1 m9t07p_02bbabb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od24_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od25_0 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_1 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_2 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_3 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_4 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_5 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_6 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_7 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_8 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_9 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_10 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_11 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_12 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_13 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_14 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_15 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_16 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_17 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_18 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_19 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_20 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_21 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od25_22 :
    m9t07p_02bbabb_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 25
      48 1 26 1 m9t07p_02bbabb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od25_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od26_0 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_1 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_2 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_3 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_4 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_5 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_6 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_7 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_8 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_9 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_10 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_11 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_12 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_13 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_14 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_15 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_16 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_17 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_18 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_19 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_20 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_21 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_22 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od26_23 :
    m9t07p_02bbabb_odBoxOk 26
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 26
      48 1 27 1 m9t07p_02bbabb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od26_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od27_0 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨56, 57, 2, 20, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_1 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_2 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_3 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_4 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_5 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_6 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨123, 127, 4, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_7 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_8 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_9 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_10 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_11 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_12 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_13 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_14 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_15 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_16 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_17 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_18 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_19 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_20 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od27_21 :
    m9t07p_02bbabb_odBoxOk 27
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 27
      48 1 28 1 m9t07p_02bbabb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od27_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od28_0 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_1 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨118, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_2 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_3 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_4 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_5 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_6 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_7 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_8 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_9 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_10 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_11 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_12 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_13 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_14 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_15 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_16 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_17 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_18 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_19 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_20 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_21 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od28_22 :
    m9t07p_02bbabb_odBoxOk 28
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 28
      48 1 29 1 m9t07p_02bbabb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od28_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od29_0 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_1 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_2 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_3 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_4 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_5 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_6 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_7 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_8 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_9 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_10 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_11 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_12 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_13 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_14 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_15 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_16 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_17 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_18 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od29_19 :
    m9t07p_02bbabb_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 29
      48 1 30 1 m9t07p_02bbabb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od29_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od30_0 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_1 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_2 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_3 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_4 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_5 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_6 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_7 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_8 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_9 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_10 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_11 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_12 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_13 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_14 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_15 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_16 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_17 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_18 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_19 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od30_20 :
    m9t07p_02bbabb_odBoxOk 30
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 30
      48 1 31 1 m9t07p_02bbabb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od30_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od31_0 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_1 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_2 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_3 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_4 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_5 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨137, 141, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_6 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_7 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_8 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_9 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_10 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_11 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_12 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_13 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_14 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_15 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_16 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od31_17 :
    m9t07p_02bbabb_odBoxOk 31
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 31
      48 1 32 1 m9t07p_02bbabb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od31_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od32_0 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_1 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_2 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_3 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_4 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_5 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_6 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_7 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_8 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_9 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_10 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_11 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_12 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_13 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_14 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_15 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_16 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_17 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od32_18 :
    m9t07p_02bbabb_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 32
      48 1 33 1 m9t07p_02bbabb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od32_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbabb_od33_0 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_1 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_2 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_3 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_4 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨143, 147, 4, 13, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_5 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_6 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_7 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_8 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_9 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_10 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_11 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_12 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_13 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_14 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbabb_od33_15 :
    m9t07p_02bbabb_odBoxOk 33
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbabb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbabb_pPos m9t07p_02bbabb_pNeg m9t07p_02bbabb_pPosCol m9t07p_02bbabb_pNegCol
      4135 4136 11173 11174 8000 33
      48 1 34 1 m9t07p_02bbabb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbabb_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
