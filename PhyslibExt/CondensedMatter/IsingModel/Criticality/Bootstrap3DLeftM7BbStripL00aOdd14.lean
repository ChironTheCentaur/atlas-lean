/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 14 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..26]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od20_0 :
    m7bbsl_00a_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_1 :
    m7bbsl_00a_odBoxOk 20
      ⟨85, 87, 4, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_2 :
    m7bbsl_00a_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_3 :
    m7bbsl_00a_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_4 :
    m7bbsl_00a_odBoxOk 20
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_5 :
    m7bbsl_00a_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_6 :
    m7bbsl_00a_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_7 :
    m7bbsl_00a_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_8 :
    m7bbsl_00a_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_9 :
    m7bbsl_00a_odBoxOk 20
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_10 :
    m7bbsl_00a_odBoxOk 20
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_11 :
    m7bbsl_00a_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_12 :
    m7bbsl_00a_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_13 :
    m7bbsl_00a_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_14 :
    m7bbsl_00a_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_15 :
    m7bbsl_00a_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_16 :
    m7bbsl_00a_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_17 :
    m7bbsl_00a_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_18 :
    m7bbsl_00a_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_19 :
    m7bbsl_00a_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_20 :
    m7bbsl_00a_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_21 :
    m7bbsl_00a_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_22 :
    m7bbsl_00a_odBoxOk 20
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_23 :
    m7bbsl_00a_odBoxOk 20
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_24 :
    m7bbsl_00a_odBoxOk 20
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_25 :
    m7bbsl_00a_odBoxOk 20
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_26 :
    m7bbsl_00a_odBoxOk 20
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_27 :
    m7bbsl_00a_odBoxOk 20
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od20_28 :
    m7bbsl_00a_odBoxOk 20
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 20
      48 1 21 1 m7bbsl_00a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od20_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od21_0 :
    m7bbsl_00a_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_1 :
    m7bbsl_00a_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_2 :
    m7bbsl_00a_odBoxOk 21
      ⟨91, 93, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_3 :
    m7bbsl_00a_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_4 :
    m7bbsl_00a_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_5 :
    m7bbsl_00a_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_6 :
    m7bbsl_00a_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_7 :
    m7bbsl_00a_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_8 :
    m7bbsl_00a_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_9 :
    m7bbsl_00a_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_10 :
    m7bbsl_00a_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_11 :
    m7bbsl_00a_odBoxOk 21
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_12 :
    m7bbsl_00a_odBoxOk 21
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_13 :
    m7bbsl_00a_odBoxOk 21
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_14 :
    m7bbsl_00a_odBoxOk 21
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_15 :
    m7bbsl_00a_odBoxOk 21
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_16 :
    m7bbsl_00a_odBoxOk 21
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_17 :
    m7bbsl_00a_odBoxOk 21
      ⟨121, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_18 :
    m7bbsl_00a_odBoxOk 21
      ⟨125, 129, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_19 :
    m7bbsl_00a_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_20 :
    m7bbsl_00a_odBoxOk 21
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_21 :
    m7bbsl_00a_odBoxOk 21
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_22 :
    m7bbsl_00a_odBoxOk 21
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_23 :
    m7bbsl_00a_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_24 :
    m7bbsl_00a_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_25 :
    m7bbsl_00a_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_26 :
    m7bbsl_00a_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_27 :
    m7bbsl_00a_odBoxOk 21
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_28 :
    m7bbsl_00a_odBoxOk 21
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_29 :
    m7bbsl_00a_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od21_30 :
    m7bbsl_00a_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 21
      48 1 22 1 m7bbsl_00a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od21_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od22_0 :
    m7bbsl_00a_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_1 :
    m7bbsl_00a_odBoxOk 22
      ⟨47, 48, 2, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_2 :
    m7bbsl_00a_odBoxOk 22
      ⟨48, 49, 2, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_3 :
    m7bbsl_00a_odBoxOk 22
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_4 :
    m7bbsl_00a_odBoxOk 22
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_5 :
    m7bbsl_00a_odBoxOk 22
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_6 :
    m7bbsl_00a_odBoxOk 22
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_7 :
    m7bbsl_00a_odBoxOk 22
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_8 :
    m7bbsl_00a_odBoxOk 22
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_9 :
    m7bbsl_00a_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_10 :
    m7bbsl_00a_odBoxOk 22
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_11 :
    m7bbsl_00a_odBoxOk 22
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_12 :
    m7bbsl_00a_odBoxOk 22
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_13 :
    m7bbsl_00a_odBoxOk 22
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_14 :
    m7bbsl_00a_odBoxOk 22
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_15 :
    m7bbsl_00a_odBoxOk 22
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_16 :
    m7bbsl_00a_odBoxOk 22
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_17 :
    m7bbsl_00a_odBoxOk 22
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_18 :
    m7bbsl_00a_odBoxOk 22
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_19 :
    m7bbsl_00a_odBoxOk 22
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_20 :
    m7bbsl_00a_odBoxOk 22
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_21 :
    m7bbsl_00a_odBoxOk 22
      ⟨41, 43, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_22 :
    m7bbsl_00a_odBoxOk 22
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_23 :
    m7bbsl_00a_odBoxOk 22
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od22_24 :
    m7bbsl_00a_odBoxOk 22
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 22
      48 1 23 1 m7bbsl_00a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od22_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od23_0 :
    m7bbsl_00a_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_1 :
    m7bbsl_00a_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_2 :
    m7bbsl_00a_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_3 :
    m7bbsl_00a_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_4 :
    m7bbsl_00a_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_5 :
    m7bbsl_00a_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_6 :
    m7bbsl_00a_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_7 :
    m7bbsl_00a_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_8 :
    m7bbsl_00a_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_9 :
    m7bbsl_00a_odBoxOk 23
      ⟨113, 115, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_10 :
    m7bbsl_00a_odBoxOk 23
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_11 :
    m7bbsl_00a_odBoxOk 23
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_12 :
    m7bbsl_00a_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_13 :
    m7bbsl_00a_odBoxOk 23
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_14 :
    m7bbsl_00a_odBoxOk 23
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_15 :
    m7bbsl_00a_odBoxOk 23
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_16 :
    m7bbsl_00a_odBoxOk 23
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_17 :
    m7bbsl_00a_odBoxOk 23
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_18 :
    m7bbsl_00a_odBoxOk 23
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_19 :
    m7bbsl_00a_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_20 :
    m7bbsl_00a_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_21 :
    m7bbsl_00a_odBoxOk 23
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_22 :
    m7bbsl_00a_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_23 :
    m7bbsl_00a_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_24 :
    m7bbsl_00a_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_25 :
    m7bbsl_00a_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_26 :
    m7bbsl_00a_odBoxOk 23
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_27 :
    m7bbsl_00a_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od23_28 :
    m7bbsl_00a_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 23
      48 1 24 1 m7bbsl_00a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od23_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od24_0 :
    m7bbsl_00a_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_1 :
    m7bbsl_00a_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_2 :
    m7bbsl_00a_odBoxOk 24
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_3 :
    m7bbsl_00a_odBoxOk 24
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_4 :
    m7bbsl_00a_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_5 :
    m7bbsl_00a_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_6 :
    m7bbsl_00a_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_7 :
    m7bbsl_00a_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_8 :
    m7bbsl_00a_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_9 :
    m7bbsl_00a_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_10 :
    m7bbsl_00a_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_11 :
    m7bbsl_00a_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_12 :
    m7bbsl_00a_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_13 :
    m7bbsl_00a_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_14 :
    m7bbsl_00a_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_15 :
    m7bbsl_00a_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_16 :
    m7bbsl_00a_odBoxOk 24
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_17 :
    m7bbsl_00a_odBoxOk 24
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_18 :
    m7bbsl_00a_odBoxOk 24
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_19 :
    m7bbsl_00a_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_20 :
    m7bbsl_00a_odBoxOk 24
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od24_21 :
    m7bbsl_00a_odBoxOk 24
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 24
      48 1 25 1 m7bbsl_00a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od24_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od25_0 :
    m7bbsl_00a_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_1 :
    m7bbsl_00a_odBoxOk 25
      ⟨106, 107, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_2 :
    m7bbsl_00a_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_3 :
    m7bbsl_00a_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_4 :
    m7bbsl_00a_odBoxOk 25
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_5 :
    m7bbsl_00a_odBoxOk 25
      ⟨113, 115, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_6 :
    m7bbsl_00a_odBoxOk 25
      ⟨115, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_7 :
    m7bbsl_00a_odBoxOk 25
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_8 :
    m7bbsl_00a_odBoxOk 25
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_9 :
    m7bbsl_00a_odBoxOk 25
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_10 :
    m7bbsl_00a_odBoxOk 25
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_11 :
    m7bbsl_00a_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_12 :
    m7bbsl_00a_odBoxOk 25
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_13 :
    m7bbsl_00a_odBoxOk 25
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_14 :
    m7bbsl_00a_odBoxOk 25
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_15 :
    m7bbsl_00a_odBoxOk 25
      ⟨133, 137, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_16 :
    m7bbsl_00a_odBoxOk 25
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_17 :
    m7bbsl_00a_odBoxOk 25
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_18 :
    m7bbsl_00a_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_19 :
    m7bbsl_00a_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_20 :
    m7bbsl_00a_odBoxOk 25
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_21 :
    m7bbsl_00a_odBoxOk 25
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_22 :
    m7bbsl_00a_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_23 :
    m7bbsl_00a_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_24 :
    m7bbsl_00a_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_25 :
    m7bbsl_00a_odBoxOk 25
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_26 :
    m7bbsl_00a_odBoxOk 25
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od25_27 :
    m7bbsl_00a_odBoxOk 25
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 25
      48 1 26 1 m7bbsl_00a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od25_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od26_0 :
    m7bbsl_00a_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_1 :
    m7bbsl_00a_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_2 :
    m7bbsl_00a_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_3 :
    m7bbsl_00a_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_4 :
    m7bbsl_00a_odBoxOk 26
      ⟨29, 30, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_5 :
    m7bbsl_00a_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_6 :
    m7bbsl_00a_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_7 :
    m7bbsl_00a_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_8 :
    m7bbsl_00a_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_9 :
    m7bbsl_00a_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_10 :
    m7bbsl_00a_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_11 :
    m7bbsl_00a_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_12 :
    m7bbsl_00a_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_13 :
    m7bbsl_00a_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_14 :
    m7bbsl_00a_odBoxOk 26
      ⟨39, 41, 1, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_15 :
    m7bbsl_00a_odBoxOk 26
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_16 :
    m7bbsl_00a_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_17 :
    m7bbsl_00a_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od26_18 :
    m7bbsl_00a_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 26
      48 1 27 1 m7bbsl_00a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od26_18 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
