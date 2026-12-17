/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05aCore

/-!
# Mixed Odd Chunk 13 for `[0.516,0.5165]x[1.380313,1.381875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..29]` for `m9abb_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05a_od20_0 :
    m9abb_05a_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_1 :
    m9abb_05a_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_2 :
    m9abb_05a_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_3 :
    m9abb_05a_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_4 :
    m9abb_05a_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_5 :
    m9abb_05a_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_6 :
    m9abb_05a_odBoxOk 20
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_7 :
    m9abb_05a_odBoxOk 20
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_8 :
    m9abb_05a_odBoxOk 20
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_9 :
    m9abb_05a_odBoxOk 20
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_10 :
    m9abb_05a_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_11 :
    m9abb_05a_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_12 :
    m9abb_05a_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_13 :
    m9abb_05a_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_14 :
    m9abb_05a_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_15 :
    m9abb_05a_odBoxOk 20
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_16 :
    m9abb_05a_odBoxOk 20
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_17 :
    m9abb_05a_odBoxOk 20
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_18 :
    m9abb_05a_odBoxOk 20
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_19 :
    m9abb_05a_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_20 :
    m9abb_05a_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_21 :
    m9abb_05a_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od20_22 :
    m9abb_05a_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 20
      48 1 21 1 m9abb_05a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od20_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od21_0 :
    m9abb_05a_odBoxOk 21
      ⟨44, 45, 2, 26, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_1 :
    m9abb_05a_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_2 :
    m9abb_05a_odBoxOk 21
      ⟨91, 92, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_3 :
    m9abb_05a_odBoxOk 21
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_4 :
    m9abb_05a_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_5 :
    m9abb_05a_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_6 :
    m9abb_05a_odBoxOk 21
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_7 :
    m9abb_05a_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_8 :
    m9abb_05a_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_9 :
    m9abb_05a_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_10 :
    m9abb_05a_odBoxOk 21
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_11 :
    m9abb_05a_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_12 :
    m9abb_05a_odBoxOk 21
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_13 :
    m9abb_05a_odBoxOk 21
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_14 :
    m9abb_05a_odBoxOk 21
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_15 :
    m9abb_05a_odBoxOk 21
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_16 :
    m9abb_05a_odBoxOk 21
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_17 :
    m9abb_05a_odBoxOk 21
      ⟨61, 63, 2, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_18 :
    m9abb_05a_odBoxOk 21
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_19 :
    m9abb_05a_odBoxOk 21
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_20 :
    m9abb_05a_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_21 :
    m9abb_05a_odBoxOk 21
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_22 :
    m9abb_05a_odBoxOk 21
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_23 :
    m9abb_05a_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_24 :
    m9abb_05a_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_25 :
    m9abb_05a_odBoxOk 21
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_26 :
    m9abb_05a_odBoxOk 21
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_27 :
    m9abb_05a_odBoxOk 21
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_28 :
    m9abb_05a_odBoxOk 21
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_29 :
    m9abb_05a_odBoxOk 21
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_30 :
    m9abb_05a_odBoxOk 21
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_31 :
    m9abb_05a_odBoxOk 21
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_32 :
    m9abb_05a_odBoxOk 21
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od21_33 :
    m9abb_05a_odBoxOk 21
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 21
      48 1 22 1 m9abb_05a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od21_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od22_0 :
    m9abb_05a_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_1 :
    m9abb_05a_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_2 :
    m9abb_05a_odBoxOk 22
      ⟨95, 97, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_3 :
    m9abb_05a_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_4 :
    m9abb_05a_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_5 :
    m9abb_05a_odBoxOk 22
      ⟨101, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_6 :
    m9abb_05a_odBoxOk 22
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_7 :
    m9abb_05a_odBoxOk 22
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_8 :
    m9abb_05a_odBoxOk 22
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_9 :
    m9abb_05a_odBoxOk 22
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_10 :
    m9abb_05a_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_11 :
    m9abb_05a_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_12 :
    m9abb_05a_odBoxOk 22
      ⟨129, 137, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_13 :
    m9abb_05a_odBoxOk 22
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_14 :
    m9abb_05a_odBoxOk 22
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_15 :
    m9abb_05a_odBoxOk 22
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_16 :
    m9abb_05a_odBoxOk 22
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_17 :
    m9abb_05a_odBoxOk 22
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_18 :
    m9abb_05a_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od22_19 :
    m9abb_05a_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 22
      48 1 23 1 m9abb_05a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od22_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od23_0 :
    m9abb_05a_odBoxOk 23
      ⟨48, 49, 2, 24, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_1 :
    m9abb_05a_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_2 :
    m9abb_05a_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_3 :
    m9abb_05a_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_4 :
    m9abb_05a_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_5 :
    m9abb_05a_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_6 :
    m9abb_05a_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_7 :
    m9abb_05a_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_8 :
    m9abb_05a_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_9 :
    m9abb_05a_odBoxOk 23
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_10 :
    m9abb_05a_odBoxOk 23
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_11 :
    m9abb_05a_odBoxOk 23
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_12 :
    m9abb_05a_odBoxOk 23
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_13 :
    m9abb_05a_odBoxOk 23
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_14 :
    m9abb_05a_odBoxOk 23
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_15 :
    m9abb_05a_odBoxOk 23
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_16 :
    m9abb_05a_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_17 :
    m9abb_05a_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_18 :
    m9abb_05a_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_19 :
    m9abb_05a_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_20 :
    m9abb_05a_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_21 :
    m9abb_05a_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_22 :
    m9abb_05a_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_23 :
    m9abb_05a_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_24 :
    m9abb_05a_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_25 :
    m9abb_05a_odBoxOk 23
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_26 :
    m9abb_05a_odBoxOk 23
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_27 :
    m9abb_05a_odBoxOk 23
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_28 :
    m9abb_05a_odBoxOk 23
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od23_29 :
    m9abb_05a_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 23
      48 1 24 1 m9abb_05a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od23_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od24_0 :
    m9abb_05a_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_1 :
    m9abb_05a_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_2 :
    m9abb_05a_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_3 :
    m9abb_05a_odBoxOk 24
      ⟨53, 55, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_4 :
    m9abb_05a_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_5 :
    m9abb_05a_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_6 :
    m9abb_05a_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_7 :
    m9abb_05a_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_8 :
    m9abb_05a_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_9 :
    m9abb_05a_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_10 :
    m9abb_05a_odBoxOk 24
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_11 :
    m9abb_05a_odBoxOk 24
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_12 :
    m9abb_05a_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_13 :
    m9abb_05a_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_14 :
    m9abb_05a_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_15 :
    m9abb_05a_odBoxOk 24
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od24_16 :
    m9abb_05a_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 24
      48 1 25 1 m9abb_05a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od24_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od25_0 :
    m9abb_05a_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_1 :
    m9abb_05a_odBoxOk 25
      ⟨106, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_2 :
    m9abb_05a_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_3 :
    m9abb_05a_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_4 :
    m9abb_05a_odBoxOk 25
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_5 :
    m9abb_05a_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_6 :
    m9abb_05a_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_7 :
    m9abb_05a_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_8 :
    m9abb_05a_odBoxOk 25
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_9 :
    m9abb_05a_odBoxOk 25
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_10 :
    m9abb_05a_odBoxOk 25
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_11 :
    m9abb_05a_odBoxOk 25
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_12 :
    m9abb_05a_odBoxOk 25
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_13 :
    m9abb_05a_odBoxOk 25
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_14 :
    m9abb_05a_odBoxOk 25
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_15 :
    m9abb_05a_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_16 :
    m9abb_05a_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_17 :
    m9abb_05a_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_18 :
    m9abb_05a_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_19 :
    m9abb_05a_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_20 :
    m9abb_05a_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_21 :
    m9abb_05a_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_22 :
    m9abb_05a_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_23 :
    m9abb_05a_odBoxOk 25
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_24 :
    m9abb_05a_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_25 :
    m9abb_05a_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od25_26 :
    m9abb_05a_odBoxOk 25
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 25
      48 1 26 1 m9abb_05a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od25_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od26_0 :
    m9abb_05a_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_1 :
    m9abb_05a_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_2 :
    m9abb_05a_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_3 :
    m9abb_05a_odBoxOk 26
      ⟨57, 59, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_4 :
    m9abb_05a_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_5 :
    m9abb_05a_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_6 :
    m9abb_05a_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_7 :
    m9abb_05a_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_8 :
    m9abb_05a_odBoxOk 26
      ⟨67, 71, 2, 15, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_9 :
    m9abb_05a_odBoxOk 26
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_10 :
    m9abb_05a_odBoxOk 26
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_11 :
    m9abb_05a_odBoxOk 26
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_12 :
    m9abb_05a_odBoxOk 26
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_13 :
    m9abb_05a_odBoxOk 26
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od26_14 :
    m9abb_05a_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 26
      48 1 27 1 m9abb_05a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od26_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od27_0 :
    m9abb_05a_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_1 :
    m9abb_05a_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_2 :
    m9abb_05a_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_3 :
    m9abb_05a_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_4 :
    m9abb_05a_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_5 :
    m9abb_05a_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_6 :
    m9abb_05a_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_7 :
    m9abb_05a_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_8 :
    m9abb_05a_odBoxOk 27
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_9 :
    m9abb_05a_odBoxOk 27
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_10 :
    m9abb_05a_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_11 :
    m9abb_05a_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_12 :
    m9abb_05a_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_13 :
    m9abb_05a_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_14 :
    m9abb_05a_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_15 :
    m9abb_05a_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_16 :
    m9abb_05a_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_17 :
    m9abb_05a_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_18 :
    m9abb_05a_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_19 :
    m9abb_05a_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_20 :
    m9abb_05a_odBoxOk 27
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_21 :
    m9abb_05a_odBoxOk 27
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_22 :
    m9abb_05a_odBoxOk 27
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_23 :
    m9abb_05a_odBoxOk 27
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od27_24 :
    m9abb_05a_odBoxOk 27
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 27
      48 1 28 1 m9abb_05a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od27_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od28_0 :
    m9abb_05a_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_1 :
    m9abb_05a_odBoxOk 28
      ⟨59, 60, 2, 19, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_2 :
    m9abb_05a_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_3 :
    m9abb_05a_odBoxOk 28
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_4 :
    m9abb_05a_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_5 :
    m9abb_05a_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_6 :
    m9abb_05a_odBoxOk 28
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_7 :
    m9abb_05a_odBoxOk 28
      ⟨69, 73, 2, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_8 :
    m9abb_05a_odBoxOk 28
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_9 :
    m9abb_05a_odBoxOk 28
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_10 :
    m9abb_05a_odBoxOk 28
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_11 :
    m9abb_05a_odBoxOk 28
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_12 :
    m9abb_05a_odBoxOk 28
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od28_13 :
    m9abb_05a_odBoxOk 28
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 28
      48 1 29 1 m9abb_05a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od28_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_05a_od29_0 :
    m9abb_05a_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_1 :
    m9abb_05a_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_2 :
    m9abb_05a_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_3 :
    m9abb_05a_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_4 :
    m9abb_05a_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_5 :
    m9abb_05a_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_6 :
    m9abb_05a_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_7 :
    m9abb_05a_odBoxOk 29
      ⟨133, 137, 4, 15, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_8 :
    m9abb_05a_odBoxOk 29
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_9 :
    m9abb_05a_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_10 :
    m9abb_05a_odBoxOk 29
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_11 :
    m9abb_05a_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_12 :
    m9abb_05a_odBoxOk 29
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_13 :
    m9abb_05a_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_14 :
    m9abb_05a_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_15 :
    m9abb_05a_odBoxOk 29
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_16 :
    m9abb_05a_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_17 :
    m9abb_05a_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_18 :
    m9abb_05a_odBoxOk 29
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_19 :
    m9abb_05a_odBoxOk 29
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_20 :
    m9abb_05a_odBoxOk 29
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05a_od29_21 :
    m9abb_05a_odBoxOk 29
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_05a_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05a_pPos m9abb_05a_pNeg m9abb_05a_pPosCol m9abb_05a_pNegCol
      8256 8264 22085 22110 16000 29
      48 1 30 1 m9abb_05a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05a_od29_21 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
