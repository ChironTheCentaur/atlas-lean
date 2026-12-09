/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00bbCore

/-!
# Mixed Odd Chunk 12 for `[0.51275,0.5135]x[1.366875,1.36875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..19]` for `m7bbhab_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00bb_od15_0 :
    m7bbhab_00bb_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_1 :
    m7bbhab_00bb_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_2 :
    m7bbhab_00bb_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_3 :
    m7bbhab_00bb_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_4 :
    m7bbhab_00bb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_5 :
    m7bbhab_00bb_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_6 :
    m7bbhab_00bb_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_7 :
    m7bbhab_00bb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_8 :
    m7bbhab_00bb_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_9 :
    m7bbhab_00bb_odBoxOk 15
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_10 :
    m7bbhab_00bb_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_11 :
    m7bbhab_00bb_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_12 :
    m7bbhab_00bb_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_13 :
    m7bbhab_00bb_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_14 :
    m7bbhab_00bb_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_15 :
    m7bbhab_00bb_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_16 :
    m7bbhab_00bb_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_17 :
    m7bbhab_00bb_odBoxOk 15
      ⟨89, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_18 :
    m7bbhab_00bb_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_19 :
    m7bbhab_00bb_odBoxOk 15
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_20 :
    m7bbhab_00bb_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_21 :
    m7bbhab_00bb_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_22 :
    m7bbhab_00bb_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_23 :
    m7bbhab_00bb_odBoxOk 15
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_24 :
    m7bbhab_00bb_odBoxOk 15
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_25 :
    m7bbhab_00bb_odBoxOk 15
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_26 :
    m7bbhab_00bb_odBoxOk 15
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_27 :
    m7bbhab_00bb_odBoxOk 15
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_28 :
    m7bbhab_00bb_odBoxOk 15
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_29 :
    m7bbhab_00bb_odBoxOk 15
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_30 :
    m7bbhab_00bb_odBoxOk 15
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_31 :
    m7bbhab_00bb_odBoxOk 15
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_32 :
    m7bbhab_00bb_odBoxOk 15
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od15_33 :
    m7bbhab_00bb_odBoxOk 15
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00bb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 15
      48 1 16 1 m7bbhab_00bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od15_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00bb_od16_0 :
    m7bbhab_00bb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_1 :
    m7bbhab_00bb_odBoxOk 16
      ⟨69, 71, 4, 31, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_2 :
    m7bbhab_00bb_odBoxOk 16
      ⟨71, 73, 4, 31, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_3 :
    m7bbhab_00bb_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_4 :
    m7bbhab_00bb_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_5 :
    m7bbhab_00bb_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_6 :
    m7bbhab_00bb_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_7 :
    m7bbhab_00bb_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_8 :
    m7bbhab_00bb_odBoxOk 16
      ⟨83, 87, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_9 :
    m7bbhab_00bb_odBoxOk 16
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_10 :
    m7bbhab_00bb_odBoxOk 16
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_11 :
    m7bbhab_00bb_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_12 :
    m7bbhab_00bb_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_13 :
    m7bbhab_00bb_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_14 :
    m7bbhab_00bb_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_15 :
    m7bbhab_00bb_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_16 :
    m7bbhab_00bb_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_17 :
    m7bbhab_00bb_odBoxOk 16
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_18 :
    m7bbhab_00bb_odBoxOk 16
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_19 :
    m7bbhab_00bb_odBoxOk 16
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_20 :
    m7bbhab_00bb_odBoxOk 16
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_21 :
    m7bbhab_00bb_odBoxOk 16
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_22 :
    m7bbhab_00bb_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_23 :
    m7bbhab_00bb_odBoxOk 16
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_24 :
    m7bbhab_00bb_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od16_25 :
    m7bbhab_00bb_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00bb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 16
      48 1 17 1 m7bbhab_00bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od16_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00bb_od17_0 :
    m7bbhab_00bb_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_1 :
    m7bbhab_00bb_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_2 :
    m7bbhab_00bb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_3 :
    m7bbhab_00bb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_4 :
    m7bbhab_00bb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_5 :
    m7bbhab_00bb_odBoxOk 17
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_6 :
    m7bbhab_00bb_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_7 :
    m7bbhab_00bb_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_8 :
    m7bbhab_00bb_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_9 :
    m7bbhab_00bb_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_10 :
    m7bbhab_00bb_odBoxOk 17
      ⟨87, 89, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_11 :
    m7bbhab_00bb_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_12 :
    m7bbhab_00bb_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_13 :
    m7bbhab_00bb_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_14 :
    m7bbhab_00bb_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_15 :
    m7bbhab_00bb_odBoxOk 17
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_16 :
    m7bbhab_00bb_odBoxOk 17
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_17 :
    m7bbhab_00bb_odBoxOk 17
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_18 :
    m7bbhab_00bb_odBoxOk 17
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_19 :
    m7bbhab_00bb_odBoxOk 17
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_20 :
    m7bbhab_00bb_odBoxOk 17
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_21 :
    m7bbhab_00bb_odBoxOk 17
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_22 :
    m7bbhab_00bb_odBoxOk 17
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_23 :
    m7bbhab_00bb_odBoxOk 17
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_24 :
    m7bbhab_00bb_odBoxOk 17
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_25 :
    m7bbhab_00bb_odBoxOk 17
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_26 :
    m7bbhab_00bb_odBoxOk 17
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_27 :
    m7bbhab_00bb_odBoxOk 17
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_28 :
    m7bbhab_00bb_odBoxOk 17
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_29 :
    m7bbhab_00bb_odBoxOk 17
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od17_30 :
    m7bbhab_00bb_odBoxOk 17
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00bb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 17
      48 1 18 1 m7bbhab_00bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od17_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00bb_od18_0 :
    m7bbhab_00bb_odBoxOk 18
      ⟨38, 39, 2, 29, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_1 :
    m7bbhab_00bb_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_2 :
    m7bbhab_00bb_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_3 :
    m7bbhab_00bb_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_4 :
    m7bbhab_00bb_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_5 :
    m7bbhab_00bb_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_6 :
    m7bbhab_00bb_odBoxOk 18
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_7 :
    m7bbhab_00bb_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_8 :
    m7bbhab_00bb_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_9 :
    m7bbhab_00bb_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_10 :
    m7bbhab_00bb_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_11 :
    m7bbhab_00bb_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_12 :
    m7bbhab_00bb_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_13 :
    m7bbhab_00bb_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_14 :
    m7bbhab_00bb_odBoxOk 18
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_15 :
    m7bbhab_00bb_odBoxOk 18
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_16 :
    m7bbhab_00bb_odBoxOk 18
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_17 :
    m7bbhab_00bb_odBoxOk 18
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_18 :
    m7bbhab_00bb_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_19 :
    m7bbhab_00bb_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_20 :
    m7bbhab_00bb_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_21 :
    m7bbhab_00bb_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od18_22 :
    m7bbhab_00bb_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00bb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 18
      48 1 19 1 m7bbhab_00bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od18_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00bb_od19_0 :
    m7bbhab_00bb_odBoxOk 19
      ⟨40, 41, 2, 28, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_1 :
    m7bbhab_00bb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_2 :
    m7bbhab_00bb_odBoxOk 19
      ⟨83, 85, 4, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_3 :
    m7bbhab_00bb_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_4 :
    m7bbhab_00bb_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_5 :
    m7bbhab_00bb_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_6 :
    m7bbhab_00bb_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_7 :
    m7bbhab_00bb_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_8 :
    m7bbhab_00bb_odBoxOk 19
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_9 :
    m7bbhab_00bb_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_10 :
    m7bbhab_00bb_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_11 :
    m7bbhab_00bb_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_12 :
    m7bbhab_00bb_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_13 :
    m7bbhab_00bb_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_14 :
    m7bbhab_00bb_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_15 :
    m7bbhab_00bb_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_16 :
    m7bbhab_00bb_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_17 :
    m7bbhab_00bb_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_18 :
    m7bbhab_00bb_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_19 :
    m7bbhab_00bb_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_20 :
    m7bbhab_00bb_odBoxOk 19
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_21 :
    m7bbhab_00bb_odBoxOk 19
      ⟨137, 145, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_22 :
    m7bbhab_00bb_odBoxOk 19
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_23 :
    m7bbhab_00bb_odBoxOk 19
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_24 :
    m7bbhab_00bb_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_25 :
    m7bbhab_00bb_odBoxOk 19
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_26 :
    m7bbhab_00bb_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od19_27 :
    m7bbhab_00bb_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00bb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 19
      48 1 20 1 m7bbhab_00bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od19_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
