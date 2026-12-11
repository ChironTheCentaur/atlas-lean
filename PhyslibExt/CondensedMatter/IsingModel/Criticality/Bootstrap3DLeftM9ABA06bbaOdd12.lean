/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA06bbaCore

/-!
# Mixed Odd Chunk 12 for `[0.5165,0.51675]x[1.376406,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..20]` for `m9aba_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_06bba_od15_0 :
    m9aba_06bba_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_1 :
    m9aba_06bba_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_2 :
    m9aba_06bba_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_3 :
    m9aba_06bba_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_4 :
    m9aba_06bba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_5 :
    m9aba_06bba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_6 :
    m9aba_06bba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_7 :
    m9aba_06bba_odBoxOk 15
      ⟨71, 72, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_8 :
    m9aba_06bba_odBoxOk 15
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_9 :
    m9aba_06bba_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_10 :
    m9aba_06bba_odBoxOk 15
      ⟨37, 38, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_11 :
    m9aba_06bba_odBoxOk 15
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_12 :
    m9aba_06bba_odBoxOk 15
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_13 :
    m9aba_06bba_odBoxOk 15
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_14 :
    m9aba_06bba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_15 :
    m9aba_06bba_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_16 :
    m9aba_06bba_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_17 :
    m9aba_06bba_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_18 :
    m9aba_06bba_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_19 :
    m9aba_06bba_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_20 :
    m9aba_06bba_odBoxOk 15
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_21 :
    m9aba_06bba_odBoxOk 15
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_22 :
    m9aba_06bba_odBoxOk 15
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_23 :
    m9aba_06bba_odBoxOk 15
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_24 :
    m9aba_06bba_odBoxOk 15
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_25 :
    m9aba_06bba_odBoxOk 15
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_26 :
    m9aba_06bba_odBoxOk 15
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_27 :
    m9aba_06bba_odBoxOk 15
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_28 :
    m9aba_06bba_odBoxOk 15
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_29 :
    m9aba_06bba_odBoxOk 15
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_30 :
    m9aba_06bba_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_31 :
    m9aba_06bba_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_32 :
    m9aba_06bba_odBoxOk 15
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_33 :
    m9aba_06bba_odBoxOk 15
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_34 :
    m9aba_06bba_odBoxOk 15
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_35 :
    m9aba_06bba_odBoxOk 15
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_36 :
    m9aba_06bba_odBoxOk 15
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_37 :
    m9aba_06bba_odBoxOk 15
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_38 :
    m9aba_06bba_odBoxOk 15
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_39 :
    m9aba_06bba_odBoxOk 15
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_40 :
    m9aba_06bba_odBoxOk 15
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_41 :
    m9aba_06bba_odBoxOk 15
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_42 :
    m9aba_06bba_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od15_43 :
    m9aba_06bba_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 15
      48 1 16 1 m9aba_06bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od15_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od16_0 :
    m9aba_06bba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_1 :
    m9aba_06bba_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_2 :
    m9aba_06bba_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_3 :
    m9aba_06bba_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_4 :
    m9aba_06bba_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_5 :
    m9aba_06bba_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_6 :
    m9aba_06bba_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_7 :
    m9aba_06bba_odBoxOk 16
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_8 :
    m9aba_06bba_odBoxOk 16
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_9 :
    m9aba_06bba_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_10 :
    m9aba_06bba_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_11 :
    m9aba_06bba_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_12 :
    m9aba_06bba_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_13 :
    m9aba_06bba_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_14 :
    m9aba_06bba_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_15 :
    m9aba_06bba_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_16 :
    m9aba_06bba_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_17 :
    m9aba_06bba_odBoxOk 16
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_18 :
    m9aba_06bba_odBoxOk 16
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_19 :
    m9aba_06bba_odBoxOk 16
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_20 :
    m9aba_06bba_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_21 :
    m9aba_06bba_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_22 :
    m9aba_06bba_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_23 :
    m9aba_06bba_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_24 :
    m9aba_06bba_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_25 :
    m9aba_06bba_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_26 :
    m9aba_06bba_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_27 :
    m9aba_06bba_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_28 :
    m9aba_06bba_odBoxOk 16
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_29 :
    m9aba_06bba_odBoxOk 16
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_30 :
    m9aba_06bba_odBoxOk 16
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_31 :
    m9aba_06bba_odBoxOk 16
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_32 :
    m9aba_06bba_odBoxOk 16
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_33 :
    m9aba_06bba_odBoxOk 16
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_34 :
    m9aba_06bba_odBoxOk 16
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_35 :
    m9aba_06bba_odBoxOk 16
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_36 :
    m9aba_06bba_odBoxOk 16
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od16_37 :
    m9aba_06bba_odBoxOk 16
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 16
      48 1 17 1 m9aba_06bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od16_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od17_0 :
    m9aba_06bba_odBoxOk 17
      ⟨72, 73, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_1 :
    m9aba_06bba_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_2 :
    m9aba_06bba_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_3 :
    m9aba_06bba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_4 :
    m9aba_06bba_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_5 :
    m9aba_06bba_odBoxOk 17
      ⟨77, 78, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_6 :
    m9aba_06bba_odBoxOk 17
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_7 :
    m9aba_06bba_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_8 :
    m9aba_06bba_odBoxOk 17
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_9 :
    m9aba_06bba_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_10 :
    m9aba_06bba_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_11 :
    m9aba_06bba_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_12 :
    m9aba_06bba_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_13 :
    m9aba_06bba_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_14 :
    m9aba_06bba_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_15 :
    m9aba_06bba_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_16 :
    m9aba_06bba_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_17 :
    m9aba_06bba_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_18 :
    m9aba_06bba_odBoxOk 17
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_19 :
    m9aba_06bba_odBoxOk 17
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_20 :
    m9aba_06bba_odBoxOk 17
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_21 :
    m9aba_06bba_odBoxOk 17
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_22 :
    m9aba_06bba_odBoxOk 17
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_23 :
    m9aba_06bba_odBoxOk 17
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_24 :
    m9aba_06bba_odBoxOk 17
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_25 :
    m9aba_06bba_odBoxOk 17
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_26 :
    m9aba_06bba_odBoxOk 17
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_27 :
    m9aba_06bba_odBoxOk 17
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_28 :
    m9aba_06bba_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_29 :
    m9aba_06bba_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_30 :
    m9aba_06bba_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_31 :
    m9aba_06bba_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_32 :
    m9aba_06bba_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_33 :
    m9aba_06bba_odBoxOk 17
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_34 :
    m9aba_06bba_odBoxOk 17
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_35 :
    m9aba_06bba_odBoxOk 17
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_36 :
    m9aba_06bba_odBoxOk 17
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_37 :
    m9aba_06bba_odBoxOk 17
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_38 :
    m9aba_06bba_odBoxOk 17
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_39 :
    m9aba_06bba_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od17_40 :
    m9aba_06bba_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 17
      48 1 18 1 m9aba_06bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od17_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od18_0 :
    m9aba_06bba_odBoxOk 18
      ⟨76, 77, 4, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_1 :
    m9aba_06bba_odBoxOk 18
      ⟨77, 78, 4, 29, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_2 :
    m9aba_06bba_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_3 :
    m9aba_06bba_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_4 :
    m9aba_06bba_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_5 :
    m9aba_06bba_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_6 :
    m9aba_06bba_odBoxOk 18
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_7 :
    m9aba_06bba_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_8 :
    m9aba_06bba_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_9 :
    m9aba_06bba_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_10 :
    m9aba_06bba_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_11 :
    m9aba_06bba_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_12 :
    m9aba_06bba_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_13 :
    m9aba_06bba_odBoxOk 18
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_14 :
    m9aba_06bba_odBoxOk 18
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_15 :
    m9aba_06bba_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_16 :
    m9aba_06bba_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_17 :
    m9aba_06bba_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_18 :
    m9aba_06bba_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_19 :
    m9aba_06bba_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_20 :
    m9aba_06bba_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_21 :
    m9aba_06bba_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_22 :
    m9aba_06bba_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_23 :
    m9aba_06bba_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_24 :
    m9aba_06bba_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_25 :
    m9aba_06bba_odBoxOk 18
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_26 :
    m9aba_06bba_odBoxOk 18
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_27 :
    m9aba_06bba_odBoxOk 18
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_28 :
    m9aba_06bba_odBoxOk 18
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_29 :
    m9aba_06bba_odBoxOk 18
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_30 :
    m9aba_06bba_odBoxOk 18
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_31 :
    m9aba_06bba_odBoxOk 18
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od18_32 :
    m9aba_06bba_odBoxOk 18
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 18
      48 1 19 1 m9aba_06bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od18_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od19_0 :
    m9aba_06bba_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_1 :
    m9aba_06bba_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_2 :
    m9aba_06bba_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_3 :
    m9aba_06bba_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_4 :
    m9aba_06bba_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_5 :
    m9aba_06bba_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_6 :
    m9aba_06bba_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_7 :
    m9aba_06bba_odBoxOk 19
      ⟨89, 91, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_8 :
    m9aba_06bba_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_9 :
    m9aba_06bba_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_10 :
    m9aba_06bba_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_11 :
    m9aba_06bba_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_12 :
    m9aba_06bba_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_13 :
    m9aba_06bba_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_14 :
    m9aba_06bba_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_15 :
    m9aba_06bba_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_16 :
    m9aba_06bba_odBoxOk 19
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_17 :
    m9aba_06bba_odBoxOk 19
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_18 :
    m9aba_06bba_odBoxOk 19
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_19 :
    m9aba_06bba_odBoxOk 19
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_20 :
    m9aba_06bba_odBoxOk 19
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_21 :
    m9aba_06bba_odBoxOk 19
      ⟨117, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_22 :
    m9aba_06bba_odBoxOk 19
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_23 :
    m9aba_06bba_odBoxOk 19
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_24 :
    m9aba_06bba_odBoxOk 19
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_25 :
    m9aba_06bba_odBoxOk 19
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_26 :
    m9aba_06bba_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_27 :
    m9aba_06bba_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_28 :
    m9aba_06bba_odBoxOk 19
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_29 :
    m9aba_06bba_odBoxOk 19
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_30 :
    m9aba_06bba_odBoxOk 19
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_31 :
    m9aba_06bba_odBoxOk 19
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_32 :
    m9aba_06bba_odBoxOk 19
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_33 :
    m9aba_06bba_odBoxOk 19
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_34 :
    m9aba_06bba_odBoxOk 19
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_35 :
    m9aba_06bba_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od19_36 :
    m9aba_06bba_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 19
      48 1 20 1 m9aba_06bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od19_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aba_06bba_od20_0 :
    m9aba_06bba_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_1 :
    m9aba_06bba_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_2 :
    m9aba_06bba_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_3 :
    m9aba_06bba_odBoxOk 20
      ⟨87, 89, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_4 :
    m9aba_06bba_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_5 :
    m9aba_06bba_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_6 :
    m9aba_06bba_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_7 :
    m9aba_06bba_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_8 :
    m9aba_06bba_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_9 :
    m9aba_06bba_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_10 :
    m9aba_06bba_odBoxOk 20
      ⟨101, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_11 :
    m9aba_06bba_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_12 :
    m9aba_06bba_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_13 :
    m9aba_06bba_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_14 :
    m9aba_06bba_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_15 :
    m9aba_06bba_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_16 :
    m9aba_06bba_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_17 :
    m9aba_06bba_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_18 :
    m9aba_06bba_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_19 :
    m9aba_06bba_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_20 :
    m9aba_06bba_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_21 :
    m9aba_06bba_odBoxOk 20
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_22 :
    m9aba_06bba_odBoxOk 20
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_23 :
    m9aba_06bba_odBoxOk 20
      ⟨153, 161, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_24 :
    m9aba_06bba_odBoxOk 20
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_25 :
    m9aba_06bba_odBoxOk 20
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_26 :
    m9aba_06bba_odBoxOk 20
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_06bba_od20_27 :
    m9aba_06bba_odBoxOk 20
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aba_06bba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_06bba_pPos m9aba_06bba_pNeg m9aba_06bba_pPosCol m9aba_06bba_pNegCol
      16528 16536 44045 44070 32000 20
      48 1 21 1 m9aba_06bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_06bba_od20_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
