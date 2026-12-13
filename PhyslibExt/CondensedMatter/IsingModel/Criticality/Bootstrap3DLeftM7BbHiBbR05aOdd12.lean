/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05aCore

/-!
# Mixed Odd Chunk 12 for `[0.51425,0.514625]x[1.375781,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..20]` for `m7hbbr_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_05a_od15_0 :
    m7hbbr_05a_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_1 :
    m7hbbr_05a_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_2 :
    m7hbbr_05a_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_3 :
    m7hbbr_05a_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_4 :
    m7hbbr_05a_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_5 :
    m7hbbr_05a_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_6 :
    m7hbbr_05a_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_7 :
    m7hbbr_05a_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_8 :
    m7hbbr_05a_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_9 :
    m7hbbr_05a_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_10 :
    m7hbbr_05a_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_11 :
    m7hbbr_05a_odBoxOk 15
      ⟨75, 77, 4, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_12 :
    m7hbbr_05a_odBoxOk 15
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_13 :
    m7hbbr_05a_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_14 :
    m7hbbr_05a_odBoxOk 15
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_15 :
    m7hbbr_05a_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_16 :
    m7hbbr_05a_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_17 :
    m7hbbr_05a_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_18 :
    m7hbbr_05a_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_19 :
    m7hbbr_05a_odBoxOk 15
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_20 :
    m7hbbr_05a_odBoxOk 15
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_21 :
    m7hbbr_05a_odBoxOk 15
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_22 :
    m7hbbr_05a_odBoxOk 15
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_23 :
    m7hbbr_05a_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_24 :
    m7hbbr_05a_odBoxOk 15
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_25 :
    m7hbbr_05a_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_26 :
    m7hbbr_05a_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_27 :
    m7hbbr_05a_odBoxOk 15
      ⟨123, 131, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_28 :
    m7hbbr_05a_odBoxOk 15
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_29 :
    m7hbbr_05a_odBoxOk 15
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_30 :
    m7hbbr_05a_odBoxOk 15
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_31 :
    m7hbbr_05a_odBoxOk 15
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_32 :
    m7hbbr_05a_odBoxOk 15
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_33 :
    m7hbbr_05a_odBoxOk 15
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od15_34 :
    m7hbbr_05a_odBoxOk 15
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_05a_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05a_pPos m7hbbr_05a_pNeg m7hbbr_05a_pPosCol m7hbbr_05a_pNegCol
      16456 16468 44025 44070 32000 15
      48 1 16 1 m7hbbr_05a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od15_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_05a_od16_0 :
    m7hbbr_05a_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_1 :
    m7hbbr_05a_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_2 :
    m7hbbr_05a_odBoxOk 16
      ⟨70, 71, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_3 :
    m7hbbr_05a_odBoxOk 16
      ⟨71, 73, 4, 31, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_4 :
    m7hbbr_05a_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_5 :
    m7hbbr_05a_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_6 :
    m7hbbr_05a_odBoxOk 16
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_7 :
    m7hbbr_05a_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_8 :
    m7hbbr_05a_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_9 :
    m7hbbr_05a_odBoxOk 16
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_10 :
    m7hbbr_05a_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_11 :
    m7hbbr_05a_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_12 :
    m7hbbr_05a_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_13 :
    m7hbbr_05a_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_14 :
    m7hbbr_05a_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_15 :
    m7hbbr_05a_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_16 :
    m7hbbr_05a_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_17 :
    m7hbbr_05a_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_18 :
    m7hbbr_05a_odBoxOk 16
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_19 :
    m7hbbr_05a_odBoxOk 16
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_20 :
    m7hbbr_05a_odBoxOk 16
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_21 :
    m7hbbr_05a_odBoxOk 16
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_22 :
    m7hbbr_05a_odBoxOk 16
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_23 :
    m7hbbr_05a_odBoxOk 16
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_24 :
    m7hbbr_05a_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_25 :
    m7hbbr_05a_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_26 :
    m7hbbr_05a_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_27 :
    m7hbbr_05a_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_28 :
    m7hbbr_05a_odBoxOk 16
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_29 :
    m7hbbr_05a_odBoxOk 16
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_30 :
    m7hbbr_05a_odBoxOk 16
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_31 :
    m7hbbr_05a_odBoxOk 16
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_32 :
    m7hbbr_05a_odBoxOk 16
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_33 :
    m7hbbr_05a_odBoxOk 16
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_34 :
    m7hbbr_05a_odBoxOk 16
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_35 :
    m7hbbr_05a_odBoxOk 16
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_36 :
    m7hbbr_05a_odBoxOk 16
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_37 :
    m7hbbr_05a_odBoxOk 16
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od16_38 :
    m7hbbr_05a_odBoxOk 16
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_05a_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05a_pPos m7hbbr_05a_pNeg m7hbbr_05a_pPosCol m7hbbr_05a_pNegCol
      16456 16468 44025 44070 32000 16
      48 1 17 1 m7hbbr_05a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od16_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_05a_od17_0 :
    m7hbbr_05a_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_1 :
    m7hbbr_05a_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_2 :
    m7hbbr_05a_odBoxOk 17
      ⟨75, 76, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_3 :
    m7hbbr_05a_odBoxOk 17
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_4 :
    m7hbbr_05a_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_5 :
    m7hbbr_05a_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_6 :
    m7hbbr_05a_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_7 :
    m7hbbr_05a_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_8 :
    m7hbbr_05a_odBoxOk 17
      ⟨43, 44, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_9 :
    m7hbbr_05a_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_10 :
    m7hbbr_05a_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_11 :
    m7hbbr_05a_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_12 :
    m7hbbr_05a_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_13 :
    m7hbbr_05a_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_14 :
    m7hbbr_05a_odBoxOk 17
      ⟨49, 51, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_15 :
    m7hbbr_05a_odBoxOk 17
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_16 :
    m7hbbr_05a_odBoxOk 17
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_17 :
    m7hbbr_05a_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_18 :
    m7hbbr_05a_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_19 :
    m7hbbr_05a_odBoxOk 17
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_20 :
    m7hbbr_05a_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_21 :
    m7hbbr_05a_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_22 :
    m7hbbr_05a_odBoxOk 17
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_23 :
    m7hbbr_05a_odBoxOk 17
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_24 :
    m7hbbr_05a_odBoxOk 17
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_25 :
    m7hbbr_05a_odBoxOk 17
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_26 :
    m7hbbr_05a_odBoxOk 17
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_27 :
    m7hbbr_05a_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_28 :
    m7hbbr_05a_odBoxOk 17
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od17_29 :
    m7hbbr_05a_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_05a_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05a_pPos m7hbbr_05a_pNeg m7hbbr_05a_pPosCol m7hbbr_05a_pNegCol
      16456 16468 44025 44070 32000 17
      48 1 18 1 m7hbbr_05a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od17_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_05a_od18_0 :
    m7hbbr_05a_odBoxOk 18
      ⟨38, 39, 2, 29, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_1 :
    m7hbbr_05a_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_2 :
    m7hbbr_05a_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_3 :
    m7hbbr_05a_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_4 :
    m7hbbr_05a_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_5 :
    m7hbbr_05a_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_6 :
    m7hbbr_05a_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_7 :
    m7hbbr_05a_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_8 :
    m7hbbr_05a_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_9 :
    m7hbbr_05a_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_10 :
    m7hbbr_05a_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_11 :
    m7hbbr_05a_odBoxOk 18
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_12 :
    m7hbbr_05a_odBoxOk 18
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_13 :
    m7hbbr_05a_odBoxOk 18
      ⟨101, 105, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_14 :
    m7hbbr_05a_odBoxOk 18
      ⟨105, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_15 :
    m7hbbr_05a_odBoxOk 18
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_16 :
    m7hbbr_05a_odBoxOk 18
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_17 :
    m7hbbr_05a_odBoxOk 18
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_18 :
    m7hbbr_05a_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_19 :
    m7hbbr_05a_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_20 :
    m7hbbr_05a_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_21 :
    m7hbbr_05a_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_22 :
    m7hbbr_05a_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_23 :
    m7hbbr_05a_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_24 :
    m7hbbr_05a_odBoxOk 18
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_25 :
    m7hbbr_05a_odBoxOk 18
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_26 :
    m7hbbr_05a_odBoxOk 18
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_27 :
    m7hbbr_05a_odBoxOk 18
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_28 :
    m7hbbr_05a_odBoxOk 18
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_29 :
    m7hbbr_05a_odBoxOk 18
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_30 :
    m7hbbr_05a_odBoxOk 18
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_31 :
    m7hbbr_05a_odBoxOk 18
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_32 :
    m7hbbr_05a_odBoxOk 18
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od18_33 :
    m7hbbr_05a_odBoxOk 18
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_05a_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05a_pPos m7hbbr_05a_pNeg m7hbbr_05a_pPosCol m7hbbr_05a_pNegCol
      16456 16468 44025 44070 32000 18
      48 1 19 1 m7hbbr_05a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od18_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_05a_od19_0 :
    m7hbbr_05a_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_1 :
    m7hbbr_05a_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_2 :
    m7hbbr_05a_odBoxOk 19
      ⟨83, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_3 :
    m7hbbr_05a_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_4 :
    m7hbbr_05a_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_5 :
    m7hbbr_05a_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_6 :
    m7hbbr_05a_odBoxOk 19
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_7 :
    m7hbbr_05a_odBoxOk 19
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_8 :
    m7hbbr_05a_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_9 :
    m7hbbr_05a_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_10 :
    m7hbbr_05a_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_11 :
    m7hbbr_05a_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_12 :
    m7hbbr_05a_odBoxOk 19
      ⟨103, 107, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_13 :
    m7hbbr_05a_odBoxOk 19
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_14 :
    m7hbbr_05a_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_15 :
    m7hbbr_05a_odBoxOk 19
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_16 :
    m7hbbr_05a_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_17 :
    m7hbbr_05a_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_18 :
    m7hbbr_05a_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_19 :
    m7hbbr_05a_odBoxOk 19
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_20 :
    m7hbbr_05a_odBoxOk 19
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_21 :
    m7hbbr_05a_odBoxOk 19
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_22 :
    m7hbbr_05a_odBoxOk 19
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_23 :
    m7hbbr_05a_odBoxOk 19
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_24 :
    m7hbbr_05a_odBoxOk 19
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_25 :
    m7hbbr_05a_odBoxOk 19
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od19_26 :
    m7hbbr_05a_odBoxOk 19
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_05a_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05a_pPos m7hbbr_05a_pNeg m7hbbr_05a_pPosCol m7hbbr_05a_pNegCol
      16456 16468 44025 44070 32000 19
      48 1 20 1 m7hbbr_05a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od19_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_05a_od20_0 :
    m7hbbr_05a_odBoxOk 20
      ⟨42, 43, 2, 27, 12, 3, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_1 :
    m7hbbr_05a_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_2 :
    m7hbbr_05a_odBoxOk 20
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_3 :
    m7hbbr_05a_odBoxOk 20
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_4 :
    m7hbbr_05a_odBoxOk 20
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_5 :
    m7hbbr_05a_odBoxOk 20
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_6 :
    m7hbbr_05a_odBoxOk 20
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_7 :
    m7hbbr_05a_odBoxOk 20
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_8 :
    m7hbbr_05a_odBoxOk 20
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_9 :
    m7hbbr_05a_odBoxOk 20
      ⟨51, 53, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_10 :
    m7hbbr_05a_odBoxOk 20
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_11 :
    m7hbbr_05a_odBoxOk 20
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_12 :
    m7hbbr_05a_odBoxOk 20
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_13 :
    m7hbbr_05a_odBoxOk 20
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_14 :
    m7hbbr_05a_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_15 :
    m7hbbr_05a_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_16 :
    m7hbbr_05a_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_17 :
    m7hbbr_05a_odBoxOk 20
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_18 :
    m7hbbr_05a_odBoxOk 20
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_19 :
    m7hbbr_05a_odBoxOk 20
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_20 :
    m7hbbr_05a_odBoxOk 20
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_21 :
    m7hbbr_05a_odBoxOk 20
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_22 :
    m7hbbr_05a_odBoxOk 20
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_23 :
    m7hbbr_05a_odBoxOk 20
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_24 :
    m7hbbr_05a_odBoxOk 20
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_25 :
    m7hbbr_05a_odBoxOk 20
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_26 :
    m7hbbr_05a_odBoxOk 20
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_27 :
    m7hbbr_05a_odBoxOk 20
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_28 :
    m7hbbr_05a_odBoxOk 20
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05a_od20_29 :
    m7hbbr_05a_odBoxOk 20
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_05a_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05a_pPos m7hbbr_05a_pNeg m7hbbr_05a_pPosCol m7hbbr_05a_pNegCol
      16456 16468 44025 44070 32000 20
      48 1 21 1 m7hbbr_05a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05a_od20_29 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
