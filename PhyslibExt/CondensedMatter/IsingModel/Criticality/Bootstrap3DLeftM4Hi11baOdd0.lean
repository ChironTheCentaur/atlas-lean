/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Odd Chunk 0 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..1]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_od0_0 :
    m4hi_11ba_odBoxOk 0
      ⟨12, 13, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_1 :
    m4hi_11ba_odBoxOk 0
      ⟨13, 14, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_2 :
    m4hi_11ba_odBoxOk 0
      ⟨14, 15, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_3 :
    m4hi_11ba_odBoxOk 0
      ⟨15, 16, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_4 :
    m4hi_11ba_odBoxOk 0
      ⟨16, 17, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_5 :
    m4hi_11ba_odBoxOk 0
      ⟨17, 18, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_6 :
    m4hi_11ba_odBoxOk 0
      ⟨18, 19, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_7 :
    m4hi_11ba_odBoxOk 0
      ⟨19, 20, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_8 :
    m4hi_11ba_odBoxOk 0
      ⟨20, 21, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_9 :
    m4hi_11ba_odBoxOk 0
      ⟨21, 22, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_10 :
    m4hi_11ba_odBoxOk 0
      ⟨22, 23, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_11 :
    m4hi_11ba_odBoxOk 0
      ⟨23, 24, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_12 :
    m4hi_11ba_odBoxOk 0
      ⟨24, 25, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_13 :
    m4hi_11ba_odBoxOk 0
      ⟨25, 26, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_14 :
    m4hi_11ba_odBoxOk 0
      ⟨26, 27, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_15 :
    m4hi_11ba_odBoxOk 0
      ⟨27, 28, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_16 :
    m4hi_11ba_odBoxOk 0
      ⟨28, 29, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_17 :
    m4hi_11ba_odBoxOk 0
      ⟨29, 30, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_18 :
    m4hi_11ba_odBoxOk 0
      ⟨30, 31, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_19 :
    m4hi_11ba_odBoxOk 0
      ⟨31, 32, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_20 :
    m4hi_11ba_odBoxOk 0
      ⟨32, 33, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_21 :
    m4hi_11ba_odBoxOk 0
      ⟨33, 34, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_22 :
    m4hi_11ba_odBoxOk 0
      ⟨17, 18, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_23 :
    m4hi_11ba_odBoxOk 0
      ⟨18, 19, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_24 :
    m4hi_11ba_odBoxOk 0
      ⟨19, 20, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_25 :
    m4hi_11ba_odBoxOk 0
      ⟨20, 21, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_26 :
    m4hi_11ba_odBoxOk 0
      ⟨21, 22, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_27 :
    m4hi_11ba_odBoxOk 0
      ⟨22, 23, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_28 :
    m4hi_11ba_odBoxOk 0
      ⟨23, 24, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_29 :
    m4hi_11ba_odBoxOk 0
      ⟨24, 25, 2, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_30 :
    m4hi_11ba_odBoxOk 0
      ⟨25, 27, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_31 :
    m4hi_11ba_odBoxOk 0
      ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_32 :
    m4hi_11ba_odBoxOk 0
      ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_33 :
    m4hi_11ba_odBoxOk 0
      ⟨31, 33, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_34 :
    m4hi_11ba_odBoxOk 0
      ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_35 :
    m4hi_11ba_odBoxOk 0
      ⟨35, 37, 2, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_36 :
    m4hi_11ba_odBoxOk 0
      ⟨37, 39, 2, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_37 :
    m4hi_11ba_odBoxOk 0
      ⟨39, 41, 2, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_38 :
    m4hi_11ba_odBoxOk 0
      ⟨41, 43, 2, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_39 :
    m4hi_11ba_odBoxOk 0
      ⟨43, 47, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_40 :
    m4hi_11ba_odBoxOk 0
      ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_41 :
    m4hi_11ba_odBoxOk 0
      ⟨51, 55, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_42 :
    m4hi_11ba_odBoxOk 0
      ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_43 :
    m4hi_11ba_odBoxOk 0
      ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_44 :
    m4hi_11ba_odBoxOk 0
      ⟨63, 67, 2, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_45 :
    m4hi_11ba_odBoxOk 0
      ⟨67, 71, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_46 :
    m4hi_11ba_odBoxOk 0
      ⟨71, 75, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od0_47 :
    m4hi_11ba_odBoxOk 0
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11ba_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 0
      40 1 3 1 m4hi_11ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od0_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11ba_od1_0 :
    m4hi_11ba_odBoxOk 1
      ⟨16, 17, 8, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_1 :
    m4hi_11ba_odBoxOk 1
      ⟨17, 19, 8, 38, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_2 :
    m4hi_11ba_odBoxOk 1
      ⟨19, 21, 8, 38, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_3 :
    m4hi_11ba_odBoxOk 1
      ⟨21, 22, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_4 :
    m4hi_11ba_odBoxOk 1
      ⟨22, 23, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_5 :
    m4hi_11ba_odBoxOk 1
      ⟨23, 25, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_6 :
    m4hi_11ba_odBoxOk 1
      ⟨25, 27, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_7 :
    m4hi_11ba_odBoxOk 1
      ⟨27, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_8 :
    m4hi_11ba_odBoxOk 1
      ⟨29, 31, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_9 :
    m4hi_11ba_odBoxOk 1
      ⟨31, 33, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_10 :
    m4hi_11ba_odBoxOk 1
      ⟨33, 35, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_11 :
    m4hi_11ba_odBoxOk 1
      ⟨35, 37, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_12 :
    m4hi_11ba_odBoxOk 1
      ⟨37, 39, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_13 :
    m4hi_11ba_odBoxOk 1
      ⟨39, 41, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_14 :
    m4hi_11ba_odBoxOk 1
      ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_15 :
    m4hi_11ba_odBoxOk 1
      ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_16 :
    m4hi_11ba_odBoxOk 1
      ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_17 :
    m4hi_11ba_odBoxOk 1
      ⟨47, 49, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_18 :
    m4hi_11ba_odBoxOk 1
      ⟨49, 51, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_19 :
    m4hi_11ba_odBoxOk 1
      ⟨51, 55, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_20 :
    m4hi_11ba_odBoxOk 1
      ⟨55, 59, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_21 :
    m4hi_11ba_odBoxOk 1
      ⟨59, 63, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_22 :
    m4hi_11ba_odBoxOk 1
      ⟨63, 67, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_23 :
    m4hi_11ba_odBoxOk 1
      ⟨67, 71, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_24 :
    m4hi_11ba_odBoxOk 1
      ⟨71, 75, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_25 :
    m4hi_11ba_odBoxOk 1
      ⟨75, 83, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_26 :
    m4hi_11ba_odBoxOk 1
      ⟨83, 91, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_27 :
    m4hi_11ba_odBoxOk 1
      ⟨91, 99, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_28 :
    m4hi_11ba_odBoxOk 1
      ⟨99, 107, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_29 :
    m4hi_11ba_odBoxOk 1
      ⟨107, 115, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_30 :
    m4hi_11ba_odBoxOk 1
      ⟨115, 123, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_31 :
    m4hi_11ba_odBoxOk 1
      ⟨123, 139, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_32 :
    m4hi_11ba_odBoxOk 1
      ⟨139, 155, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_33 :
    m4hi_11ba_odBoxOk 1
      ⟨155, 171, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_34 :
    m4hi_11ba_odBoxOk 1
      ⟨171, 187, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_35 :
    m4hi_11ba_odBoxOk 1
      ⟨187, 203, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_36 :
    m4hi_11ba_odBoxOk 1
      ⟨203, 219, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_37 :
    m4hi_11ba_odBoxOk 1
      ⟨219, 251, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_38 :
    m4hi_11ba_odBoxOk 1
      ⟨251, 283, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_39 :
    m4hi_11ba_odBoxOk 1
      ⟨283, 315, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od1_40 :
    m4hi_11ba_odBoxOk 1
      ⟨315, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11ba_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 1
      40 1 2 1 m4hi_11ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od1_40 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
