/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A10aCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.16,1.165]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..5]` for `m5a_10a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_10a_od4_0 :
    m5a_10a_odBoxOk 4
      ⟨40, 41, 8, 35, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_1 :
    m5a_10a_odBoxOk 4
      ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_2 :
    m5a_10a_odBoxOk 4
      ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_3 :
    m5a_10a_odBoxOk 4
      ⟨43, 44, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_4 :
    m5a_10a_odBoxOk 4
      ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_5 :
    m5a_10a_odBoxOk 4
      ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_6 :
    m5a_10a_odBoxOk 4
      ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_7 :
    m5a_10a_odBoxOk 4
      ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_8 :
    m5a_10a_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_9 :
    m5a_10a_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_10 :
    m5a_10a_odBoxOk 4
      ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_11 :
    m5a_10a_odBoxOk 4
      ⟨95, 97, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_12 :
    m5a_10a_odBoxOk 4
      ⟨97, 99, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_13 :
    m5a_10a_odBoxOk 4
      ⟨99, 101, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_14 :
    m5a_10a_odBoxOk 4
      ⟨101, 103, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_15 :
    m5a_10a_odBoxOk 4
      ⟨103, 105, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_16 :
    m5a_10a_odBoxOk 4
      ⟨105, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_17 :
    m5a_10a_odBoxOk 4
      ⟨109, 113, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_18 :
    m5a_10a_odBoxOk 4
      ⟨113, 117, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_19 :
    m5a_10a_odBoxOk 4
      ⟨117, 121, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_20 :
    m5a_10a_odBoxOk 4
      ⟨121, 125, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_21 :
    m5a_10a_odBoxOk 4
      ⟨125, 129, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_22 :
    m5a_10a_odBoxOk 4
      ⟨129, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_23 :
    m5a_10a_odBoxOk 4
      ⟨137, 145, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_24 :
    m5a_10a_odBoxOk 4
      ⟨145, 153, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_25 :
    m5a_10a_odBoxOk 4
      ⟨153, 161, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_26 :
    m5a_10a_odBoxOk 4
      ⟨161, 169, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_27 :
    m5a_10a_odBoxOk 4
      ⟨169, 177, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_28 :
    m5a_10a_odBoxOk 4
      ⟨177, 185, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_29 :
    m5a_10a_odBoxOk 4
      ⟨185, 201, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_30 :
    m5a_10a_odBoxOk 4
      ⟨201, 217, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_31 :
    m5a_10a_odBoxOk 4
      ⟨217, 233, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_32 :
    m5a_10a_odBoxOk 4
      ⟨233, 249, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_33 :
    m5a_10a_odBoxOk 4
      ⟨249, 265, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_34 :
    m5a_10a_odBoxOk 4
      ⟨265, 281, 16, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_35 :
    m5a_10a_odBoxOk 4
      ⟨281, 297, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_36 :
    m5a_10a_odBoxOk 4
      ⟨297, 313, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_37 :
    m5a_10a_odBoxOk 4
      ⟨313, 345, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_38 :
    m5a_10a_odBoxOk 4
      ⟨345, 377, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_39 :
    m5a_10a_odBoxOk 4
      ⟨377, 409, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_40 :
    m5a_10a_odBoxOk 4
      ⟨409, 441, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_41 :
    m5a_10a_odBoxOk 4
      ⟨441, 473, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_42 :
    m5a_10a_odBoxOk 4
      ⟨473, 505, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_43 :
    m5a_10a_odBoxOk 4
      ⟨505, 537, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_44 :
    m5a_10a_odBoxOk 4
      ⟨537, 569, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_45 :
    m5a_10a_odBoxOk 4
      ⟨569, 601, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od4_46 :
    m5a_10a_odBoxOk 4
      ⟨601, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_10a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_pPos m5a_10a_pNeg m5a_10a_pPosCol m5a_10a_pNegCol
      1021 1024 2320 2330 2000 4
      40 1 5 1 m5a_10a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od4_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_10a_od5_0 :
    m5a_10a_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_1 :
    m5a_10a_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_2 :
    m5a_10a_odBoxOk 5
      ⟨50, 51, 8, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_3 :
    m5a_10a_odBoxOk 5
      ⟨102, 103, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_4 :
    m5a_10a_odBoxOk 5
      ⟨103, 104, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_5 :
    m5a_10a_odBoxOk 5
      ⟨104, 105, 16, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_6 :
    m5a_10a_odBoxOk 5
      ⟨105, 106, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_7 :
    m5a_10a_odBoxOk 5
      ⟨106, 107, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_8 :
    m5a_10a_odBoxOk 5
      ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_9 :
    m5a_10a_odBoxOk 5
      ⟨54, 55, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_10 :
    m5a_10a_odBoxOk 5
      ⟨55, 56, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_11 :
    m5a_10a_odBoxOk 5
      ⟨56, 57, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_12 :
    m5a_10a_odBoxOk 5
      ⟨57, 58, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_13 :
    m5a_10a_odBoxOk 5
      ⟨29, 30, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_14 :
    m5a_10a_odBoxOk 5
      ⟨30, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_15 :
    m5a_10a_odBoxOk 5
      ⟨31, 32, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_16 :
    m5a_10a_odBoxOk 5
      ⟨32, 33, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_17 :
    m5a_10a_odBoxOk 5
      ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_18 :
    m5a_10a_odBoxOk 5
      ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_19 :
    m5a_10a_odBoxOk 5
      ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_20 :
    m5a_10a_odBoxOk 5
      ⟨18, 19, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_21 :
    m5a_10a_odBoxOk 5
      ⟨19, 20, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_22 :
    m5a_10a_odBoxOk 5
      ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_23 :
    m5a_10a_odBoxOk 5
      ⟨21, 22, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_24 :
    m5a_10a_odBoxOk 5
      ⟨22, 23, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_25 :
    m5a_10a_odBoxOk 5
      ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_26 :
    m5a_10a_odBoxOk 5
      ⟨12, 13, 1, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_27 :
    m5a_10a_odBoxOk 5
      ⟨13, 14, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_28 :
    m5a_10a_odBoxOk 5
      ⟨14, 15, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_29 :
    m5a_10a_odBoxOk 5
      ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_30 :
    m5a_10a_odBoxOk 5
      ⟨16, 17, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_31 :
    m5a_10a_odBoxOk 5
      ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_32 :
    m5a_10a_odBoxOk 5
      ⟨18, 20, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_33 :
    m5a_10a_odBoxOk 5
      ⟨20, 22, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_34 :
    m5a_10a_odBoxOk 5
      ⟨22, 24, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_35 :
    m5a_10a_odBoxOk 5
      ⟨24, 26, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_36 :
    m5a_10a_odBoxOk 5
      ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_37 :
    m5a_10a_odBoxOk 5
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_38 :
    m5a_10a_odBoxOk 5
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_39 :
    m5a_10a_odBoxOk 5
      ⟨32, 36, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_10a_od5_40 :
    m5a_10a_odBoxOk 5
      ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5a_10a_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_10a_pPos m5a_10a_pNeg m5a_10a_pPosCol m5a_10a_pNegCol
      1021 1024 2320 2330 2000 5
      40 1 6 1 m5a_10a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_10a_od5_40 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
