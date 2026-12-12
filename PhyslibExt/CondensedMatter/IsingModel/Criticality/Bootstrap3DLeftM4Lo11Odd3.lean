/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo11Core

/-!
# Mixed Odd Chunk 3 for `[0.506,0.507]x[1.2325,1.24]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..8]` for `m4lo_11` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_11_od5_0 :
    m4lo_11_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_1 :
    m4lo_11_odBoxOk 5
      ⟨49, 50, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_2 :
    m4lo_11_odBoxOk 5
      ⟨50, 51, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_3 :
    m4lo_11_odBoxOk 5
      ⟨51, 52, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_4 :
    m4lo_11_odBoxOk 5
      ⟨104, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_5 :
    m4lo_11_odBoxOk 5
      ⟨105, 107, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_6 :
    m4lo_11_odBoxOk 5
      ⟨107, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_7 :
    m4lo_11_odBoxOk 5
      ⟨109, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_8 :
    m4lo_11_odBoxOk 5
      ⟨111, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_9 :
    m4lo_11_odBoxOk 5
      ⟨113, 115, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_10 :
    m4lo_11_odBoxOk 5
      ⟨115, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_11 :
    m4lo_11_odBoxOk 5
      ⟨117, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_12 :
    m4lo_11_odBoxOk 5
      ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_13 :
    m4lo_11_odBoxOk 5
      ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_14 :
    m4lo_11_odBoxOk 5
      ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_15 :
    m4lo_11_odBoxOk 5
      ⟨133, 137, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_16 :
    m4lo_11_odBoxOk 5
      ⟨137, 145, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_17 :
    m4lo_11_odBoxOk 5
      ⟨145, 153, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_18 :
    m4lo_11_odBoxOk 5
      ⟨153, 161, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_19 :
    m4lo_11_odBoxOk 5
      ⟨161, 169, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_20 :
    m4lo_11_odBoxOk 5
      ⟨169, 177, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_21 :
    m4lo_11_odBoxOk 5
      ⟨177, 193, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_22 :
    m4lo_11_odBoxOk 5
      ⟨193, 209, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_23 :
    m4lo_11_odBoxOk 5
      ⟨209, 225, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_24 :
    m4lo_11_odBoxOk 5
      ⟨225, 241, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_25 :
    m4lo_11_odBoxOk 5
      ⟨241, 257, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_26 :
    m4lo_11_odBoxOk 5
      ⟨257, 289, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_27 :
    m4lo_11_odBoxOk 5
      ⟨289, 321, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_28 :
    m4lo_11_odBoxOk 5
      ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_29 :
    m4lo_11_odBoxOk 5
      ⟨353, 385, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_30 :
    m4lo_11_odBoxOk 5
      ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_31 :
    m4lo_11_odBoxOk 5
      ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_32 :
    m4lo_11_odBoxOk 5
      ⟨449, 513, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_33 :
    m4lo_11_odBoxOk 5
      ⟨513, 577, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od5_34 :
    m4lo_11_odBoxOk 5
      ⟨577, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_11_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_11_pPos m4lo_11_pNeg m4lo_11_pPosCol m4lo_11_pNegCol
      1012 1014 2465 2480 2000 5
      40 1 6 1 m4lo_11_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od5_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_11_od6_0 :
    m4lo_11_odBoxOk 6
      ⟨56, 57, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_1 :
    m4lo_11_odBoxOk 6
      ⟨57, 58, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_2 :
    m4lo_11_odBoxOk 6
      ⟨116, 117, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_3 :
    m4lo_11_odBoxOk 6
      ⟨117, 118, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_4 :
    m4lo_11_odBoxOk 6
      ⟨118, 119, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_5 :
    m4lo_11_odBoxOk 6
      ⟨119, 120, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_6 :
    m4lo_11_odBoxOk 6
      ⟨120, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_7 :
    m4lo_11_odBoxOk 6
      ⟨121, 122, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_8 :
    m4lo_11_odBoxOk 6
      ⟨61, 62, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_9 :
    m4lo_11_odBoxOk 6
      ⟨62, 63, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_10 :
    m4lo_11_odBoxOk 6
      ⟨63, 64, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_11 :
    m4lo_11_odBoxOk 6
      ⟨32, 33, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_12 :
    m4lo_11_odBoxOk 6
      ⟨33, 34, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_13 :
    m4lo_11_odBoxOk 6
      ⟨34, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_14 :
    m4lo_11_odBoxOk 6
      ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_15 :
    m4lo_11_odBoxOk 6
      ⟨18, 19, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_16 :
    m4lo_11_odBoxOk 6
      ⟨19, 20, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_17 :
    m4lo_11_odBoxOk 6
      ⟨20, 21, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_18 :
    m4lo_11_odBoxOk 6
      ⟨21, 22, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_19 :
    m4lo_11_odBoxOk 6
      ⟨22, 23, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_20 :
    m4lo_11_odBoxOk 6
      ⟨23, 24, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_21 :
    m4lo_11_odBoxOk 6
      ⟨24, 25, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_22 :
    m4lo_11_odBoxOk 6
      ⟨25, 27, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_23 :
    m4lo_11_odBoxOk 6
      ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_24 :
    m4lo_11_odBoxOk 6
      ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_25 :
    m4lo_11_odBoxOk 6
      ⟨31, 33, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_26 :
    m4lo_11_odBoxOk 6
      ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_27 :
    m4lo_11_odBoxOk 6
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_28 :
    m4lo_11_odBoxOk 6
      ⟨37, 39, 2, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_29 :
    m4lo_11_odBoxOk 6
      ⟨39, 41, 2, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_30 :
    m4lo_11_odBoxOk 6
      ⟨41, 43, 2, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_31 :
    m4lo_11_odBoxOk 6
      ⟨43, 47, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_32 :
    m4lo_11_odBoxOk 6
      ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_33 :
    m4lo_11_odBoxOk 6
      ⟨51, 55, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_34 :
    m4lo_11_odBoxOk 6
      ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_35 :
    m4lo_11_odBoxOk 6
      ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_36 :
    m4lo_11_odBoxOk 6
      ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_37 :
    m4lo_11_odBoxOk 6
      ⟨67, 71, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_38 :
    m4lo_11_odBoxOk 6
      ⟨71, 75, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od6_39 :
    m4lo_11_odBoxOk 6
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_11_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_11_pPos m4lo_11_pNeg m4lo_11_pPosCol m4lo_11_pNegCol
      1012 1014 2465 2480 2000 6
      40 1 7 1 m4lo_11_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od6_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_11_od7_0 :
    m4lo_11_odBoxOk 7
      ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_1 :
    m4lo_11_odBoxOk 7
      ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_2 :
    m4lo_11_odBoxOk 7
      ⟨68, 69, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_3 :
    m4lo_11_odBoxOk 7
      ⟨69, 71, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_4 :
    m4lo_11_odBoxOk 7
      ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_5 :
    m4lo_11_odBoxOk 7
      ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_6 :
    m4lo_11_odBoxOk 7
      ⟨75, 77, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_7 :
    m4lo_11_odBoxOk 7
      ⟨77, 81, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_8 :
    m4lo_11_odBoxOk 7
      ⟨81, 85, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_9 :
    m4lo_11_odBoxOk 7
      ⟨85, 89, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_10 :
    m4lo_11_odBoxOk 7
      ⟨89, 93, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_11 :
    m4lo_11_odBoxOk 7
      ⟨93, 97, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_12 :
    m4lo_11_odBoxOk 7
      ⟨97, 105, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_13 :
    m4lo_11_odBoxOk 7
      ⟨105, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_14 :
    m4lo_11_odBoxOk 7
      ⟨113, 121, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_15 :
    m4lo_11_odBoxOk 7
      ⟨121, 129, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_16 :
    m4lo_11_odBoxOk 7
      ⟨129, 137, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_17 :
    m4lo_11_odBoxOk 7
      ⟨137, 153, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_18 :
    m4lo_11_odBoxOk 7
      ⟨153, 169, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_19 :
    m4lo_11_odBoxOk 7
      ⟨169, 185, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_20 :
    m4lo_11_odBoxOk 7
      ⟨185, 201, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_21 :
    m4lo_11_odBoxOk 7
      ⟨201, 217, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_22 :
    m4lo_11_odBoxOk 7
      ⟨217, 233, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_23 :
    m4lo_11_odBoxOk 7
      ⟨233, 265, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_24 :
    m4lo_11_odBoxOk 7
      ⟨265, 297, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od7_25 :
    m4lo_11_odBoxOk 7
      ⟨297, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_11_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_11_pPos m4lo_11_pNeg m4lo_11_pPosCol m4lo_11_pNegCol
      1012 1014 2465 2480 2000 7
      40 1 8 1 m4lo_11_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od7_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_11_od8_0 :
    m4lo_11_odBoxOk 8
      ⟨72, 73, 8, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_1 :
    m4lo_11_odBoxOk 8
      ⟨73, 74, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_2 :
    m4lo_11_odBoxOk 8
      ⟨74, 75, 8, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_3 :
    m4lo_11_odBoxOk 8
      ⟨75, 76, 8, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_4 :
    m4lo_11_odBoxOk 8
      ⟨76, 77, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_5 :
    m4lo_11_odBoxOk 8
      ⟨77, 78, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_6 :
    m4lo_11_odBoxOk 8
      ⟨39, 40, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_7 :
    m4lo_11_odBoxOk 8
      ⟨40, 41, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_8 :
    m4lo_11_odBoxOk 8
      ⟨41, 42, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_9 :
    m4lo_11_odBoxOk 8
      ⟨42, 43, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_10 :
    m4lo_11_odBoxOk 8
      ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_11 :
    m4lo_11_odBoxOk 8
      ⟨45, 47, 4, 29, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_12 :
    m4lo_11_odBoxOk 8
      ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_13 :
    m4lo_11_odBoxOk 8
      ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_14 :
    m4lo_11_odBoxOk 8
      ⟨51, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_15 :
    m4lo_11_odBoxOk 8
      ⟨53, 55, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_16 :
    m4lo_11_odBoxOk 8
      ⟨55, 59, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_17 :
    m4lo_11_odBoxOk 8
      ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_18 :
    m4lo_11_odBoxOk 8
      ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_19 :
    m4lo_11_odBoxOk 8
      ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_20 :
    m4lo_11_odBoxOk 8
      ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_21 :
    m4lo_11_odBoxOk 8
      ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_22 :
    m4lo_11_odBoxOk 8
      ⟨79, 83, 4, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_23 :
    m4lo_11_odBoxOk 8
      ⟨83, 87, 4, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_24 :
    m4lo_11_odBoxOk 8
      ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_25 :
    m4lo_11_odBoxOk 8
      ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_26 :
    m4lo_11_odBoxOk 8
      ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_27 :
    m4lo_11_odBoxOk 8
      ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_28 :
    m4lo_11_odBoxOk 8
      ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_29 :
    m4lo_11_odBoxOk 8
      ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_30 :
    m4lo_11_odBoxOk 8
      ⟨135, 143, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_31 :
    m4lo_11_odBoxOk 8
      ⟨143, 151, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_11_od8_32 :
    m4lo_11_odBoxOk 8
      ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_11_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_11_pPos m4lo_11_pNeg m4lo_11_pPosCol m4lo_11_pNegCol
      1012 1014 2465 2480 2000 8
      40 1 9 1 m4lo_11_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_11_od8_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
