/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A14aCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.2,1.205]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..5]` for `m5a_14a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_14a_od4_0 :
    m5a_14a_odBoxOk 4
      ⟨40, 41, 8, 35, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_1 :
    m5a_14a_odBoxOk 4
      ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_2 :
    m5a_14a_odBoxOk 4
      ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_3 :
    m5a_14a_odBoxOk 4
      ⟨43, 44, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_4 :
    m5a_14a_odBoxOk 4
      ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_5 :
    m5a_14a_odBoxOk 4
      ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_6 :
    m5a_14a_odBoxOk 4
      ⟨90, 91, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_7 :
    m5a_14a_odBoxOk 4
      ⟨91, 92, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_8 :
    m5a_14a_odBoxOk 4
      ⟨92, 93, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_9 :
    m5a_14a_odBoxOk 4
      ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_10 :
    m5a_14a_odBoxOk 4
      ⟨94, 95, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_11 :
    m5a_14a_odBoxOk 4
      ⟨95, 96, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_12 :
    m5a_14a_odBoxOk 4
      ⟨96, 97, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_13 :
    m5a_14a_odBoxOk 4
      ⟨97, 98, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_14 :
    m5a_14a_odBoxOk 4
      ⟨49, 50, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_15 :
    m5a_14a_odBoxOk 4
      ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_16 :
    m5a_14a_odBoxOk 4
      ⟨51, 52, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_17 :
    m5a_14a_odBoxOk 4
      ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_18 :
    m5a_14a_odBoxOk 4
      ⟨53, 54, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_19 :
    m5a_14a_odBoxOk 4
      ⟨27, 28, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_20 :
    m5a_14a_odBoxOk 4
      ⟨28, 29, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_21 :
    m5a_14a_odBoxOk 4
      ⟨29, 30, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_22 :
    m5a_14a_odBoxOk 4
      ⟨30, 31, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_23 :
    m5a_14a_odBoxOk 4
      ⟨31, 32, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_24 :
    m5a_14a_odBoxOk 4
      ⟨32, 33, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_25 :
    m5a_14a_odBoxOk 4
      ⟨33, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_26 :
    m5a_14a_odBoxOk 4
      ⟨35, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_27 :
    m5a_14a_odBoxOk 4
      ⟨37, 39, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_28 :
    m5a_14a_odBoxOk 4
      ⟨39, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_29 :
    m5a_14a_odBoxOk 4
      ⟨41, 43, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_30 :
    m5a_14a_odBoxOk 4
      ⟨43, 45, 4, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_31 :
    m5a_14a_odBoxOk 4
      ⟨45, 47, 4, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_32 :
    m5a_14a_odBoxOk 4
      ⟨47, 51, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_33 :
    m5a_14a_odBoxOk 4
      ⟨51, 55, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_34 :
    m5a_14a_odBoxOk 4
      ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_35 :
    m5a_14a_odBoxOk 4
      ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_36 :
    m5a_14a_odBoxOk 4
      ⟨63, 67, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_37 :
    m5a_14a_odBoxOk 4
      ⟨67, 71, 4, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_38 :
    m5a_14a_odBoxOk 4
      ⟨71, 75, 4, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_39 :
    m5a_14a_odBoxOk 4
      ⟨75, 79, 4, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_40 :
    m5a_14a_odBoxOk 4
      ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_41 :
    m5a_14a_odBoxOk 4
      ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_42 :
    m5a_14a_odBoxOk 4
      ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_43 :
    m5a_14a_odBoxOk 4
      ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_44 :
    m5a_14a_odBoxOk 4
      ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_45 :
    m5a_14a_odBoxOk 4
      ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_46 :
    m5a_14a_odBoxOk 4
      ⟨127, 135, 4, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_47 :
    m5a_14a_odBoxOk 4
      ⟨135, 143, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_48 :
    m5a_14a_odBoxOk 4
      ⟨143, 151, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od4_49 :
    m5a_14a_odBoxOk 4
      ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_14a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_14a_pPos m5a_14a_pNeg m5a_14a_pPosCol m5a_14a_pNegCol
      1021 1024 2400 2410 2000 4
      40 1 5 1 m5a_14a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od4_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_14a_od5_0 :
    m5a_14a_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_1 :
    m5a_14a_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_2 :
    m5a_14a_odBoxOk 5
      ⟨50, 51, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_3 :
    m5a_14a_odBoxOk 5
      ⟨51, 52, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_4 :
    m5a_14a_odBoxOk 5
      ⟨104, 105, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_5 :
    m5a_14a_odBoxOk 5
      ⟨105, 106, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_6 :
    m5a_14a_odBoxOk 5
      ⟨106, 107, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_7 :
    m5a_14a_odBoxOk 5
      ⟨107, 109, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_8 :
    m5a_14a_odBoxOk 5
      ⟨109, 111, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_9 :
    m5a_14a_odBoxOk 5
      ⟨111, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_10 :
    m5a_14a_odBoxOk 5
      ⟨113, 115, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_11 :
    m5a_14a_odBoxOk 5
      ⟨115, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_12 :
    m5a_14a_odBoxOk 5
      ⟨117, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_13 :
    m5a_14a_odBoxOk 5
      ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_14 :
    m5a_14a_odBoxOk 5
      ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_15 :
    m5a_14a_odBoxOk 5
      ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_16 :
    m5a_14a_odBoxOk 5
      ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_17 :
    m5a_14a_odBoxOk 5
      ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_18 :
    m5a_14a_odBoxOk 5
      ⟨141, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_19 :
    m5a_14a_odBoxOk 5
      ⟨145, 153, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_20 :
    m5a_14a_odBoxOk 5
      ⟨153, 161, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_21 :
    m5a_14a_odBoxOk 5
      ⟨161, 169, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_22 :
    m5a_14a_odBoxOk 5
      ⟨169, 177, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_23 :
    m5a_14a_odBoxOk 5
      ⟨177, 185, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_24 :
    m5a_14a_odBoxOk 5
      ⟨185, 193, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_25 :
    m5a_14a_odBoxOk 5
      ⟨193, 209, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_26 :
    m5a_14a_odBoxOk 5
      ⟨209, 225, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_27 :
    m5a_14a_odBoxOk 5
      ⟨225, 241, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_28 :
    m5a_14a_odBoxOk 5
      ⟨241, 257, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_29 :
    m5a_14a_odBoxOk 5
      ⟨257, 273, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_30 :
    m5a_14a_odBoxOk 5
      ⟨273, 289, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_31 :
    m5a_14a_odBoxOk 5
      ⟨289, 321, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_32 :
    m5a_14a_odBoxOk 5
      ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_33 :
    m5a_14a_odBoxOk 5
      ⟨353, 385, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_34 :
    m5a_14a_odBoxOk 5
      ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_35 :
    m5a_14a_odBoxOk 5
      ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_36 :
    m5a_14a_odBoxOk 5
      ⟨449, 481, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_37 :
    m5a_14a_odBoxOk 5
      ⟨481, 545, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_38 :
    m5a_14a_odBoxOk 5
      ⟨545, 609, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od5_39 :
    m5a_14a_odBoxOk 5
      ⟨609, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_14a_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_14a_pPos m5a_14a_pNeg m5a_14a_pPosCol m5a_14a_pNegCol
      1021 1024 2400 2410 2000 5
      40 1 6 1 m5a_14a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od5_39 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
