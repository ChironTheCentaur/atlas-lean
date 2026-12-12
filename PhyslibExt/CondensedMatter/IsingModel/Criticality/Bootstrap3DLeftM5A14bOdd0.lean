/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A14bCore

/-!
# Mixed Odd Chunk 0 for `[0.5105,0.512]x[1.205,1.21]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..1]` for `m5a_14b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_14b_od0_0 :
    m5a_14b_odBoxOk 0
      ⟨48, 49, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_1 :
    m5a_14b_odBoxOk 0
      ⟨49, 51, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_2 :
    m5a_14b_odBoxOk 0
      ⟨51, 53, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_3 :
    m5a_14b_odBoxOk 0
      ⟨53, 55, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_4 :
    m5a_14b_odBoxOk 0
      ⟨55, 59, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_5 :
    m5a_14b_odBoxOk 0
      ⟨59, 63, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_6 :
    m5a_14b_odBoxOk 0
      ⟨63, 67, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_7 :
    m5a_14b_odBoxOk 0
      ⟨67, 71, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_8 :
    m5a_14b_odBoxOk 0
      ⟨71, 75, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_9 :
    m5a_14b_odBoxOk 0
      ⟨75, 79, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_10 :
    m5a_14b_odBoxOk 0
      ⟨79, 83, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_11 :
    m5a_14b_odBoxOk 0
      ⟨83, 87, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_12 :
    m5a_14b_odBoxOk 0
      ⟨87, 91, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_13 :
    m5a_14b_odBoxOk 0
      ⟨91, 95, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_14 :
    m5a_14b_odBoxOk 0
      ⟨95, 99, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_15 :
    m5a_14b_odBoxOk 0
      ⟨99, 103, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_16 :
    m5a_14b_odBoxOk 0
      ⟨103, 107, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_17 :
    m5a_14b_odBoxOk 0
      ⟨107, 111, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_18 :
    m5a_14b_odBoxOk 0
      ⟨111, 119, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_19 :
    m5a_14b_odBoxOk 0
      ⟨119, 127, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_20 :
    m5a_14b_odBoxOk 0
      ⟨127, 135, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_21 :
    m5a_14b_odBoxOk 0
      ⟨135, 143, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_22 :
    m5a_14b_odBoxOk 0
      ⟨143, 151, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_23 :
    m5a_14b_odBoxOk 0
      ⟨151, 159, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_24 :
    m5a_14b_odBoxOk 0
      ⟨159, 167, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_25 :
    m5a_14b_odBoxOk 0
      ⟨167, 175, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_26 :
    m5a_14b_odBoxOk 0
      ⟨175, 191, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_27 :
    m5a_14b_odBoxOk 0
      ⟨191, 207, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_28 :
    m5a_14b_odBoxOk 0
      ⟨207, 223, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_29 :
    m5a_14b_odBoxOk 0
      ⟨223, 239, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_30 :
    m5a_14b_odBoxOk 0
      ⟨239, 255, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_31 :
    m5a_14b_odBoxOk 0
      ⟨255, 271, 16, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_32 :
    m5a_14b_odBoxOk 0
      ⟨271, 287, 16, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_33 :
    m5a_14b_odBoxOk 0
      ⟨287, 303, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_34 :
    m5a_14b_odBoxOk 0
      ⟨303, 319, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_35 :
    m5a_14b_odBoxOk 0
      ⟨319, 351, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_36 :
    m5a_14b_odBoxOk 0
      ⟨351, 383, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_37 :
    m5a_14b_odBoxOk 0
      ⟨383, 415, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_38 :
    m5a_14b_odBoxOk 0
      ⟨415, 447, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_39 :
    m5a_14b_odBoxOk 0
      ⟨447, 479, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_40 :
    m5a_14b_odBoxOk 0
      ⟨479, 511, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_41 :
    m5a_14b_odBoxOk 0
      ⟨511, 543, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_42 :
    m5a_14b_odBoxOk 0
      ⟨543, 575, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_43 :
    m5a_14b_odBoxOk 0
      ⟨575, 639, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od0_44 :
    m5a_14b_odBoxOk 0
      ⟨639, 640, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_14b_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_14b_pPos m5a_14b_pNeg m5a_14b_pPosCol m5a_14b_pNegCol
      1021 1024 2410 2420 2000 0
      40 1 3 1 m5a_14b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od0_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_14b_od1_0 :
    m5a_14b_odBoxOk 1
      ⟨32, 33, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_1 :
    m5a_14b_odBoxOk 1
      ⟨33, 34, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_2 :
    m5a_14b_odBoxOk 1
      ⟨34, 35, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_3 :
    m5a_14b_odBoxOk 1
      ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_4 :
    m5a_14b_odBoxOk 1
      ⟨36, 37, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_5 :
    m5a_14b_odBoxOk 1
      ⟨37, 39, 16, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_6 :
    m5a_14b_odBoxOk 1
      ⟨39, 41, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_7 :
    m5a_14b_odBoxOk 1
      ⟨41, 42, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_8 :
    m5a_14b_odBoxOk 1
      ⟨42, 43, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_9 :
    m5a_14b_odBoxOk 1
      ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_10 :
    m5a_14b_odBoxOk 1
      ⟨22, 23, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_11 :
    m5a_14b_odBoxOk 1
      ⟨23, 24, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_12 :
    m5a_14b_odBoxOk 1
      ⟨24, 25, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_13 :
    m5a_14b_odBoxOk 1
      ⟨25, 26, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_14 :
    m5a_14b_odBoxOk 1
      ⟨26, 27, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_15 :
    m5a_14b_odBoxOk 1
      ⟨27, 28, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_16 :
    m5a_14b_odBoxOk 1
      ⟨28, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_17 :
    m5a_14b_odBoxOk 1
      ⟨29, 30, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_18 :
    m5a_14b_odBoxOk 1
      ⟨30, 31, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_19 :
    m5a_14b_odBoxOk 1
      ⟨31, 33, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_20 :
    m5a_14b_odBoxOk 1
      ⟨33, 35, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_21 :
    m5a_14b_odBoxOk 1
      ⟨35, 37, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_22 :
    m5a_14b_odBoxOk 1
      ⟨37, 39, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_23 :
    m5a_14b_odBoxOk 1
      ⟨39, 41, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_24 :
    m5a_14b_odBoxOk 1
      ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_25 :
    m5a_14b_odBoxOk 1
      ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_26 :
    m5a_14b_odBoxOk 1
      ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_27 :
    m5a_14b_odBoxOk 1
      ⟨47, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_28 :
    m5a_14b_odBoxOk 1
      ⟨49, 51, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_29 :
    m5a_14b_odBoxOk 1
      ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_30 :
    m5a_14b_odBoxOk 1
      ⟨53, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_31 :
    m5a_14b_odBoxOk 1
      ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_32 :
    m5a_14b_odBoxOk 1
      ⟨57, 59, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_33 :
    m5a_14b_odBoxOk 1
      ⟨59, 61, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_34 :
    m5a_14b_odBoxOk 1
      ⟨61, 63, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_35 :
    m5a_14b_odBoxOk 1
      ⟨63, 65, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_36 :
    m5a_14b_odBoxOk 1
      ⟨65, 67, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_37 :
    m5a_14b_odBoxOk 1
      ⟨67, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_38 :
    m5a_14b_odBoxOk 1
      ⟨69, 71, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_39 :
    m5a_14b_odBoxOk 1
      ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_40 :
    m5a_14b_odBoxOk 1
      ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_41 :
    m5a_14b_odBoxOk 1
      ⟨75, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_42 :
    m5a_14b_odBoxOk 1
      ⟨79, 83, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_43 :
    m5a_14b_odBoxOk 1
      ⟨83, 87, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_44 :
    m5a_14b_odBoxOk 1
      ⟨87, 91, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_45 :
    m5a_14b_odBoxOk 1
      ⟨91, 95, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_46 :
    m5a_14b_odBoxOk 1
      ⟨95, 103, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_47 :
    m5a_14b_odBoxOk 1
      ⟨103, 111, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_48 :
    m5a_14b_odBoxOk 1
      ⟨111, 119, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_49 :
    m5a_14b_odBoxOk 1
      ⟨119, 127, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_50 :
    m5a_14b_odBoxOk 1
      ⟨127, 135, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_51 :
    m5a_14b_odBoxOk 1
      ⟨135, 143, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_52 :
    m5a_14b_odBoxOk 1
      ⟨143, 159, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_53 :
    m5a_14b_odBoxOk 1
      ⟨159, 175, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_54 :
    m5a_14b_odBoxOk 1
      ⟨175, 191, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_55 :
    m5a_14b_odBoxOk 1
      ⟨191, 207, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_56 :
    m5a_14b_odBoxOk 1
      ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_57 :
    m5a_14b_odBoxOk 1
      ⟨223, 239, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_58 :
    m5a_14b_odBoxOk 1
      ⟨239, 271, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_59 :
    m5a_14b_odBoxOk 1
      ⟨271, 303, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14b_od1_60 :
    m5a_14b_odBoxOk 1
      ⟨303, 320, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_14b_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_14b_pPos m5a_14b_pNeg m5a_14b_pPosCol m5a_14b_pNegCol
      1021 1024 2410 2420 2000 1
      40 1 2 1 m5a_14b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14b_od1_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
