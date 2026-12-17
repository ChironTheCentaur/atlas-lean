/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bbbaaCore

/-!
# Mixed Odd Chunk 13 for `[0.51275,0.513125]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..38]` for `m7ba_08bbbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08bbbaa_od21_0 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_1 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_2 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_3 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_4 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_5 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_6 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_7 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_8 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨103, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_9 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_10 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_11 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_12 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_13 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_14 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_15 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_16 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_17 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_18 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_19 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_20 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_21 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_22 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_23 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_24 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_25 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_26 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od21_27 :
    m7ba_08bbbaa_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 21
      48 1 22 1 m7ba_08bbbaa_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od21_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od22_0 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨46, 47, 2, 25, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_1 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_2 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_3 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨49, 51, 2, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_4 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_5 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_6 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_7 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_8 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_9 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_10 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_11 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_12 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_13 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_14 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_15 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_16 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_17 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_18 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_19 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_20 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_21 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od22_22 :
    m7ba_08bbbaa_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 22
      48 1 23 1 m7ba_08bbbaa_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od22_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od23_0 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_1 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_2 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_3 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_4 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_5 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_6 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_7 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨109, 111, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_8 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_9 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_10 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_11 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_12 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_13 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_14 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_15 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_16 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_17 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_18 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_19 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_20 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_21 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_22 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_23 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_24 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_25 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od23_26 :
    m7ba_08bbbaa_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 23
      48 1 24 1 m7ba_08bbbaa_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od23_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od24_0 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_1 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_2 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_3 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_4 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_5 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_6 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_7 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_8 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_9 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_10 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_11 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_12 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_13 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_14 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_15 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_16 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨79, 83, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_17 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_18 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_19 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od24_20 :
    m7ba_08bbbaa_odBoxOk 24
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 24
      48 1 25 1 m7ba_08bbbaa_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od24_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od25_0 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_1 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_2 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_3 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_4 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_5 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_6 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_7 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_8 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_9 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_10 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_11 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_12 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_13 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_14 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_15 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_16 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_17 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_18 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_19 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_20 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_21 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_22 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_23 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od25_24 :
    m7ba_08bbbaa_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 25
      48 1 26 1 m7ba_08bbbaa_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od25_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od26_0 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_1 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_2 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨28, 29, 1, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_3 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_4 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_5 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_6 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_7 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_8 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_9 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_10 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_11 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_12 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_13 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_14 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_15 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od26_16 :
    m7ba_08bbbaa_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 26
      48 1 27 1 m7ba_08bbbaa_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od26_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od27_0 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_1 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨57, 58, 2, 20, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_2 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_3 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_4 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_5 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_6 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_7 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_8 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_9 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_10 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_11 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_12 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨34, 35, 1, 14, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_13 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_14 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_15 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_16 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_17 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_18 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_19 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_20 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_21 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od27_22 :
    m7ba_08bbbaa_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 27
      48 1 28 1 m7ba_08bbbaa_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od27_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od28_0 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨58, 59, 2, 19, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_1 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_2 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_3 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_4 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_5 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_6 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_7 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_8 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨36, 38, 1, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_9 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_10 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_11 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_12 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od28_13 :
    m7ba_08bbbaa_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 28
      48 1 29 1 m7ba_08bbbaa_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od28_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od29_0 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_1 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨61, 62, 2, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_2 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_3 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_4 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_5 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_6 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_7 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_8 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_9 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_10 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_11 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_12 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_13 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_14 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_15 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_16 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_17 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_18 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_19 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_20 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od29_21 :
    m7ba_08bbbaa_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 29
      48 1 30 1 m7ba_08bbbaa_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od29_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od30_0 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_1 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_2 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_3 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_4 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_5 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_6 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_7 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_8 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_9 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_10 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od30_11 :
    m7ba_08bbbaa_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 30
      48 1 31 1 m7ba_08bbbaa_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od30_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od31_0 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_1 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨65, 66, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_2 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_3 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_4 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_5 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_6 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_7 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_8 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_9 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨73, 74, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_10 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_11 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_12 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_13 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_14 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_15 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_16 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_17 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_18 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od31_19 :
    m7ba_08bbbaa_odBoxOk 31
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 31
      48 1 32 1 m7ba_08bbbaa_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od31_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od32_0 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_1 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_2 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_3 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_4 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_5 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_6 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_7 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_8 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_9 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od32_10 :
    m7ba_08bbbaa_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 32
      48 1 33 1 m7ba_08bbbaa_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od32_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od33_0 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_1 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨69, 70, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_2 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_3 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_4 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨73, 75, 2, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_5 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_6 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_7 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_8 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨39, 40, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_9 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_10 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_11 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_12 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_13 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_14 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_15 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od33_16 :
    m7ba_08bbbaa_odBoxOk 33
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 33
      48 1 34 1 m7ba_08bbbaa_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od33_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od34_0 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_1 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_2 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_3 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_4 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_5 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_6 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_7 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od34_8 :
    m7ba_08bbbaa_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 34
      48 1 35 1 m7ba_08bbbaa_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od34_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od35_0 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_1 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨73, 74, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_2 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_3 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_4 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_5 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_6 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨81, 83, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_7 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_8 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_9 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_10 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_11 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od35_12 :
    m7ba_08bbbaa_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 35
      48 1 36 1 m7ba_08bbbaa_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od36_0 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_1 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_2 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_3 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_4 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_5 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_6 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od36_7 :
    m7ba_08bbbaa_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 36
      48 1 37 1 m7ba_08bbbaa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od37_0 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_1 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨77, 78, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_2 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_3 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_4 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_5 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_6 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_7 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_8 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_9 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od37_10 :
    m7ba_08bbbaa_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 37
      48 1 38 1 m7ba_08bbbaa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bbbaa_od38_0 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od38_1 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od38_2 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od38_3 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od38_4 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od38_5 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbaa_od38_6 :
    m7ba_08bbbaa_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bbbaa_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbaa_pPos m7ba_08bbbaa_pNeg m7ba_08bbbaa_pPosCol m7ba_08bbbaa_pNegCol
      4102 4105 10670 10675 8000 38
      48 1 39 1 m7ba_08bbbaa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbaa_od38_6 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
