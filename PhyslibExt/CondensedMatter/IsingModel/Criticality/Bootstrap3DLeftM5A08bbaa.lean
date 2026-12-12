/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaOdd4

/-!
# Mixed Odd (Final) for `[0.509,0.50975]x[1.2375,1.23875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..38]` for `m5a_08bbaa` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbaa_od18_0 :
    m5a_08bbaa_odBoxOk 18
      ⟨38, 39, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_1 :
    m5a_08bbaa_odBoxOk 18
      ⟨39, 40, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_2 :
    m5a_08bbaa_odBoxOk 18
      ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_3 :
    m5a_08bbaa_odBoxOk 18
      ⟨41, 42, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_4 :
    m5a_08bbaa_odBoxOk 18
      ⟨42, 43, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_5 :
    m5a_08bbaa_odBoxOk 18
      ⟨43, 44, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_6 :
    m5a_08bbaa_odBoxOk 18
      ⟨22, 23, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_7 :
    m5a_08bbaa_odBoxOk 18
      ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_8 :
    m5a_08bbaa_odBoxOk 18
      ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_9 :
    m5a_08bbaa_odBoxOk 18
      ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_10 :
    m5a_08bbaa_odBoxOk 18
      ⟨26, 27, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_11 :
    m5a_08bbaa_odBoxOk 18
      ⟨27, 29, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_12 :
    m5a_08bbaa_odBoxOk 18
      ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_13 :
    m5a_08bbaa_odBoxOk 18
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_14 :
    m5a_08bbaa_odBoxOk 18
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_15 :
    m5a_08bbaa_odBoxOk 18
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_16 :
    m5a_08bbaa_odBoxOk 18
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 18
      40 1 19 1 m5a_08bbaa_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od18_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od19_0 :
    m5a_08bbaa_odBoxOk 19
      ⟨40, 41, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_1 :
    m5a_08bbaa_odBoxOk 19
      ⟨41, 42, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_2 :
    m5a_08bbaa_odBoxOk 19
      ⟨42, 43, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_3 :
    m5a_08bbaa_odBoxOk 19
      ⟨43, 45, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_4 :
    m5a_08bbaa_odBoxOk 19
      ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_5 :
    m5a_08bbaa_odBoxOk 19
      ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_6 :
    m5a_08bbaa_odBoxOk 19
      ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_7 :
    m5a_08bbaa_odBoxOk 19
      ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_8 :
    m5a_08bbaa_odBoxOk 19
      ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_9 :
    m5a_08bbaa_odBoxOk 19
      ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_10 :
    m5a_08bbaa_odBoxOk 19
      ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_11 :
    m5a_08bbaa_odBoxOk 19
      ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_12 :
    m5a_08bbaa_odBoxOk 19
      ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 19
      40 1 20 1 m5a_08bbaa_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od20_0 :
    m5a_08bbaa_odBoxOk 20
      ⟨42, 43, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_1 :
    m5a_08bbaa_odBoxOk 20
      ⟨43, 44, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_2 :
    m5a_08bbaa_odBoxOk 20
      ⟨44, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_3 :
    m5a_08bbaa_odBoxOk 20
      ⟨45, 46, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_4 :
    m5a_08bbaa_odBoxOk 20
      ⟨46, 47, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_5 :
    m5a_08bbaa_odBoxOk 20
      ⟨47, 49, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_6 :
    m5a_08bbaa_odBoxOk 20
      ⟨49, 51, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_7 :
    m5a_08bbaa_odBoxOk 20
      ⟨51, 53, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_8 :
    m5a_08bbaa_odBoxOk 20
      ⟨53, 55, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_9 :
    m5a_08bbaa_odBoxOk 20
      ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_10 :
    m5a_08bbaa_odBoxOk 20
      ⟨57, 59, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_11 :
    m5a_08bbaa_odBoxOk 20
      ⟨59, 63, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_12 :
    m5a_08bbaa_odBoxOk 20
      ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_13 :
    m5a_08bbaa_odBoxOk 20
      ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_14 :
    m5a_08bbaa_odBoxOk 20
      ⟨71, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_15 :
    m5a_08bbaa_odBoxOk 20
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 20
      40 1 21 1 m5a_08bbaa_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od20_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od21_0 :
    m5a_08bbaa_odBoxOk 21
      ⟨44, 45, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_1 :
    m5a_08bbaa_odBoxOk 21
      ⟨45, 46, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_2 :
    m5a_08bbaa_odBoxOk 21
      ⟨23, 24, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_3 :
    m5a_08bbaa_odBoxOk 21
      ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_4 :
    m5a_08bbaa_odBoxOk 21
      ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_5 :
    m5a_08bbaa_odBoxOk 21
      ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_6 :
    m5a_08bbaa_odBoxOk 21
      ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_7 :
    m5a_08bbaa_odBoxOk 21
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_8 :
    m5a_08bbaa_odBoxOk 21
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_9 :
    m5a_08bbaa_odBoxOk 21
      ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_10 :
    m5a_08bbaa_odBoxOk 21
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 21
      40 1 22 1 m5a_08bbaa_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od22_0 :
    m5a_08bbaa_odBoxOk 22
      ⟨46, 47, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_1 :
    m5a_08bbaa_odBoxOk 22
      ⟨47, 48, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_2 :
    m5a_08bbaa_odBoxOk 22
      ⟨48, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_3 :
    m5a_08bbaa_odBoxOk 22
      ⟨49, 51, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_4 :
    m5a_08bbaa_odBoxOk 22
      ⟨51, 53, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_5 :
    m5a_08bbaa_odBoxOk 22
      ⟨53, 55, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_6 :
    m5a_08bbaa_odBoxOk 22
      ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_7 :
    m5a_08bbaa_odBoxOk 22
      ⟨57, 59, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_8 :
    m5a_08bbaa_odBoxOk 22
      ⟨59, 61, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_9 :
    m5a_08bbaa_odBoxOk 22
      ⟨61, 65, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_10 :
    m5a_08bbaa_odBoxOk 22
      ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_11 :
    m5a_08bbaa_odBoxOk 22
      ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_12 :
    m5a_08bbaa_odBoxOk 22
      ⟨146, 153, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_13 :
    m5a_08bbaa_odBoxOk 22
      ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od22_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 22
      40 1 23 1 m5a_08bbaa_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od22_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od23_0 :
    m5a_08bbaa_odBoxOk 23
      ⟨48, 49, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_1 :
    m5a_08bbaa_odBoxOk 23
      ⟨49, 50, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_2 :
    m5a_08bbaa_odBoxOk 23
      ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_3 :
    m5a_08bbaa_odBoxOk 23
      ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_4 :
    m5a_08bbaa_odBoxOk 23
      ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_5 :
    m5a_08bbaa_odBoxOk 23
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_6 :
    m5a_08bbaa_odBoxOk 23
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_7 :
    m5a_08bbaa_odBoxOk 23
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_8 :
    m5a_08bbaa_odBoxOk 23
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_9 :
    m5a_08bbaa_odBoxOk 23
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od23_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 23
      40 1 24 1 m5a_08bbaa_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od24_0 :
    m5a_08bbaa_odBoxOk 24
      ⟨50, 51, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_1 :
    m5a_08bbaa_odBoxOk 24
      ⟨51, 52, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_2 :
    m5a_08bbaa_odBoxOk 24
      ⟨26, 27, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_3 :
    m5a_08bbaa_odBoxOk 24
      ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_4 :
    m5a_08bbaa_odBoxOk 24
      ⟨28, 29, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_5 :
    m5a_08bbaa_odBoxOk 24
      ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_6 :
    m5a_08bbaa_odBoxOk 24
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_7 :
    m5a_08bbaa_odBoxOk 24
      ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_8 :
    m5a_08bbaa_odBoxOk 24
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_9 :
    m5a_08bbaa_odBoxOk 24
      ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_10 :
    m5a_08bbaa_odBoxOk 24
      ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_11 :
    m5a_08bbaa_odBoxOk 24
      ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_12 :
    m5a_08bbaa_odBoxOk 24
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od24_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 24
      40 1 25 1 m5a_08bbaa_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od24_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od25_0 :
    m5a_08bbaa_odBoxOk 25
      ⟨52, 53, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_1 :
    m5a_08bbaa_odBoxOk 25
      ⟨53, 54, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_2 :
    m5a_08bbaa_odBoxOk 25
      ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_3 :
    m5a_08bbaa_odBoxOk 25
      ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_4 :
    m5a_08bbaa_odBoxOk 25
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_5 :
    m5a_08bbaa_odBoxOk 25
      ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_6 :
    m5a_08bbaa_odBoxOk 25
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_7 :
    m5a_08bbaa_odBoxOk 25
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_8 :
    m5a_08bbaa_odBoxOk 25
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od25_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 25
      40 1 26 1 m5a_08bbaa_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od26_0 :
    m5a_08bbaa_odBoxOk 26
      ⟨54, 55, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_1 :
    m5a_08bbaa_odBoxOk 26
      ⟨55, 56, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_2 :
    m5a_08bbaa_odBoxOk 26
      ⟨28, 29, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_3 :
    m5a_08bbaa_odBoxOk 26
      ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_4 :
    m5a_08bbaa_odBoxOk 26
      ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_5 :
    m5a_08bbaa_odBoxOk 26
      ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_6 :
    m5a_08bbaa_odBoxOk 26
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_7 :
    m5a_08bbaa_odBoxOk 26
      ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_8 :
    m5a_08bbaa_odBoxOk 26
      ⟨34, 35, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_9 :
    m5a_08bbaa_odBoxOk 26
      ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_10 :
    m5a_08bbaa_odBoxOk 26
      ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_11 :
    m5a_08bbaa_odBoxOk 26
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od26_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 26
      40 1 27 1 m5a_08bbaa_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od26_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od27_0 :
    m5a_08bbaa_odBoxOk 27
      ⟨56, 57, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_1 :
    m5a_08bbaa_odBoxOk 27
      ⟨57, 58, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_2 :
    m5a_08bbaa_odBoxOk 27
      ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_3 :
    m5a_08bbaa_odBoxOk 27
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_4 :
    m5a_08bbaa_odBoxOk 27
      ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_5 :
    m5a_08bbaa_odBoxOk 27
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_6 :
    m5a_08bbaa_odBoxOk 27
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_7 :
    m5a_08bbaa_odBoxOk 27
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 27
      40 1 28 1 m5a_08bbaa_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od28_0 :
    m5a_08bbaa_odBoxOk 28
      ⟨58, 59, 2, 11, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_1 :
    m5a_08bbaa_odBoxOk 28
      ⟨59, 60, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_2 :
    m5a_08bbaa_odBoxOk 28
      ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_3 :
    m5a_08bbaa_odBoxOk 28
      ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_4 :
    m5a_08bbaa_odBoxOk 28
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_5 :
    m5a_08bbaa_odBoxOk 28
      ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_6 :
    m5a_08bbaa_odBoxOk 28
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_7 :
    m5a_08bbaa_odBoxOk 28
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_8 :
    m5a_08bbaa_odBoxOk 28
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_9 :
    m5a_08bbaa_odBoxOk 28
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od28_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 28
      40 1 29 1 m5a_08bbaa_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od28_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od29_0 :
    m5a_08bbaa_odBoxOk 29
      ⟨60, 61, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_1 :
    m5a_08bbaa_odBoxOk 29
      ⟨61, 62, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_2 :
    m5a_08bbaa_odBoxOk 29
      ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_3 :
    m5a_08bbaa_odBoxOk 29
      ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_4 :
    m5a_08bbaa_odBoxOk 29
      ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_5 :
    m5a_08bbaa_odBoxOk 29
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_6 :
    m5a_08bbaa_odBoxOk 29
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od29_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 29
      40 1 30 1 m5a_08bbaa_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od30_0 :
    m5a_08bbaa_odBoxOk 30
      ⟨62, 63, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_1 :
    m5a_08bbaa_odBoxOk 30
      ⟨63, 64, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_2 :
    m5a_08bbaa_odBoxOk 30
      ⟨32, 33, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_3 :
    m5a_08bbaa_odBoxOk 30
      ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_4 :
    m5a_08bbaa_odBoxOk 30
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_5 :
    m5a_08bbaa_odBoxOk 30
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_6 :
    m5a_08bbaa_odBoxOk 30
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_7 :
    m5a_08bbaa_odBoxOk 30
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_8 :
    m5a_08bbaa_odBoxOk 30
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_9 :
    m5a_08bbaa_odBoxOk 30
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od30_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 30
      40 1 31 1 m5a_08bbaa_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od31_0 :
    m5a_08bbaa_odBoxOk 31
      ⟨64, 65, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od31_1 :
    m5a_08bbaa_odBoxOk 31
      ⟨65, 66, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od31_2 :
    m5a_08bbaa_odBoxOk 31
      ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od31_3 :
    m5a_08bbaa_odBoxOk 31
      ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od31_4 :
    m5a_08bbaa_odBoxOk 31
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od31_5 :
    m5a_08bbaa_odBoxOk 31
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od31_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 31
      40 1 32 1 m5a_08bbaa_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od32_0 :
    m5a_08bbaa_odBoxOk 32
      ⟨66, 67, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_1 :
    m5a_08bbaa_odBoxOk 32
      ⟨67, 68, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_2 :
    m5a_08bbaa_odBoxOk 32
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_3 :
    m5a_08bbaa_odBoxOk 32
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_4 :
    m5a_08bbaa_odBoxOk 32
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_5 :
    m5a_08bbaa_odBoxOk 32
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_6 :
    m5a_08bbaa_odBoxOk 32
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_7 :
    m5a_08bbaa_odBoxOk 32
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od32_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 32
      40 1 33 1 m5a_08bbaa_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od32_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od33_0 :
    m5a_08bbaa_odBoxOk 33
      ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od33_1 :
    m5a_08bbaa_odBoxOk 33
      ⟨69, 70, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od33_2 :
    m5a_08bbaa_odBoxOk 33
      ⟨35, 36, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od33_3 :
    m5a_08bbaa_odBoxOk 33
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od33_4 :
    m5a_08bbaa_odBoxOk 33
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od33_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 33
      40 1 34 1 m5a_08bbaa_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od33_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od34_0 :
    m5a_08bbaa_odBoxOk 34
      ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od34_1 :
    m5a_08bbaa_odBoxOk 34
      ⟨71, 72, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od34_2 :
    m5a_08bbaa_odBoxOk 34
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od34_3 :
    m5a_08bbaa_odBoxOk 34
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od34_4 :
    m5a_08bbaa_odBoxOk 34
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od34_5 :
    m5a_08bbaa_odBoxOk 34
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od34_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 34
      40 1 35 1 m5a_08bbaa_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od35_0 :
    m5a_08bbaa_odBoxOk 35
      ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od35_1 :
    m5a_08bbaa_odBoxOk 35
      ⟨73, 74, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od35_2 :
    m5a_08bbaa_odBoxOk 35
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od35_3 :
    m5a_08bbaa_odBoxOk 35
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od35_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 35
      40 1 36 1 m5a_08bbaa_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od36_0 :
    m5a_08bbaa_odBoxOk 36
      ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od36_1 :
    m5a_08bbaa_odBoxOk 36
      ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od36_2 :
    m5a_08bbaa_odBoxOk 36
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od36_3 :
    m5a_08bbaa_odBoxOk 36
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od36_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 36
      40 1 37 1 m5a_08bbaa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od37_0 :
    m5a_08bbaa_odBoxOk 37
      ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od37_1 :
    m5a_08bbaa_odBoxOk 37
      ⟨77, 78, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od37_2 :
    m5a_08bbaa_odBoxOk 37
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od37_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 37
      40 1 38 1 m5a_08bbaa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_od38_0 :
    m5a_08bbaa_odBoxOk 38
      ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od38_1 :
    m5a_08bbaa_odBoxOk 38
      ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od38_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 38
      40 1 39 1 m5a_08bbaa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_08bbaa_odd_ok :
    checkOddContinuumFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000
      40 1 m5a_08bbaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m5a_08bbaa_od0_ok
  | 1 => exact m5a_08bbaa_od1_ok
  | 2 => exact m5a_08bbaa_od2_ok
  | 3 => exact m5a_08bbaa_od3_ok
  | 4 => exact m5a_08bbaa_od4_ok
  | 5 => exact m5a_08bbaa_od5_ok
  | 6 => exact m5a_08bbaa_od6_ok
  | 7 => exact m5a_08bbaa_od7_ok
  | 8 => exact m5a_08bbaa_od8_ok
  | 9 => exact m5a_08bbaa_od9_ok
  | 10 => exact m5a_08bbaa_od10_ok
  | 11 => exact m5a_08bbaa_od11_ok
  | 12 => exact m5a_08bbaa_od12_ok
  | 13 => exact m5a_08bbaa_od13_ok
  | 14 => exact m5a_08bbaa_od14_ok
  | 15 => exact m5a_08bbaa_od15_ok
  | 16 => exact m5a_08bbaa_od16_ok
  | 17 => exact m5a_08bbaa_od17_ok
  | 18 => exact m5a_08bbaa_od18_ok
  | 19 => exact m5a_08bbaa_od19_ok
  | 20 => exact m5a_08bbaa_od20_ok
  | 21 => exact m5a_08bbaa_od21_ok
  | 22 => exact m5a_08bbaa_od22_ok
  | 23 => exact m5a_08bbaa_od23_ok
  | 24 => exact m5a_08bbaa_od24_ok
  | 25 => exact m5a_08bbaa_od25_ok
  | 26 => exact m5a_08bbaa_od26_ok
  | 27 => exact m5a_08bbaa_od27_ok
  | 28 => exact m5a_08bbaa_od28_ok
  | 29 => exact m5a_08bbaa_od29_ok
  | 30 => exact m5a_08bbaa_od30_ok
  | 31 => exact m5a_08bbaa_od31_ok
  | 32 => exact m5a_08bbaa_od32_ok
  | 33 => exact m5a_08bbaa_od33_ok
  | 34 => exact m5a_08bbaa_od34_ok
  | 35 => exact m5a_08bbaa_od35_ok
  | 36 => exact m5a_08bbaa_od36_ok
  | 37 => exact m5a_08bbaa_od37_ok
  | 38 => exact m5a_08bbaa_od38_ok
  | _ + 39 => simp [m5a_08bbaa_oddSpins] at hℓ

theorem m5a_08bbaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2036 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2039 : ℝ) / 4000)
    (he0 : (4950 : ℝ) / 4000 ≤ de) (he1 : de ≤ (4955 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  m5a_08bbaa_excluded_of_parts
    m5a_08bbaa_coneE_ok m5a_08bbaa_coneP_ok m5a_08bbaa_coneN_ok
    m5a_08bbaa_even_ok
    m5a_08bbaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
