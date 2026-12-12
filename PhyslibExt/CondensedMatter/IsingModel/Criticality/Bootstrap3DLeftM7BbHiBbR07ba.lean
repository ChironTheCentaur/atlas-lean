/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07baOdd12

/-!
# Mixed Odd (Final) for `[0.514625,0.515]x[1.378594,1.379297]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..46]` for `m7hbbr_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_07ba_od25_0 :
    m7hbbr_07ba_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_1 :
    m7hbbr_07ba_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_2 :
    m7hbbr_07ba_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_3 :
    m7hbbr_07ba_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_4 :
    m7hbbr_07ba_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_5 :
    m7hbbr_07ba_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_6 :
    m7hbbr_07ba_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_7 :
    m7hbbr_07ba_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_8 :
    m7hbbr_07ba_odBoxOk 25
      ⟨119, 123, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_9 :
    m7hbbr_07ba_odBoxOk 25
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_10 :
    m7hbbr_07ba_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_11 :
    m7hbbr_07ba_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_12 :
    m7hbbr_07ba_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_13 :
    m7hbbr_07ba_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_14 :
    m7hbbr_07ba_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_15 :
    m7hbbr_07ba_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_16 :
    m7hbbr_07ba_odBoxOk 25
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_17 :
    m7hbbr_07ba_odBoxOk 25
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_18 :
    m7hbbr_07ba_odBoxOk 25
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_19 :
    m7hbbr_07ba_odBoxOk 25
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_20 :
    m7hbbr_07ba_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 25
      48 1 26 1 m7hbbr_07ba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od25_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od26_0 :
    m7hbbr_07ba_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_1 :
    m7hbbr_07ba_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_2 :
    m7hbbr_07ba_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_3 :
    m7hbbr_07ba_odBoxOk 26
      ⟨57, 59, 2, 20, 15, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_4 :
    m7hbbr_07ba_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_5 :
    m7hbbr_07ba_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_6 :
    m7hbbr_07ba_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_7 :
    m7hbbr_07ba_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_8 :
    m7hbbr_07ba_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_9 :
    m7hbbr_07ba_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_10 :
    m7hbbr_07ba_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_11 :
    m7hbbr_07ba_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_12 :
    m7hbbr_07ba_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_13 :
    m7hbbr_07ba_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_14 :
    m7hbbr_07ba_odBoxOk 26
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_15 :
    m7hbbr_07ba_odBoxOk 26
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_16 :
    m7hbbr_07ba_odBoxOk 26
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_17 :
    m7hbbr_07ba_odBoxOk 26
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_18 :
    m7hbbr_07ba_odBoxOk 26
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_19 :
    m7hbbr_07ba_odBoxOk 26
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_20 :
    m7hbbr_07ba_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 26
      48 1 27 1 m7hbbr_07ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od26_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od27_0 :
    m7hbbr_07ba_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_1 :
    m7hbbr_07ba_odBoxOk 27
      ⟨57, 58, 2, 20, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_2 :
    m7hbbr_07ba_odBoxOk 27
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_3 :
    m7hbbr_07ba_odBoxOk 27
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_4 :
    m7hbbr_07ba_odBoxOk 27
      ⟨30, 31, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_5 :
    m7hbbr_07ba_odBoxOk 27
      ⟨31, 32, 1, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_6 :
    m7hbbr_07ba_odBoxOk 27
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_7 :
    m7hbbr_07ba_odBoxOk 27
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_8 :
    m7hbbr_07ba_odBoxOk 27
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_9 :
    m7hbbr_07ba_odBoxOk 27
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_10 :
    m7hbbr_07ba_odBoxOk 27
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_11 :
    m7hbbr_07ba_odBoxOk 27
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_12 :
    m7hbbr_07ba_odBoxOk 27
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_13 :
    m7hbbr_07ba_odBoxOk 27
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_14 :
    m7hbbr_07ba_odBoxOk 27
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_15 :
    m7hbbr_07ba_odBoxOk 27
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_16 :
    m7hbbr_07ba_odBoxOk 27
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_17 :
    m7hbbr_07ba_odBoxOk 27
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 27
      48 1 28 1 m7hbbr_07ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od27_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od28_0 :
    m7hbbr_07ba_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_1 :
    m7hbbr_07ba_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_2 :
    m7hbbr_07ba_odBoxOk 28
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_3 :
    m7hbbr_07ba_odBoxOk 28
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_4 :
    m7hbbr_07ba_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_5 :
    m7hbbr_07ba_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_6 :
    m7hbbr_07ba_odBoxOk 28
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_7 :
    m7hbbr_07ba_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_8 :
    m7hbbr_07ba_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_9 :
    m7hbbr_07ba_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_10 :
    m7hbbr_07ba_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_11 :
    m7hbbr_07ba_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_12 :
    m7hbbr_07ba_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_13 :
    m7hbbr_07ba_odBoxOk 28
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_14 :
    m7hbbr_07ba_odBoxOk 28
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_15 :
    m7hbbr_07ba_odBoxOk 28
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_16 :
    m7hbbr_07ba_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_17 :
    m7hbbr_07ba_odBoxOk 28
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_18 :
    m7hbbr_07ba_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 28
      48 1 29 1 m7hbbr_07ba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od28_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od29_0 :
    m7hbbr_07ba_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_1 :
    m7hbbr_07ba_odBoxOk 29
      ⟨61, 62, 2, 18, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_2 :
    m7hbbr_07ba_odBoxOk 29
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_3 :
    m7hbbr_07ba_odBoxOk 29
      ⟨63, 65, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_4 :
    m7hbbr_07ba_odBoxOk 29
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_5 :
    m7hbbr_07ba_odBoxOk 29
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_6 :
    m7hbbr_07ba_odBoxOk 29
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_7 :
    m7hbbr_07ba_odBoxOk 29
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_8 :
    m7hbbr_07ba_odBoxOk 29
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_9 :
    m7hbbr_07ba_odBoxOk 29
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_10 :
    m7hbbr_07ba_odBoxOk 29
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_11 :
    m7hbbr_07ba_odBoxOk 29
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_12 :
    m7hbbr_07ba_odBoxOk 29
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_13 :
    m7hbbr_07ba_odBoxOk 29
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_14 :
    m7hbbr_07ba_odBoxOk 29
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_15 :
    m7hbbr_07ba_odBoxOk 29
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 29
      48 1 30 1 m7hbbr_07ba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od29_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od30_0 :
    m7hbbr_07ba_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_1 :
    m7hbbr_07ba_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_2 :
    m7hbbr_07ba_odBoxOk 30
      ⟨32, 33, 1, 16, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_3 :
    m7hbbr_07ba_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_4 :
    m7hbbr_07ba_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_5 :
    m7hbbr_07ba_odBoxOk 30
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_6 :
    m7hbbr_07ba_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_7 :
    m7hbbr_07ba_odBoxOk 30
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_8 :
    m7hbbr_07ba_odBoxOk 30
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_9 :
    m7hbbr_07ba_odBoxOk 30
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_10 :
    m7hbbr_07ba_odBoxOk 30
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_11 :
    m7hbbr_07ba_odBoxOk 30
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_12 :
    m7hbbr_07ba_odBoxOk 30
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_13 :
    m7hbbr_07ba_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_14 :
    m7hbbr_07ba_odBoxOk 30
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_15 :
    m7hbbr_07ba_odBoxOk 30
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 30
      48 1 31 1 m7hbbr_07ba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od30_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od31_0 :
    m7hbbr_07ba_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_1 :
    m7hbbr_07ba_odBoxOk 31
      ⟨65, 66, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_2 :
    m7hbbr_07ba_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_3 :
    m7hbbr_07ba_odBoxOk 31
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_4 :
    m7hbbr_07ba_odBoxOk 31
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_5 :
    m7hbbr_07ba_odBoxOk 31
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_6 :
    m7hbbr_07ba_odBoxOk 31
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_7 :
    m7hbbr_07ba_odBoxOk 31
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_8 :
    m7hbbr_07ba_odBoxOk 31
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_9 :
    m7hbbr_07ba_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_10 :
    m7hbbr_07ba_odBoxOk 31
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_11 :
    m7hbbr_07ba_odBoxOk 31
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_12 :
    m7hbbr_07ba_odBoxOk 31
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_13 :
    m7hbbr_07ba_odBoxOk 31
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_14 :
    m7hbbr_07ba_odBoxOk 31
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 31
      48 1 32 1 m7hbbr_07ba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od31_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od32_0 :
    m7hbbr_07ba_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_1 :
    m7hbbr_07ba_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_2 :
    m7hbbr_07ba_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_3 :
    m7hbbr_07ba_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_4 :
    m7hbbr_07ba_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_5 :
    m7hbbr_07ba_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_6 :
    m7hbbr_07ba_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_7 :
    m7hbbr_07ba_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_8 :
    m7hbbr_07ba_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_9 :
    m7hbbr_07ba_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_10 :
    m7hbbr_07ba_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_11 :
    m7hbbr_07ba_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_12 :
    m7hbbr_07ba_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_13 :
    m7hbbr_07ba_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 32
      48 1 33 1 m7hbbr_07ba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od33_0 :
    m7hbbr_07ba_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_1 :
    m7hbbr_07ba_odBoxOk 33
      ⟨69, 70, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_2 :
    m7hbbr_07ba_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_3 :
    m7hbbr_07ba_odBoxOk 33
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_4 :
    m7hbbr_07ba_odBoxOk 33
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_5 :
    m7hbbr_07ba_odBoxOk 33
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_6 :
    m7hbbr_07ba_odBoxOk 33
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_7 :
    m7hbbr_07ba_odBoxOk 33
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_8 :
    m7hbbr_07ba_odBoxOk 33
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_9 :
    m7hbbr_07ba_odBoxOk 33
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_10 :
    m7hbbr_07ba_odBoxOk 33
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_11 :
    m7hbbr_07ba_odBoxOk 33
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_12 :
    m7hbbr_07ba_odBoxOk 33
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_13 :
    m7hbbr_07ba_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 33
      48 1 34 1 m7hbbr_07ba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od33_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od34_0 :
    m7hbbr_07ba_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_1 :
    m7hbbr_07ba_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_2 :
    m7hbbr_07ba_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_3 :
    m7hbbr_07ba_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_4 :
    m7hbbr_07ba_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_5 :
    m7hbbr_07ba_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_6 :
    m7hbbr_07ba_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_7 :
    m7hbbr_07ba_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_8 :
    m7hbbr_07ba_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_9 :
    m7hbbr_07ba_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_10 :
    m7hbbr_07ba_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_11 :
    m7hbbr_07ba_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 34
      48 1 35 1 m7hbbr_07ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od35_0 :
    m7hbbr_07ba_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_1 :
    m7hbbr_07ba_odBoxOk 35
      ⟨73, 74, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_2 :
    m7hbbr_07ba_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_3 :
    m7hbbr_07ba_odBoxOk 35
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_4 :
    m7hbbr_07ba_odBoxOk 35
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_5 :
    m7hbbr_07ba_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_6 :
    m7hbbr_07ba_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_7 :
    m7hbbr_07ba_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_8 :
    m7hbbr_07ba_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_9 :
    m7hbbr_07ba_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_10 :
    m7hbbr_07ba_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_11 :
    m7hbbr_07ba_odBoxOk 35
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_12 :
    m7hbbr_07ba_odBoxOk 35
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 35
      48 1 36 1 m7hbbr_07ba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od36_0 :
    m7hbbr_07ba_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_1 :
    m7hbbr_07ba_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_2 :
    m7hbbr_07ba_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_3 :
    m7hbbr_07ba_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_4 :
    m7hbbr_07ba_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_5 :
    m7hbbr_07ba_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_6 :
    m7hbbr_07ba_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_7 :
    m7hbbr_07ba_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_8 :
    m7hbbr_07ba_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_9 :
    m7hbbr_07ba_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 36
      48 1 37 1 m7hbbr_07ba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od36_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od37_0 :
    m7hbbr_07ba_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_1 :
    m7hbbr_07ba_odBoxOk 37
      ⟨77, 78, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_2 :
    m7hbbr_07ba_odBoxOk 37
      ⟨39, 40, 1, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_3 :
    m7hbbr_07ba_odBoxOk 37
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_4 :
    m7hbbr_07ba_odBoxOk 37
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_5 :
    m7hbbr_07ba_odBoxOk 37
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_6 :
    m7hbbr_07ba_odBoxOk 37
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_7 :
    m7hbbr_07ba_odBoxOk 37
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_8 :
    m7hbbr_07ba_odBoxOk 37
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_9 :
    m7hbbr_07ba_odBoxOk 37
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_10 :
    m7hbbr_07ba_odBoxOk 37
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 37
      48 1 38 1 m7hbbr_07ba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od38_0 :
    m7hbbr_07ba_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_1 :
    m7hbbr_07ba_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_2 :
    m7hbbr_07ba_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_3 :
    m7hbbr_07ba_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_4 :
    m7hbbr_07ba_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_5 :
    m7hbbr_07ba_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_6 :
    m7hbbr_07ba_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_7 :
    m7hbbr_07ba_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 38
      48 1 39 1 m7hbbr_07ba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od38_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od39_0 :
    m7hbbr_07ba_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_1 :
    m7hbbr_07ba_odBoxOk 39
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_2 :
    m7hbbr_07ba_odBoxOk 39
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_3 :
    m7hbbr_07ba_odBoxOk 39
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_4 :
    m7hbbr_07ba_odBoxOk 39
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_5 :
    m7hbbr_07ba_odBoxOk 39
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_6 :
    m7hbbr_07ba_odBoxOk 39
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_7 :
    m7hbbr_07ba_odBoxOk 39
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_8 :
    m7hbbr_07ba_odBoxOk 39
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 39
      48 1 40 1 m7hbbr_07ba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od40_0 :
    m7hbbr_07ba_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_1 :
    m7hbbr_07ba_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_2 :
    m7hbbr_07ba_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_3 :
    m7hbbr_07ba_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_4 :
    m7hbbr_07ba_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_5 :
    m7hbbr_07ba_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_6 :
    m7hbbr_07ba_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 40
      48 1 41 1 m7hbbr_07ba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od41_0 :
    m7hbbr_07ba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_1 :
    m7hbbr_07ba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_2 :
    m7hbbr_07ba_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_3 :
    m7hbbr_07ba_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_4 :
    m7hbbr_07ba_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_5 :
    m7hbbr_07ba_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_6 :
    m7hbbr_07ba_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 41
      48 1 42 1 m7hbbr_07ba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od42_0 :
    m7hbbr_07ba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od42_1 :
    m7hbbr_07ba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od42_2 :
    m7hbbr_07ba_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od42_3 :
    m7hbbr_07ba_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od42_4 :
    m7hbbr_07ba_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od42_5 :
    m7hbbr_07ba_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 42
      48 1 43 1 m7hbbr_07ba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od43_0 :
    m7hbbr_07ba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od43_1 :
    m7hbbr_07ba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od43_2 :
    m7hbbr_07ba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od43_3 :
    m7hbbr_07ba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od43_4 :
    m7hbbr_07ba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 43
      48 1 44 1 m7hbbr_07ba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od44_0 :
    m7hbbr_07ba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od44_1 :
    m7hbbr_07ba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od44_2 :
    m7hbbr_07ba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od44_3 :
    m7hbbr_07ba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 44
      48 1 45 1 m7hbbr_07ba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od45_0 :
    m7hbbr_07ba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od45_1 :
    m7hbbr_07ba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od45_2 :
    m7hbbr_07ba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 45
      48 1 46 1 m7hbbr_07ba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_od46_0 :
    m7hbbr_07ba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od46_1 :
    m7hbbr_07ba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07ba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000 46
      48 1 47 1 m7hbbr_07ba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07ba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_07ba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m7hbbr_07ba_pPos m7hbbr_07ba_pNeg m7hbbr_07ba_pPosCol m7hbbr_07ba_pNegCol
      32936 32960 88230 88275 64000
      48 1 m7hbbr_07ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m7hbbr_07ba_od0_ok
  | 1 => exact m7hbbr_07ba_od1_ok
  | 2 => exact m7hbbr_07ba_od2_ok
  | 3 => exact m7hbbr_07ba_od3_ok
  | 4 => exact m7hbbr_07ba_od4_ok
  | 5 => exact m7hbbr_07ba_od5_ok
  | 6 => exact m7hbbr_07ba_od6_ok
  | 7 => exact m7hbbr_07ba_od7_ok
  | 8 => exact m7hbbr_07ba_od8_ok
  | 9 => exact m7hbbr_07ba_od9_ok
  | 10 => exact m7hbbr_07ba_od10_ok
  | 11 => exact m7hbbr_07ba_od11_ok
  | 12 => exact m7hbbr_07ba_od12_ok
  | 13 => exact m7hbbr_07ba_od13_ok
  | 14 => exact m7hbbr_07ba_od14_ok
  | 15 => exact m7hbbr_07ba_od15_ok
  | 16 => exact m7hbbr_07ba_od16_ok
  | 17 => exact m7hbbr_07ba_od17_ok
  | 18 => exact m7hbbr_07ba_od18_ok
  | 19 => exact m7hbbr_07ba_od19_ok
  | 20 => exact m7hbbr_07ba_od20_ok
  | 21 => exact m7hbbr_07ba_od21_ok
  | 22 => exact m7hbbr_07ba_od22_ok
  | 23 => exact m7hbbr_07ba_od23_ok
  | 24 => exact m7hbbr_07ba_od24_ok
  | 25 => exact m7hbbr_07ba_od25_ok
  | 26 => exact m7hbbr_07ba_od26_ok
  | 27 => exact m7hbbr_07ba_od27_ok
  | 28 => exact m7hbbr_07ba_od28_ok
  | 29 => exact m7hbbr_07ba_od29_ok
  | 30 => exact m7hbbr_07ba_od30_ok
  | 31 => exact m7hbbr_07ba_od31_ok
  | 32 => exact m7hbbr_07ba_od32_ok
  | 33 => exact m7hbbr_07ba_od33_ok
  | 34 => exact m7hbbr_07ba_od34_ok
  | 35 => exact m7hbbr_07ba_od35_ok
  | 36 => exact m7hbbr_07ba_od36_ok
  | 37 => exact m7hbbr_07ba_od37_ok
  | 38 => exact m7hbbr_07ba_od38_ok
  | 39 => exact m7hbbr_07ba_od39_ok
  | 40 => exact m7hbbr_07ba_od40_ok
  | 41 => exact m7hbbr_07ba_od41_ok
  | 42 => exact m7hbbr_07ba_od42_ok
  | 43 => exact m7hbbr_07ba_od43_ok
  | 44 => exact m7hbbr_07ba_od44_ok
  | 45 => exact m7hbbr_07ba_od45_ok
  | 46 => exact m7hbbr_07ba_od46_ok
  | _ + 47 => simp [m7hbbr_07ba_oddSpins] at hℓ

theorem m7hbbr_07ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (32936 : ℝ) / 64000 ≤ ds) (hs1 : ds ≤ (32960 : ℝ) / 64000)
    (he0 : (88230 : ℝ) / 64000 ≤ de) (he1 : de ≤ (88275 : ℝ) / 64000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7hbbr_07ba_excluded_of_cont
    m7hbbr_07ba_even_ok
    m7hbbr_07ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
