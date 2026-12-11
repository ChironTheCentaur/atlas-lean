/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204aOdd10

/-!
# Mixed Odd (Final) for `[0.516,0.5165]x[1.406,1.4065]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..46]` for `m9t12_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04a_od18_0 :
    m9t12_04a_odBoxOk 18
      ⟨38, 39, 2, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_1 :
    m9t12_04a_odBoxOk 18
      ⟨39, 40, 2, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_2 :
    m9t12_04a_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_3 :
    m9t12_04a_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_4 :
    m9t12_04a_odBoxOk 18
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_5 :
    m9t12_04a_odBoxOk 18
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_6 :
    m9t12_04a_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_7 :
    m9t12_04a_odBoxOk 18
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_8 :
    m9t12_04a_odBoxOk 18
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_9 :
    m9t12_04a_odBoxOk 18
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_10 :
    m9t12_04a_odBoxOk 18
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_11 :
    m9t12_04a_odBoxOk 18
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_12 :
    m9t12_04a_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_13 :
    m9t12_04a_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_14 :
    m9t12_04a_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_15 :
    m9t12_04a_odBoxOk 18
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_16 :
    m9t12_04a_odBoxOk 18
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_17 :
    m9t12_04a_odBoxOk 18
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_18 :
    m9t12_04a_odBoxOk 18
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_19 :
    m9t12_04a_odBoxOk 18
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_20 :
    m9t12_04a_odBoxOk 18
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_21 :
    m9t12_04a_odBoxOk 18
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_22 :
    m9t12_04a_odBoxOk 18
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 18
      48 1 19 1 m9t12_04a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od18_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od19_0 :
    m9t12_04a_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_1 :
    m9t12_04a_odBoxOk 19
      ⟨41, 42, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_2 :
    m9t12_04a_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_3 :
    m9t12_04a_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_4 :
    m9t12_04a_odBoxOk 19
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_5 :
    m9t12_04a_odBoxOk 19
      ⟨45, 47, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_6 :
    m9t12_04a_odBoxOk 19
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_7 :
    m9t12_04a_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_8 :
    m9t12_04a_odBoxOk 19
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_9 :
    m9t12_04a_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_10 :
    m9t12_04a_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_11 :
    m9t12_04a_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_12 :
    m9t12_04a_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_13 :
    m9t12_04a_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_14 :
    m9t12_04a_odBoxOk 19
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_15 :
    m9t12_04a_odBoxOk 19
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_16 :
    m9t12_04a_odBoxOk 19
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_17 :
    m9t12_04a_odBoxOk 19
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_18 :
    m9t12_04a_odBoxOk 19
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_19 :
    m9t12_04a_odBoxOk 19
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_20 :
    m9t12_04a_odBoxOk 19
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_21 :
    m9t12_04a_odBoxOk 19
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 19
      48 1 20 1 m9t12_04a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od19_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od20_0 :
    m9t12_04a_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_1 :
    m9t12_04a_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_2 :
    m9t12_04a_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_3 :
    m9t12_04a_odBoxOk 20
      ⟨45, 47, 2, 26, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_4 :
    m9t12_04a_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_5 :
    m9t12_04a_odBoxOk 20
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_6 :
    m9t12_04a_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_7 :
    m9t12_04a_odBoxOk 20
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_8 :
    m9t12_04a_odBoxOk 20
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_9 :
    m9t12_04a_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_10 :
    m9t12_04a_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_11 :
    m9t12_04a_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_12 :
    m9t12_04a_odBoxOk 20
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_13 :
    m9t12_04a_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_14 :
    m9t12_04a_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_15 :
    m9t12_04a_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_16 :
    m9t12_04a_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_17 :
    m9t12_04a_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_18 :
    m9t12_04a_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_19 :
    m9t12_04a_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 20
      48 1 21 1 m9t12_04a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od20_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od21_0 :
    m9t12_04a_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_1 :
    m9t12_04a_odBoxOk 21
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_2 :
    m9t12_04a_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_3 :
    m9t12_04a_odBoxOk 21
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_4 :
    m9t12_04a_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_5 :
    m9t12_04a_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_6 :
    m9t12_04a_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_7 :
    m9t12_04a_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_8 :
    m9t12_04a_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_9 :
    m9t12_04a_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_10 :
    m9t12_04a_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_11 :
    m9t12_04a_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_12 :
    m9t12_04a_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_13 :
    m9t12_04a_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_14 :
    m9t12_04a_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_15 :
    m9t12_04a_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_16 :
    m9t12_04a_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_17 :
    m9t12_04a_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_18 :
    m9t12_04a_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_19 :
    m9t12_04a_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 21
      48 1 22 1 m9t12_04a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od21_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od22_0 :
    m9t12_04a_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_1 :
    m9t12_04a_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_2 :
    m9t12_04a_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_3 :
    m9t12_04a_odBoxOk 22
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_4 :
    m9t12_04a_odBoxOk 22
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_5 :
    m9t12_04a_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_6 :
    m9t12_04a_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_7 :
    m9t12_04a_odBoxOk 22
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_8 :
    m9t12_04a_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_9 :
    m9t12_04a_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_10 :
    m9t12_04a_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_11 :
    m9t12_04a_odBoxOk 22
      ⟨65, 69, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_12 :
    m9t12_04a_odBoxOk 22
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_13 :
    m9t12_04a_odBoxOk 22
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_14 :
    m9t12_04a_odBoxOk 22
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_15 :
    m9t12_04a_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_16 :
    m9t12_04a_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_17 :
    m9t12_04a_odBoxOk 22
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 22
      48 1 23 1 m9t12_04a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od22_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od23_0 :
    m9t12_04a_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_1 :
    m9t12_04a_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_2 :
    m9t12_04a_odBoxOk 23
      ⟨25, 26, 1, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_3 :
    m9t12_04a_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_4 :
    m9t12_04a_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_5 :
    m9t12_04a_odBoxOk 23
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_6 :
    m9t12_04a_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_7 :
    m9t12_04a_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_8 :
    m9t12_04a_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_9 :
    m9t12_04a_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_10 :
    m9t12_04a_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_11 :
    m9t12_04a_odBoxOk 23
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_12 :
    m9t12_04a_odBoxOk 23
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_13 :
    m9t12_04a_odBoxOk 23
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_14 :
    m9t12_04a_odBoxOk 23
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_15 :
    m9t12_04a_odBoxOk 23
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_16 :
    m9t12_04a_odBoxOk 23
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_17 :
    m9t12_04a_odBoxOk 23
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 23
      48 1 24 1 m9t12_04a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od23_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od24_0 :
    m9t12_04a_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_1 :
    m9t12_04a_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_2 :
    m9t12_04a_odBoxOk 24
      ⟨26, 27, 1, 22, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_3 :
    m9t12_04a_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_4 :
    m9t12_04a_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_5 :
    m9t12_04a_odBoxOk 24
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_6 :
    m9t12_04a_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_7 :
    m9t12_04a_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_8 :
    m9t12_04a_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_9 :
    m9t12_04a_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_10 :
    m9t12_04a_odBoxOk 24
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_11 :
    m9t12_04a_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_12 :
    m9t12_04a_odBoxOk 24
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_13 :
    m9t12_04a_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_14 :
    m9t12_04a_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_15 :
    m9t12_04a_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_16 :
    m9t12_04a_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 24
      48 1 25 1 m9t12_04a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od24_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od25_0 :
    m9t12_04a_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_1 :
    m9t12_04a_odBoxOk 25
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_2 :
    m9t12_04a_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_3 :
    m9t12_04a_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_4 :
    m9t12_04a_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_5 :
    m9t12_04a_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_6 :
    m9t12_04a_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_7 :
    m9t12_04a_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_8 :
    m9t12_04a_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_9 :
    m9t12_04a_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_10 :
    m9t12_04a_odBoxOk 25
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_11 :
    m9t12_04a_odBoxOk 25
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_12 :
    m9t12_04a_odBoxOk 25
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_13 :
    m9t12_04a_odBoxOk 25
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_14 :
    m9t12_04a_odBoxOk 25
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_15 :
    m9t12_04a_odBoxOk 25
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_16 :
    m9t12_04a_odBoxOk 25
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 25
      48 1 26 1 m9t12_04a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od25_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od26_0 :
    m9t12_04a_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_1 :
    m9t12_04a_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_2 :
    m9t12_04a_odBoxOk 26
      ⟨28, 29, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_3 :
    m9t12_04a_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_4 :
    m9t12_04a_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_5 :
    m9t12_04a_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_6 :
    m9t12_04a_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_7 :
    m9t12_04a_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_8 :
    m9t12_04a_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_9 :
    m9t12_04a_odBoxOk 26
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_10 :
    m9t12_04a_odBoxOk 26
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_11 :
    m9t12_04a_odBoxOk 26
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_12 :
    m9t12_04a_odBoxOk 26
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_13 :
    m9t12_04a_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_14 :
    m9t12_04a_odBoxOk 26
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 26
      48 1 27 1 m9t12_04a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od26_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od27_0 :
    m9t12_04a_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_1 :
    m9t12_04a_odBoxOk 27
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_2 :
    m9t12_04a_odBoxOk 27
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_3 :
    m9t12_04a_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_4 :
    m9t12_04a_odBoxOk 27
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_5 :
    m9t12_04a_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_6 :
    m9t12_04a_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_7 :
    m9t12_04a_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_8 :
    m9t12_04a_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_9 :
    m9t12_04a_odBoxOk 27
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_10 :
    m9t12_04a_odBoxOk 27
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_11 :
    m9t12_04a_odBoxOk 27
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_12 :
    m9t12_04a_odBoxOk 27
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_13 :
    m9t12_04a_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_14 :
    m9t12_04a_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 27
      48 1 28 1 m9t12_04a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od27_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od28_0 :
    m9t12_04a_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_1 :
    m9t12_04a_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_2 :
    m9t12_04a_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_3 :
    m9t12_04a_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_4 :
    m9t12_04a_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_5 :
    m9t12_04a_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_6 :
    m9t12_04a_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_7 :
    m9t12_04a_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_8 :
    m9t12_04a_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_9 :
    m9t12_04a_odBoxOk 28
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_10 :
    m9t12_04a_odBoxOk 28
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_11 :
    m9t12_04a_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_12 :
    m9t12_04a_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_13 :
    m9t12_04a_odBoxOk 28
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 28
      48 1 29 1 m9t12_04a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od28_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od29_0 :
    m9t12_04a_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_1 :
    m9t12_04a_odBoxOk 29
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_2 :
    m9t12_04a_odBoxOk 29
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_3 :
    m9t12_04a_odBoxOk 29
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_4 :
    m9t12_04a_odBoxOk 29
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_5 :
    m9t12_04a_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_6 :
    m9t12_04a_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_7 :
    m9t12_04a_odBoxOk 29
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_8 :
    m9t12_04a_odBoxOk 29
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_9 :
    m9t12_04a_odBoxOk 29
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_10 :
    m9t12_04a_odBoxOk 29
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_11 :
    m9t12_04a_odBoxOk 29
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_12 :
    m9t12_04a_odBoxOk 29
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_13 :
    m9t12_04a_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 29
      48 1 30 1 m9t12_04a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od29_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od30_0 :
    m9t12_04a_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_1 :
    m9t12_04a_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_2 :
    m9t12_04a_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_3 :
    m9t12_04a_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_4 :
    m9t12_04a_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_5 :
    m9t12_04a_odBoxOk 30
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_6 :
    m9t12_04a_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_7 :
    m9t12_04a_odBoxOk 30
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_8 :
    m9t12_04a_odBoxOk 30
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_9 :
    m9t12_04a_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_10 :
    m9t12_04a_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_11 :
    m9t12_04a_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_12 :
    m9t12_04a_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 30
      48 1 31 1 m9t12_04a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od30_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od31_0 :
    m9t12_04a_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_1 :
    m9t12_04a_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_2 :
    m9t12_04a_odBoxOk 31
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_3 :
    m9t12_04a_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_4 :
    m9t12_04a_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_5 :
    m9t12_04a_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_6 :
    m9t12_04a_odBoxOk 31
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_7 :
    m9t12_04a_odBoxOk 31
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_8 :
    m9t12_04a_odBoxOk 31
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_9 :
    m9t12_04a_odBoxOk 31
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_10 :
    m9t12_04a_odBoxOk 31
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_11 :
    m9t12_04a_odBoxOk 31
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 31
      48 1 32 1 m9t12_04a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od31_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od32_0 :
    m9t12_04a_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_1 :
    m9t12_04a_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_2 :
    m9t12_04a_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_3 :
    m9t12_04a_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_4 :
    m9t12_04a_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_5 :
    m9t12_04a_odBoxOk 32
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_6 :
    m9t12_04a_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_7 :
    m9t12_04a_odBoxOk 32
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_8 :
    m9t12_04a_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_9 :
    m9t12_04a_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_10 :
    m9t12_04a_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_11 :
    m9t12_04a_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 32
      48 1 33 1 m9t12_04a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od32_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od33_0 :
    m9t12_04a_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_1 :
    m9t12_04a_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_2 :
    m9t12_04a_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_3 :
    m9t12_04a_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_4 :
    m9t12_04a_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_5 :
    m9t12_04a_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_6 :
    m9t12_04a_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_7 :
    m9t12_04a_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_8 :
    m9t12_04a_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_9 :
    m9t12_04a_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 33
      48 1 34 1 m9t12_04a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od33_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od34_0 :
    m9t12_04a_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_1 :
    m9t12_04a_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_2 :
    m9t12_04a_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_3 :
    m9t12_04a_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_4 :
    m9t12_04a_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_5 :
    m9t12_04a_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_6 :
    m9t12_04a_odBoxOk 34
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_7 :
    m9t12_04a_odBoxOk 34
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_8 :
    m9t12_04a_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_9 :
    m9t12_04a_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 34
      48 1 35 1 m9t12_04a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od34_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od35_0 :
    m9t12_04a_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_1 :
    m9t12_04a_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_2 :
    m9t12_04a_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_3 :
    m9t12_04a_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_4 :
    m9t12_04a_odBoxOk 35
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_5 :
    m9t12_04a_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_6 :
    m9t12_04a_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_7 :
    m9t12_04a_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_8 :
    m9t12_04a_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 35
      48 1 36 1 m9t12_04a_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od35_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od36_0 :
    m9t12_04a_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_1 :
    m9t12_04a_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_2 :
    m9t12_04a_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_3 :
    m9t12_04a_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_4 :
    m9t12_04a_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_5 :
    m9t12_04a_odBoxOk 36
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_6 :
    m9t12_04a_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_7 :
    m9t12_04a_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_8 :
    m9t12_04a_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 36
      48 1 37 1 m9t12_04a_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od36_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od37_0 :
    m9t12_04a_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_1 :
    m9t12_04a_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_2 :
    m9t12_04a_odBoxOk 37
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_3 :
    m9t12_04a_odBoxOk 37
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_4 :
    m9t12_04a_odBoxOk 37
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_5 :
    m9t12_04a_odBoxOk 37
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_6 :
    m9t12_04a_odBoxOk 37
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 37
      48 1 38 1 m9t12_04a_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od37_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od38_0 :
    m9t12_04a_odBoxOk 38
      ⟨78, 79, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_1 :
    m9t12_04a_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_2 :
    m9t12_04a_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_3 :
    m9t12_04a_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_4 :
    m9t12_04a_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_5 :
    m9t12_04a_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_6 :
    m9t12_04a_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 38
      48 1 39 1 m9t12_04a_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od38_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od39_0 :
    m9t12_04a_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od39_1 :
    m9t12_04a_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od39_2 :
    m9t12_04a_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od39_3 :
    m9t12_04a_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od39_4 :
    m9t12_04a_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od39_5 :
    m9t12_04a_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 39
      48 1 40 1 m9t12_04a_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od39_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od40_0 :
    m9t12_04a_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od40_1 :
    m9t12_04a_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od40_2 :
    m9t12_04a_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od40_3 :
    m9t12_04a_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od40_4 :
    m9t12_04a_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od40_5 :
    m9t12_04a_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 40
      48 1 41 1 m9t12_04a_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od41_0 :
    m9t12_04a_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od41_1 :
    m9t12_04a_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od41_2 :
    m9t12_04a_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od41_3 :
    m9t12_04a_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od41_4 :
    m9t12_04a_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 41
      48 1 42 1 m9t12_04a_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od41_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od42_0 :
    m9t12_04a_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od42_1 :
    m9t12_04a_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od42_2 :
    m9t12_04a_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od42_3 :
    m9t12_04a_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od42_4 :
    m9t12_04a_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 42
      48 1 43 1 m9t12_04a_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od43_0 :
    m9t12_04a_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od43_1 :
    m9t12_04a_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od43_2 :
    m9t12_04a_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od43_3 :
    m9t12_04a_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 43
      48 1 44 1 m9t12_04a_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od43_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od44_0 :
    m9t12_04a_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od44_1 :
    m9t12_04a_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od44_2 :
    m9t12_04a_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od44_3 :
    m9t12_04a_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 44
      48 1 45 1 m9t12_04a_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od45_0 :
    m9t12_04a_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od45_1 :
    m9t12_04a_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od45_2 :
    m9t12_04a_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 45
      48 1 46 1 m9t12_04a_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_od46_0 :
    m9t12_04a_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od46_1 :
    m9t12_04a_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04a_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000 46
      48 1 47 1 m9t12_04a_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04a_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04a_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t12_04a_pPos m9t12_04a_pNeg m9t12_04a_pPosCol m9t12_04a_pNegCol
      1032 1033 2812 2813 2000
      48 1 m9t12_04a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t12_04a_od0_ok
  | 1 => exact m9t12_04a_od1_ok
  | 2 => exact m9t12_04a_od2_ok
  | 3 => exact m9t12_04a_od3_ok
  | 4 => exact m9t12_04a_od4_ok
  | 5 => exact m9t12_04a_od5_ok
  | 6 => exact m9t12_04a_od6_ok
  | 7 => exact m9t12_04a_od7_ok
  | 8 => exact m9t12_04a_od8_ok
  | 9 => exact m9t12_04a_od9_ok
  | 10 => exact m9t12_04a_od10_ok
  | 11 => exact m9t12_04a_od11_ok
  | 12 => exact m9t12_04a_od12_ok
  | 13 => exact m9t12_04a_od13_ok
  | 14 => exact m9t12_04a_od14_ok
  | 15 => exact m9t12_04a_od15_ok
  | 16 => exact m9t12_04a_od16_ok
  | 17 => exact m9t12_04a_od17_ok
  | 18 => exact m9t12_04a_od18_ok
  | 19 => exact m9t12_04a_od19_ok
  | 20 => exact m9t12_04a_od20_ok
  | 21 => exact m9t12_04a_od21_ok
  | 22 => exact m9t12_04a_od22_ok
  | 23 => exact m9t12_04a_od23_ok
  | 24 => exact m9t12_04a_od24_ok
  | 25 => exact m9t12_04a_od25_ok
  | 26 => exact m9t12_04a_od26_ok
  | 27 => exact m9t12_04a_od27_ok
  | 28 => exact m9t12_04a_od28_ok
  | 29 => exact m9t12_04a_od29_ok
  | 30 => exact m9t12_04a_od30_ok
  | 31 => exact m9t12_04a_od31_ok
  | 32 => exact m9t12_04a_od32_ok
  | 33 => exact m9t12_04a_od33_ok
  | 34 => exact m9t12_04a_od34_ok
  | 35 => exact m9t12_04a_od35_ok
  | 36 => exact m9t12_04a_od36_ok
  | 37 => exact m9t12_04a_od37_ok
  | 38 => exact m9t12_04a_od38_ok
  | 39 => exact m9t12_04a_od39_ok
  | 40 => exact m9t12_04a_od40_ok
  | 41 => exact m9t12_04a_od41_ok
  | 42 => exact m9t12_04a_od42_ok
  | 43 => exact m9t12_04a_od43_ok
  | 44 => exact m9t12_04a_od44_ok
  | 45 => exact m9t12_04a_od45_ok
  | 46 => exact m9t12_04a_od46_ok
  | _ + 47 => simp [m9t12_04a_oddSpins] at hℓ

theorem m9t12_04a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1032 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1033 : ℝ) / 2000)
    (he0 : (2812 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2813 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t12_04a_excluded_of_cont
    m9t12_04a_even_ok
    m9t12_04a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
