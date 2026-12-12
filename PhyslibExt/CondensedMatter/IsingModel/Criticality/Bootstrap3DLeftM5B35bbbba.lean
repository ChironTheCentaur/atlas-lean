/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaOdd11

/-!
# Mixed Odd (Final) for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..46]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_od20_0 :
    m5b_35bbbba_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_1 :
    m5b_35bbbba_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_2 :
    m5b_35bbbba_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_3 :
    m5b_35bbbba_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_4 :
    m5b_35bbbba_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_5 :
    m5b_35bbbba_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_6 :
    m5b_35bbbba_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_7 :
    m5b_35bbbba_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_8 :
    m5b_35bbbba_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_9 :
    m5b_35bbbba_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_10 :
    m5b_35bbbba_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_11 :
    m5b_35bbbba_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_12 :
    m5b_35bbbba_odBoxOk 20
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_13 :
    m5b_35bbbba_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_14 :
    m5b_35bbbba_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_15 :
    m5b_35bbbba_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_16 :
    m5b_35bbbba_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_17 :
    m5b_35bbbba_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_18 :
    m5b_35bbbba_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_19 :
    m5b_35bbbba_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 20
      48 1 21 1 m5b_35bbbba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od20_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od21_0 :
    m5b_35bbbba_odBoxOk 21
      ⟨44, 45, 2, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_1 :
    m5b_35bbbba_odBoxOk 21
      ⟨45, 46, 2, 26, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_2 :
    m5b_35bbbba_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_3 :
    m5b_35bbbba_odBoxOk 21
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_4 :
    m5b_35bbbba_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_5 :
    m5b_35bbbba_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_6 :
    m5b_35bbbba_odBoxOk 21
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_7 :
    m5b_35bbbba_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_8 :
    m5b_35bbbba_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_9 :
    m5b_35bbbba_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_10 :
    m5b_35bbbba_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_11 :
    m5b_35bbbba_odBoxOk 21
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_12 :
    m5b_35bbbba_odBoxOk 21
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_13 :
    m5b_35bbbba_odBoxOk 21
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_14 :
    m5b_35bbbba_odBoxOk 21
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_15 :
    m5b_35bbbba_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_16 :
    m5b_35bbbba_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_17 :
    m5b_35bbbba_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_18 :
    m5b_35bbbba_odBoxOk 21
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_19 :
    m5b_35bbbba_odBoxOk 21
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_20 :
    m5b_35bbbba_odBoxOk 21
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_21 :
    m5b_35bbbba_odBoxOk 21
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_22 :
    m5b_35bbbba_odBoxOk 21
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_23 :
    m5b_35bbbba_odBoxOk 21
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_24 :
    m5b_35bbbba_odBoxOk 21
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_25 :
    m5b_35bbbba_odBoxOk 21
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_26 :
    m5b_35bbbba_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 21
      48 1 22 1 m5b_35bbbba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od21_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od22_0 :
    m5b_35bbbba_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_1 :
    m5b_35bbbba_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_2 :
    m5b_35bbbba_odBoxOk 22
      ⟨24, 25, 1, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_3 :
    m5b_35bbbba_odBoxOk 22
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_4 :
    m5b_35bbbba_odBoxOk 22
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_5 :
    m5b_35bbbba_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_6 :
    m5b_35bbbba_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_7 :
    m5b_35bbbba_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_8 :
    m5b_35bbbba_odBoxOk 22
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_9 :
    m5b_35bbbba_odBoxOk 22
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_10 :
    m5b_35bbbba_odBoxOk 22
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_11 :
    m5b_35bbbba_odBoxOk 22
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_12 :
    m5b_35bbbba_odBoxOk 22
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_13 :
    m5b_35bbbba_odBoxOk 22
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_14 :
    m5b_35bbbba_odBoxOk 22
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_15 :
    m5b_35bbbba_odBoxOk 22
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_16 :
    m5b_35bbbba_odBoxOk 22
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 22
      48 1 23 1 m5b_35bbbba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od22_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od23_0 :
    m5b_35bbbba_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_1 :
    m5b_35bbbba_odBoxOk 23
      ⟨49, 50, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_2 :
    m5b_35bbbba_odBoxOk 23
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_3 :
    m5b_35bbbba_odBoxOk 23
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_4 :
    m5b_35bbbba_odBoxOk 23
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_5 :
    m5b_35bbbba_odBoxOk 23
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_6 :
    m5b_35bbbba_odBoxOk 23
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_7 :
    m5b_35bbbba_odBoxOk 23
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_8 :
    m5b_35bbbba_odBoxOk 23
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_9 :
    m5b_35bbbba_odBoxOk 23
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_10 :
    m5b_35bbbba_odBoxOk 23
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_11 :
    m5b_35bbbba_odBoxOk 23
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_12 :
    m5b_35bbbba_odBoxOk 23
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_13 :
    m5b_35bbbba_odBoxOk 23
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_14 :
    m5b_35bbbba_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_15 :
    m5b_35bbbba_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_16 :
    m5b_35bbbba_odBoxOk 23
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_17 :
    m5b_35bbbba_odBoxOk 23
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_18 :
    m5b_35bbbba_odBoxOk 23
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_19 :
    m5b_35bbbba_odBoxOk 23
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_20 :
    m5b_35bbbba_odBoxOk 23
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_21 :
    m5b_35bbbba_odBoxOk 23
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_22 :
    m5b_35bbbba_odBoxOk 23
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_23 :
    m5b_35bbbba_odBoxOk 23
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_24 :
    m5b_35bbbba_odBoxOk 23
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 23
      48 1 24 1 m5b_35bbbba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od23_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od24_0 :
    m5b_35bbbba_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_1 :
    m5b_35bbbba_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_2 :
    m5b_35bbbba_odBoxOk 24
      ⟨26, 27, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_3 :
    m5b_35bbbba_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_4 :
    m5b_35bbbba_odBoxOk 24
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_5 :
    m5b_35bbbba_odBoxOk 24
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_6 :
    m5b_35bbbba_odBoxOk 24
      ⟨30, 32, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_7 :
    m5b_35bbbba_odBoxOk 24
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_8 :
    m5b_35bbbba_odBoxOk 24
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_9 :
    m5b_35bbbba_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_10 :
    m5b_35bbbba_odBoxOk 24
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_11 :
    m5b_35bbbba_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_12 :
    m5b_35bbbba_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_13 :
    m5b_35bbbba_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_14 :
    m5b_35bbbba_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 24
      48 1 25 1 m5b_35bbbba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od24_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od25_0 :
    m5b_35bbbba_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_1 :
    m5b_35bbbba_odBoxOk 25
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_2 :
    m5b_35bbbba_odBoxOk 25
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_3 :
    m5b_35bbbba_odBoxOk 25
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_4 :
    m5b_35bbbba_odBoxOk 25
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_5 :
    m5b_35bbbba_odBoxOk 25
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_6 :
    m5b_35bbbba_odBoxOk 25
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_7 :
    m5b_35bbbba_odBoxOk 25
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_8 :
    m5b_35bbbba_odBoxOk 25
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_9 :
    m5b_35bbbba_odBoxOk 25
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_10 :
    m5b_35bbbba_odBoxOk 25
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_11 :
    m5b_35bbbba_odBoxOk 25
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_12 :
    m5b_35bbbba_odBoxOk 25
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_13 :
    m5b_35bbbba_odBoxOk 25
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_14 :
    m5b_35bbbba_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_15 :
    m5b_35bbbba_odBoxOk 25
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_16 :
    m5b_35bbbba_odBoxOk 25
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_17 :
    m5b_35bbbba_odBoxOk 25
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_18 :
    m5b_35bbbba_odBoxOk 25
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_19 :
    m5b_35bbbba_odBoxOk 25
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_20 :
    m5b_35bbbba_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_21 :
    m5b_35bbbba_odBoxOk 25
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_22 :
    m5b_35bbbba_odBoxOk 25
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_23 :
    m5b_35bbbba_odBoxOk 25
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 25
      48 1 26 1 m5b_35bbbba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od25_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od26_0 :
    m5b_35bbbba_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_1 :
    m5b_35bbbba_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_2 :
    m5b_35bbbba_odBoxOk 26
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_3 :
    m5b_35bbbba_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_4 :
    m5b_35bbbba_odBoxOk 26
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_5 :
    m5b_35bbbba_odBoxOk 26
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_6 :
    m5b_35bbbba_odBoxOk 26
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_7 :
    m5b_35bbbba_odBoxOk 26
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_8 :
    m5b_35bbbba_odBoxOk 26
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_9 :
    m5b_35bbbba_odBoxOk 26
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_10 :
    m5b_35bbbba_odBoxOk 26
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_11 :
    m5b_35bbbba_odBoxOk 26
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_12 :
    m5b_35bbbba_odBoxOk 26
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 26
      48 1 27 1 m5b_35bbbba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od26_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od27_0 :
    m5b_35bbbba_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_1 :
    m5b_35bbbba_odBoxOk 27
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_2 :
    m5b_35bbbba_odBoxOk 27
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_3 :
    m5b_35bbbba_odBoxOk 27
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_4 :
    m5b_35bbbba_odBoxOk 27
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_5 :
    m5b_35bbbba_odBoxOk 27
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_6 :
    m5b_35bbbba_odBoxOk 27
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_7 :
    m5b_35bbbba_odBoxOk 27
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_8 :
    m5b_35bbbba_odBoxOk 27
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_9 :
    m5b_35bbbba_odBoxOk 27
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_10 :
    m5b_35bbbba_odBoxOk 27
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_11 :
    m5b_35bbbba_odBoxOk 27
      ⟨67, 69, 2, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_12 :
    m5b_35bbbba_odBoxOk 27
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_13 :
    m5b_35bbbba_odBoxOk 27
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_14 :
    m5b_35bbbba_odBoxOk 27
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_15 :
    m5b_35bbbba_odBoxOk 27
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_16 :
    m5b_35bbbba_odBoxOk 27
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_17 :
    m5b_35bbbba_odBoxOk 27
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_18 :
    m5b_35bbbba_odBoxOk 27
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_19 :
    m5b_35bbbba_odBoxOk 27
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_20 :
    m5b_35bbbba_odBoxOk 27
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_21 :
    m5b_35bbbba_odBoxOk 27
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 27
      48 1 28 1 m5b_35bbbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od27_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od28_0 :
    m5b_35bbbba_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_1 :
    m5b_35bbbba_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_2 :
    m5b_35bbbba_odBoxOk 28
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_3 :
    m5b_35bbbba_odBoxOk 28
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_4 :
    m5b_35bbbba_odBoxOk 28
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_5 :
    m5b_35bbbba_odBoxOk 28
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_6 :
    m5b_35bbbba_odBoxOk 28
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_7 :
    m5b_35bbbba_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_8 :
    m5b_35bbbba_odBoxOk 28
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_9 :
    m5b_35bbbba_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_10 :
    m5b_35bbbba_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_11 :
    m5b_35bbbba_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 28
      48 1 29 1 m5b_35bbbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od28_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od29_0 :
    m5b_35bbbba_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_1 :
    m5b_35bbbba_odBoxOk 29
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_2 :
    m5b_35bbbba_odBoxOk 29
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_3 :
    m5b_35bbbba_odBoxOk 29
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_4 :
    m5b_35bbbba_odBoxOk 29
      ⟨65, 67, 2, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_5 :
    m5b_35bbbba_odBoxOk 29
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_6 :
    m5b_35bbbba_odBoxOk 29
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_7 :
    m5b_35bbbba_odBoxOk 29
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_8 :
    m5b_35bbbba_odBoxOk 29
      ⟨35, 36, 1, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_9 :
    m5b_35bbbba_odBoxOk 29
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_10 :
    m5b_35bbbba_odBoxOk 29
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_11 :
    m5b_35bbbba_odBoxOk 29
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_12 :
    m5b_35bbbba_odBoxOk 29
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_13 :
    m5b_35bbbba_odBoxOk 29
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_14 :
    m5b_35bbbba_odBoxOk 29
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_15 :
    m5b_35bbbba_odBoxOk 29
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_16 :
    m5b_35bbbba_odBoxOk 29
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_17 :
    m5b_35bbbba_odBoxOk 29
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 29
      48 1 30 1 m5b_35bbbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od29_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od30_0 :
    m5b_35bbbba_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_1 :
    m5b_35bbbba_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_2 :
    m5b_35bbbba_odBoxOk 30
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_3 :
    m5b_35bbbba_odBoxOk 30
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_4 :
    m5b_35bbbba_odBoxOk 30
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_5 :
    m5b_35bbbba_odBoxOk 30
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_6 :
    m5b_35bbbba_odBoxOk 30
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_7 :
    m5b_35bbbba_odBoxOk 30
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_8 :
    m5b_35bbbba_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_9 :
    m5b_35bbbba_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_10 :
    m5b_35bbbba_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 30
      48 1 31 1 m5b_35bbbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od30_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od31_0 :
    m5b_35bbbba_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_1 :
    m5b_35bbbba_odBoxOk 31
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_2 :
    m5b_35bbbba_odBoxOk 31
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_3 :
    m5b_35bbbba_odBoxOk 31
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_4 :
    m5b_35bbbba_odBoxOk 31
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_5 :
    m5b_35bbbba_odBoxOk 31
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_6 :
    m5b_35bbbba_odBoxOk 31
      ⟨73, 75, 2, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_7 :
    m5b_35bbbba_odBoxOk 31
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_8 :
    m5b_35bbbba_odBoxOk 31
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_9 :
    m5b_35bbbba_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_10 :
    m5b_35bbbba_odBoxOk 31
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_11 :
    m5b_35bbbba_odBoxOk 31
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_12 :
    m5b_35bbbba_odBoxOk 31
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_13 :
    m5b_35bbbba_odBoxOk 31
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_14 :
    m5b_35bbbba_odBoxOk 31
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_15 :
    m5b_35bbbba_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 31
      48 1 32 1 m5b_35bbbba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od31_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od32_0 :
    m5b_35bbbba_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_1 :
    m5b_35bbbba_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_2 :
    m5b_35bbbba_odBoxOk 32
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_3 :
    m5b_35bbbba_odBoxOk 32
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_4 :
    m5b_35bbbba_odBoxOk 32
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_5 :
    m5b_35bbbba_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_6 :
    m5b_35bbbba_odBoxOk 32
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_7 :
    m5b_35bbbba_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_8 :
    m5b_35bbbba_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_9 :
    m5b_35bbbba_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 32
      48 1 33 1 m5b_35bbbba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od32_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od33_0 :
    m5b_35bbbba_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_1 :
    m5b_35bbbba_odBoxOk 33
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_2 :
    m5b_35bbbba_odBoxOk 33
      ⟨35, 36, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_3 :
    m5b_35bbbba_odBoxOk 33
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_4 :
    m5b_35bbbba_odBoxOk 33
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_5 :
    m5b_35bbbba_odBoxOk 33
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_6 :
    m5b_35bbbba_odBoxOk 33
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_7 :
    m5b_35bbbba_odBoxOk 33
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_8 :
    m5b_35bbbba_odBoxOk 33
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_9 :
    m5b_35bbbba_odBoxOk 33
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_10 :
    m5b_35bbbba_odBoxOk 33
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_11 :
    m5b_35bbbba_odBoxOk 33
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_12 :
    m5b_35bbbba_odBoxOk 33
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_13 :
    m5b_35bbbba_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 33
      48 1 34 1 m5b_35bbbba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od33_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od34_0 :
    m5b_35bbbba_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_1 :
    m5b_35bbbba_odBoxOk 34
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_2 :
    m5b_35bbbba_odBoxOk 34
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_3 :
    m5b_35bbbba_odBoxOk 34
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_4 :
    m5b_35bbbba_odBoxOk 34
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_5 :
    m5b_35bbbba_odBoxOk 34
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_6 :
    m5b_35bbbba_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_7 :
    m5b_35bbbba_odBoxOk 34
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 34
      48 1 35 1 m5b_35bbbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od34_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od35_0 :
    m5b_35bbbba_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_1 :
    m5b_35bbbba_odBoxOk 35
      ⟨73, 74, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_2 :
    m5b_35bbbba_odBoxOk 35
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_3 :
    m5b_35bbbba_odBoxOk 35
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_4 :
    m5b_35bbbba_odBoxOk 35
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_5 :
    m5b_35bbbba_odBoxOk 35
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_6 :
    m5b_35bbbba_odBoxOk 35
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_7 :
    m5b_35bbbba_odBoxOk 35
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_8 :
    m5b_35bbbba_odBoxOk 35
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_9 :
    m5b_35bbbba_odBoxOk 35
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_10 :
    m5b_35bbbba_odBoxOk 35
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_11 :
    m5b_35bbbba_odBoxOk 35
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_12 :
    m5b_35bbbba_odBoxOk 35
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 35
      48 1 36 1 m5b_35bbbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od36_0 :
    m5b_35bbbba_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_1 :
    m5b_35bbbba_odBoxOk 36
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_2 :
    m5b_35bbbba_odBoxOk 36
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_3 :
    m5b_35bbbba_odBoxOk 36
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_4 :
    m5b_35bbbba_odBoxOk 36
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_5 :
    m5b_35bbbba_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_6 :
    m5b_35bbbba_odBoxOk 36
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 36
      48 1 37 1 m5b_35bbbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od36_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od37_0 :
    m5b_35bbbba_odBoxOk 37
      ⟨76, 77, 2, 10, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_1 :
    m5b_35bbbba_odBoxOk 37
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_2 :
    m5b_35bbbba_odBoxOk 37
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_3 :
    m5b_35bbbba_odBoxOk 37
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_4 :
    m5b_35bbbba_odBoxOk 37
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_5 :
    m5b_35bbbba_odBoxOk 37
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_6 :
    m5b_35bbbba_odBoxOk 37
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_7 :
    m5b_35bbbba_odBoxOk 37
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_8 :
    m5b_35bbbba_odBoxOk 37
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_9 :
    m5b_35bbbba_odBoxOk 37
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_10 :
    m5b_35bbbba_odBoxOk 37
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 37
      48 1 38 1 m5b_35bbbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od38_0 :
    m5b_35bbbba_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od38_1 :
    m5b_35bbbba_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od38_2 :
    m5b_35bbbba_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od38_3 :
    m5b_35bbbba_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od38_4 :
    m5b_35bbbba_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od38_5 :
    m5b_35bbbba_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 38
      48 1 39 1 m5b_35bbbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od38_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od39_0 :
    m5b_35bbbba_odBoxOk 39
      ⟨80, 81, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_1 :
    m5b_35bbbba_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_2 :
    m5b_35bbbba_odBoxOk 39
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_3 :
    m5b_35bbbba_odBoxOk 39
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_4 :
    m5b_35bbbba_odBoxOk 39
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_5 :
    m5b_35bbbba_odBoxOk 39
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_6 :
    m5b_35bbbba_odBoxOk 39
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_7 :
    m5b_35bbbba_odBoxOk 39
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_8 :
    m5b_35bbbba_odBoxOk 39
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 39
      48 1 40 1 m5b_35bbbba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od40_0 :
    m5b_35bbbba_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od40_1 :
    m5b_35bbbba_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od40_2 :
    m5b_35bbbba_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od40_3 :
    m5b_35bbbba_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od40_4 :
    m5b_35bbbba_odBoxOk 40
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 40
      48 1 41 1 m5b_35bbbba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od40_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od41_0 :
    m5b_35bbbba_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_1 :
    m5b_35bbbba_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_2 :
    m5b_35bbbba_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_3 :
    m5b_35bbbba_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_4 :
    m5b_35bbbba_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_5 :
    m5b_35bbbba_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_6 :
    m5b_35bbbba_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 41
      48 1 42 1 m5b_35bbbba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od42_0 :
    m5b_35bbbba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od42_1 :
    m5b_35bbbba_odBoxOk 42
      ⟨87, 88, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od42_2 :
    m5b_35bbbba_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od42_3 :
    m5b_35bbbba_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od42_4 :
    m5b_35bbbba_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 42
      48 1 43 1 m5b_35bbbba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od43_0 :
    m5b_35bbbba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od43_1 :
    m5b_35bbbba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od43_2 :
    m5b_35bbbba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od43_3 :
    m5b_35bbbba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od43_4 :
    m5b_35bbbba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 43
      48 1 44 1 m5b_35bbbba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od44_0 :
    m5b_35bbbba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od44_1 :
    m5b_35bbbba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od44_2 :
    m5b_35bbbba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od44_3 :
    m5b_35bbbba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 44
      48 1 45 1 m5b_35bbbba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od45_0 :
    m5b_35bbbba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od45_1 :
    m5b_35bbbba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od45_2 :
    m5b_35bbbba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 45
      48 1 46 1 m5b_35bbbba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_od46_0 :
    m5b_35bbbba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od46_1 :
    m5b_35bbbba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 46
      48 1 47 1 m5b_35bbbba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000
      48 1 m5b_35bbbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m5b_35bbbba_od0_ok
  | 1 => exact m5b_35bbbba_od1_ok
  | 2 => exact m5b_35bbbba_od2_ok
  | 3 => exact m5b_35bbbba_od3_ok
  | 4 => exact m5b_35bbbba_od4_ok
  | 5 => exact m5b_35bbbba_od5_ok
  | 6 => exact m5b_35bbbba_od6_ok
  | 7 => exact m5b_35bbbba_od7_ok
  | 8 => exact m5b_35bbbba_od8_ok
  | 9 => exact m5b_35bbbba_od9_ok
  | 10 => exact m5b_35bbbba_od10_ok
  | 11 => exact m5b_35bbbba_od11_ok
  | 12 => exact m5b_35bbbba_od12_ok
  | 13 => exact m5b_35bbbba_od13_ok
  | 14 => exact m5b_35bbbba_od14_ok
  | 15 => exact m5b_35bbbba_od15_ok
  | 16 => exact m5b_35bbbba_od16_ok
  | 17 => exact m5b_35bbbba_od17_ok
  | 18 => exact m5b_35bbbba_od18_ok
  | 19 => exact m5b_35bbbba_od19_ok
  | 20 => exact m5b_35bbbba_od20_ok
  | 21 => exact m5b_35bbbba_od21_ok
  | 22 => exact m5b_35bbbba_od22_ok
  | 23 => exact m5b_35bbbba_od23_ok
  | 24 => exact m5b_35bbbba_od24_ok
  | 25 => exact m5b_35bbbba_od25_ok
  | 26 => exact m5b_35bbbba_od26_ok
  | 27 => exact m5b_35bbbba_od27_ok
  | 28 => exact m5b_35bbbba_od28_ok
  | 29 => exact m5b_35bbbba_od29_ok
  | 30 => exact m5b_35bbbba_od30_ok
  | 31 => exact m5b_35bbbba_od31_ok
  | 32 => exact m5b_35bbbba_od32_ok
  | 33 => exact m5b_35bbbba_od33_ok
  | 34 => exact m5b_35bbbba_od34_ok
  | 35 => exact m5b_35bbbba_od35_ok
  | 36 => exact m5b_35bbbba_od36_ok
  | 37 => exact m5b_35bbbba_od37_ok
  | 38 => exact m5b_35bbbba_od38_ok
  | 39 => exact m5b_35bbbba_od39_ok
  | 40 => exact m5b_35bbbba_od40_ok
  | 41 => exact m5b_35bbbba_od41_ok
  | 42 => exact m5b_35bbbba_od42_ok
  | 43 => exact m5b_35bbbba_od43_ok
  | 44 => exact m5b_35bbbba_od44_ok
  | 45 => exact m5b_35bbbba_od45_ok
  | 46 => exact m5b_35bbbba_od46_ok
  | _ + 47 => simp [m5b_35bbbba_oddSpins] at hℓ

theorem m5b_35bbbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4093 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4096 : ℝ) / 8000)
    (he0 : (10630 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10635 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m5b_35bbbba_excluded_of_parts
    m5b_35bbbba_coneE_ok m5b_35bbbba_coneP_ok m5b_35bbbba_coneN_ok
    m5b_35bbbba_even_ok
    m5b_35bbbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
