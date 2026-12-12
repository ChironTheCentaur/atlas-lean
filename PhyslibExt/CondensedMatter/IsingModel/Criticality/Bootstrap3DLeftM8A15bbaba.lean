/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaOdd9

/-!
# Mixed Odd (Final) for `[0.515,0.51525]x[1.279375,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..46]` for `m8a_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15bbaba_od16_0 :
    m8a_15bbaba_odBoxOk 16
      ⟨34, 35, 2, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_1 :
    m8a_15bbaba_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_2 :
    m8a_15bbaba_odBoxOk 16
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_3 :
    m8a_15bbaba_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_4 :
    m8a_15bbaba_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_5 :
    m8a_15bbaba_odBoxOk 16
      ⟨77, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_6 :
    m8a_15bbaba_odBoxOk 16
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_7 :
    m8a_15bbaba_odBoxOk 16
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_8 :
    m8a_15bbaba_odBoxOk 16
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_9 :
    m8a_15bbaba_odBoxOk 16
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_10 :
    m8a_15bbaba_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_11 :
    m8a_15bbaba_odBoxOk 16
      ⟨101, 109, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_12 :
    m8a_15bbaba_odBoxOk 16
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_13 :
    m8a_15bbaba_odBoxOk 16
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_14 :
    m8a_15bbaba_odBoxOk 16
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_15 :
    m8a_15bbaba_odBoxOk 16
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_16 :
    m8a_15bbaba_odBoxOk 16
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_17 :
    m8a_15bbaba_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_18 :
    m8a_15bbaba_odBoxOk 16
      ⟨157, 173, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_19 :
    m8a_15bbaba_odBoxOk 16
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_20 :
    m8a_15bbaba_odBoxOk 16
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 16
      48 1 17 1 m8a_15bbaba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od16_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od17_0 :
    m8a_15bbaba_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_1 :
    m8a_15bbaba_odBoxOk 17
      ⟨37, 38, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_2 :
    m8a_15bbaba_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_3 :
    m8a_15bbaba_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_4 :
    m8a_15bbaba_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_5 :
    m8a_15bbaba_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_6 :
    m8a_15bbaba_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_7 :
    m8a_15bbaba_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_8 :
    m8a_15bbaba_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_9 :
    m8a_15bbaba_odBoxOk 17
      ⟨45, 47, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_10 :
    m8a_15bbaba_odBoxOk 17
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_11 :
    m8a_15bbaba_odBoxOk 17
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_12 :
    m8a_15bbaba_odBoxOk 17
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_13 :
    m8a_15bbaba_odBoxOk 17
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_14 :
    m8a_15bbaba_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_15 :
    m8a_15bbaba_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_16 :
    m8a_15bbaba_odBoxOk 17
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_17 :
    m8a_15bbaba_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_18 :
    m8a_15bbaba_odBoxOk 17
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_19 :
    m8a_15bbaba_odBoxOk 17
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_20 :
    m8a_15bbaba_odBoxOk 17
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_21 :
    m8a_15bbaba_odBoxOk 17
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_22 :
    m8a_15bbaba_odBoxOk 17
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_23 :
    m8a_15bbaba_odBoxOk 17
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_24 :
    m8a_15bbaba_odBoxOk 17
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_25 :
    m8a_15bbaba_odBoxOk 17
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_26 :
    m8a_15bbaba_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_27 :
    m8a_15bbaba_odBoxOk 17
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_28 :
    m8a_15bbaba_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 17
      48 1 18 1 m8a_15bbaba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od17_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od18_0 :
    m8a_15bbaba_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_1 :
    m8a_15bbaba_odBoxOk 18
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_2 :
    m8a_15bbaba_odBoxOk 18
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_3 :
    m8a_15bbaba_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_4 :
    m8a_15bbaba_odBoxOk 18
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_5 :
    m8a_15bbaba_odBoxOk 18
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_6 :
    m8a_15bbaba_odBoxOk 18
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_7 :
    m8a_15bbaba_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_8 :
    m8a_15bbaba_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_9 :
    m8a_15bbaba_odBoxOk 18
      ⟨103, 111, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_10 :
    m8a_15bbaba_odBoxOk 18
      ⟨111, 119, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_11 :
    m8a_15bbaba_odBoxOk 18
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_12 :
    m8a_15bbaba_odBoxOk 18
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_13 :
    m8a_15bbaba_odBoxOk 18
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_14 :
    m8a_15bbaba_odBoxOk 18
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_15 :
    m8a_15bbaba_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_16 :
    m8a_15bbaba_odBoxOk 18
      ⟨159, 175, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_17 :
    m8a_15bbaba_odBoxOk 18
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_18 :
    m8a_15bbaba_odBoxOk 18
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 18
      48 1 19 1 m8a_15bbaba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od18_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od19_0 :
    m8a_15bbaba_odBoxOk 19
      ⟨40, 41, 2, 28, 6, 3, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_1 :
    m8a_15bbaba_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_2 :
    m8a_15bbaba_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_3 :
    m8a_15bbaba_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_4 :
    m8a_15bbaba_odBoxOk 19
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_5 :
    m8a_15bbaba_odBoxOk 19
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_6 :
    m8a_15bbaba_odBoxOk 19
      ⟨23, 24, 1, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_7 :
    m8a_15bbaba_odBoxOk 19
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_8 :
    m8a_15bbaba_odBoxOk 19
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_9 :
    m8a_15bbaba_odBoxOk 19
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_10 :
    m8a_15bbaba_odBoxOk 19
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_11 :
    m8a_15bbaba_odBoxOk 19
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_12 :
    m8a_15bbaba_odBoxOk 19
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_13 :
    m8a_15bbaba_odBoxOk 19
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_14 :
    m8a_15bbaba_odBoxOk 19
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_15 :
    m8a_15bbaba_odBoxOk 19
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_16 :
    m8a_15bbaba_odBoxOk 19
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_17 :
    m8a_15bbaba_odBoxOk 19
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_18 :
    m8a_15bbaba_odBoxOk 19
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_19 :
    m8a_15bbaba_odBoxOk 19
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_20 :
    m8a_15bbaba_odBoxOk 19
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_21 :
    m8a_15bbaba_odBoxOk 19
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_22 :
    m8a_15bbaba_odBoxOk 19
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_23 :
    m8a_15bbaba_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_24 :
    m8a_15bbaba_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 19
      48 1 20 1 m8a_15bbaba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od19_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od20_0 :
    m8a_15bbaba_odBoxOk 20
      ⟨42, 43, 2, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_1 :
    m8a_15bbaba_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_2 :
    m8a_15bbaba_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_3 :
    m8a_15bbaba_odBoxOk 20
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_4 :
    m8a_15bbaba_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_5 :
    m8a_15bbaba_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_6 :
    m8a_15bbaba_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_7 :
    m8a_15bbaba_odBoxOk 20
      ⟨53, 57, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_8 :
    m8a_15bbaba_odBoxOk 20
      ⟨57, 61, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_9 :
    m8a_15bbaba_odBoxOk 20
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_10 :
    m8a_15bbaba_odBoxOk 20
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_11 :
    m8a_15bbaba_odBoxOk 20
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_12 :
    m8a_15bbaba_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_13 :
    m8a_15bbaba_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_14 :
    m8a_15bbaba_odBoxOk 20
      ⟨81, 89, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_15 :
    m8a_15bbaba_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 20
      48 1 21 1 m8a_15bbaba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od20_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od21_0 :
    m8a_15bbaba_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_1 :
    m8a_15bbaba_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_2 :
    m8a_15bbaba_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_3 :
    m8a_15bbaba_odBoxOk 21
      ⟨47, 49, 2, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_4 :
    m8a_15bbaba_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_5 :
    m8a_15bbaba_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_6 :
    m8a_15bbaba_odBoxOk 21
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_7 :
    m8a_15bbaba_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_8 :
    m8a_15bbaba_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_9 :
    m8a_15bbaba_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_10 :
    m8a_15bbaba_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_11 :
    m8a_15bbaba_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_12 :
    m8a_15bbaba_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_13 :
    m8a_15bbaba_odBoxOk 21
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_14 :
    m8a_15bbaba_odBoxOk 21
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_15 :
    m8a_15bbaba_odBoxOk 21
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_16 :
    m8a_15bbaba_odBoxOk 21
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_17 :
    m8a_15bbaba_odBoxOk 21
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_18 :
    m8a_15bbaba_odBoxOk 21
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_19 :
    m8a_15bbaba_odBoxOk 21
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_20 :
    m8a_15bbaba_odBoxOk 21
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_21 :
    m8a_15bbaba_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 21
      48 1 22 1 m8a_15bbaba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od21_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od22_0 :
    m8a_15bbaba_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_1 :
    m8a_15bbaba_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_2 :
    m8a_15bbaba_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_3 :
    m8a_15bbaba_odBoxOk 22
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_4 :
    m8a_15bbaba_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_5 :
    m8a_15bbaba_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_6 :
    m8a_15bbaba_odBoxOk 22
      ⟨55, 59, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_7 :
    m8a_15bbaba_odBoxOk 22
      ⟨59, 63, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_8 :
    m8a_15bbaba_odBoxOk 22
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_9 :
    m8a_15bbaba_odBoxOk 22
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_10 :
    m8a_15bbaba_odBoxOk 22
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_11 :
    m8a_15bbaba_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_12 :
    m8a_15bbaba_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_13 :
    m8a_15bbaba_odBoxOk 22
      ⟨83, 91, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_14 :
    m8a_15bbaba_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 22
      48 1 23 1 m8a_15bbaba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od22_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od23_0 :
    m8a_15bbaba_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_1 :
    m8a_15bbaba_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_2 :
    m8a_15bbaba_odBoxOk 23
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_3 :
    m8a_15bbaba_odBoxOk 23
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_4 :
    m8a_15bbaba_odBoxOk 23
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_5 :
    m8a_15bbaba_odBoxOk 23
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_6 :
    m8a_15bbaba_odBoxOk 23
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_7 :
    m8a_15bbaba_odBoxOk 23
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_8 :
    m8a_15bbaba_odBoxOk 23
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_9 :
    m8a_15bbaba_odBoxOk 23
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_10 :
    m8a_15bbaba_odBoxOk 23
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_11 :
    m8a_15bbaba_odBoxOk 23
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_12 :
    m8a_15bbaba_odBoxOk 23
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_13 :
    m8a_15bbaba_odBoxOk 23
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_14 :
    m8a_15bbaba_odBoxOk 23
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_15 :
    m8a_15bbaba_odBoxOk 23
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_16 :
    m8a_15bbaba_odBoxOk 23
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_17 :
    m8a_15bbaba_odBoxOk 23
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_18 :
    m8a_15bbaba_odBoxOk 23
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_19 :
    m8a_15bbaba_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 23
      48 1 24 1 m8a_15bbaba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od23_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od24_0 :
    m8a_15bbaba_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_1 :
    m8a_15bbaba_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_2 :
    m8a_15bbaba_odBoxOk 24
      ⟨26, 27, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_3 :
    m8a_15bbaba_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_4 :
    m8a_15bbaba_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_5 :
    m8a_15bbaba_odBoxOk 24
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_6 :
    m8a_15bbaba_odBoxOk 24
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_7 :
    m8a_15bbaba_odBoxOk 24
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_8 :
    m8a_15bbaba_odBoxOk 24
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_9 :
    m8a_15bbaba_odBoxOk 24
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_10 :
    m8a_15bbaba_odBoxOk 24
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_11 :
    m8a_15bbaba_odBoxOk 24
      ⟨41, 45, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_12 :
    m8a_15bbaba_odBoxOk 24
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 24
      48 1 25 1 m8a_15bbaba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od24_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od25_0 :
    m8a_15bbaba_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_1 :
    m8a_15bbaba_odBoxOk 25
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_2 :
    m8a_15bbaba_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_3 :
    m8a_15bbaba_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_4 :
    m8a_15bbaba_odBoxOk 25
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_5 :
    m8a_15bbaba_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_6 :
    m8a_15bbaba_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_7 :
    m8a_15bbaba_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_8 :
    m8a_15bbaba_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_9 :
    m8a_15bbaba_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_10 :
    m8a_15bbaba_odBoxOk 25
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_11 :
    m8a_15bbaba_odBoxOk 25
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_12 :
    m8a_15bbaba_odBoxOk 25
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_13 :
    m8a_15bbaba_odBoxOk 25
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_14 :
    m8a_15bbaba_odBoxOk 25
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_15 :
    m8a_15bbaba_odBoxOk 25
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_16 :
    m8a_15bbaba_odBoxOk 25
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 25
      48 1 26 1 m8a_15bbaba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od25_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od26_0 :
    m8a_15bbaba_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_1 :
    m8a_15bbaba_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_2 :
    m8a_15bbaba_odBoxOk 26
      ⟨28, 29, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_3 :
    m8a_15bbaba_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_4 :
    m8a_15bbaba_odBoxOk 26
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_5 :
    m8a_15bbaba_odBoxOk 26
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_6 :
    m8a_15bbaba_odBoxOk 26
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_7 :
    m8a_15bbaba_odBoxOk 26
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_8 :
    m8a_15bbaba_odBoxOk 26
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_9 :
    m8a_15bbaba_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_10 :
    m8a_15bbaba_odBoxOk 26
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_11 :
    m8a_15bbaba_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 26
      48 1 27 1 m8a_15bbaba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od26_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od27_0 :
    m8a_15bbaba_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_1 :
    m8a_15bbaba_odBoxOk 27
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_2 :
    m8a_15bbaba_odBoxOk 27
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_3 :
    m8a_15bbaba_odBoxOk 27
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_4 :
    m8a_15bbaba_odBoxOk 27
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_5 :
    m8a_15bbaba_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_6 :
    m8a_15bbaba_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_7 :
    m8a_15bbaba_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_8 :
    m8a_15bbaba_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_9 :
    m8a_15bbaba_odBoxOk 27
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_10 :
    m8a_15bbaba_odBoxOk 27
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_11 :
    m8a_15bbaba_odBoxOk 27
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_12 :
    m8a_15bbaba_odBoxOk 27
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_13 :
    m8a_15bbaba_odBoxOk 27
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_14 :
    m8a_15bbaba_odBoxOk 27
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_15 :
    m8a_15bbaba_odBoxOk 27
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 27
      48 1 28 1 m8a_15bbaba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od27_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od28_0 :
    m8a_15bbaba_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_1 :
    m8a_15bbaba_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_2 :
    m8a_15bbaba_odBoxOk 28
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_3 :
    m8a_15bbaba_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_4 :
    m8a_15bbaba_odBoxOk 28
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_5 :
    m8a_15bbaba_odBoxOk 28
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_6 :
    m8a_15bbaba_odBoxOk 28
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_7 :
    m8a_15bbaba_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_8 :
    m8a_15bbaba_odBoxOk 28
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_9 :
    m8a_15bbaba_odBoxOk 28
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_10 :
    m8a_15bbaba_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 28
      48 1 29 1 m8a_15bbaba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od28_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od29_0 :
    m8a_15bbaba_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_1 :
    m8a_15bbaba_odBoxOk 29
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_2 :
    m8a_15bbaba_odBoxOk 29
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_3 :
    m8a_15bbaba_odBoxOk 29
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_4 :
    m8a_15bbaba_odBoxOk 29
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_5 :
    m8a_15bbaba_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_6 :
    m8a_15bbaba_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_7 :
    m8a_15bbaba_odBoxOk 29
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_8 :
    m8a_15bbaba_odBoxOk 29
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_9 :
    m8a_15bbaba_odBoxOk 29
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_10 :
    m8a_15bbaba_odBoxOk 29
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_11 :
    m8a_15bbaba_odBoxOk 29
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_12 :
    m8a_15bbaba_odBoxOk 29
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_13 :
    m8a_15bbaba_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 29
      48 1 30 1 m8a_15bbaba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od29_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od30_0 :
    m8a_15bbaba_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_1 :
    m8a_15bbaba_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_2 :
    m8a_15bbaba_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_3 :
    m8a_15bbaba_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_4 :
    m8a_15bbaba_odBoxOk 30
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_5 :
    m8a_15bbaba_odBoxOk 30
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_6 :
    m8a_15bbaba_odBoxOk 30
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_7 :
    m8a_15bbaba_odBoxOk 30
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_8 :
    m8a_15bbaba_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_9 :
    m8a_15bbaba_odBoxOk 30
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 30
      48 1 31 1 m8a_15bbaba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od31_0 :
    m8a_15bbaba_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_1 :
    m8a_15bbaba_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_2 :
    m8a_15bbaba_odBoxOk 31
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_3 :
    m8a_15bbaba_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_4 :
    m8a_15bbaba_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_5 :
    m8a_15bbaba_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_6 :
    m8a_15bbaba_odBoxOk 31
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_7 :
    m8a_15bbaba_odBoxOk 31
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_8 :
    m8a_15bbaba_odBoxOk 31
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_9 :
    m8a_15bbaba_odBoxOk 31
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_10 :
    m8a_15bbaba_odBoxOk 31
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_11 :
    m8a_15bbaba_odBoxOk 31
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 31
      48 1 32 1 m8a_15bbaba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od31_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od32_0 :
    m8a_15bbaba_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_1 :
    m8a_15bbaba_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_2 :
    m8a_15bbaba_odBoxOk 32
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_3 :
    m8a_15bbaba_odBoxOk 32
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_4 :
    m8a_15bbaba_odBoxOk 32
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_5 :
    m8a_15bbaba_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_6 :
    m8a_15bbaba_odBoxOk 32
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_7 :
    m8a_15bbaba_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_8 :
    m8a_15bbaba_odBoxOk 32
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 32
      48 1 33 1 m8a_15bbaba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od32_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od33_0 :
    m8a_15bbaba_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_1 :
    m8a_15bbaba_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_2 :
    m8a_15bbaba_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_3 :
    m8a_15bbaba_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_4 :
    m8a_15bbaba_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_5 :
    m8a_15bbaba_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_6 :
    m8a_15bbaba_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_7 :
    m8a_15bbaba_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_8 :
    m8a_15bbaba_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_9 :
    m8a_15bbaba_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 33
      48 1 34 1 m8a_15bbaba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od33_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od34_0 :
    m8a_15bbaba_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_1 :
    m8a_15bbaba_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_2 :
    m8a_15bbaba_odBoxOk 34
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_3 :
    m8a_15bbaba_odBoxOk 34
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_4 :
    m8a_15bbaba_odBoxOk 34
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_5 :
    m8a_15bbaba_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_6 :
    m8a_15bbaba_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_7 :
    m8a_15bbaba_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_8 :
    m8a_15bbaba_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 34
      48 1 35 1 m8a_15bbaba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od34_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od35_0 :
    m8a_15bbaba_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_1 :
    m8a_15bbaba_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_2 :
    m8a_15bbaba_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_3 :
    m8a_15bbaba_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_4 :
    m8a_15bbaba_odBoxOk 35
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_5 :
    m8a_15bbaba_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_6 :
    m8a_15bbaba_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_7 :
    m8a_15bbaba_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_8 :
    m8a_15bbaba_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 35
      48 1 36 1 m8a_15bbaba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od35_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od36_0 :
    m8a_15bbaba_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_1 :
    m8a_15bbaba_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_2 :
    m8a_15bbaba_odBoxOk 36
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_3 :
    m8a_15bbaba_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_4 :
    m8a_15bbaba_odBoxOk 36
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_5 :
    m8a_15bbaba_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_6 :
    m8a_15bbaba_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_7 :
    m8a_15bbaba_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 36
      48 1 37 1 m8a_15bbaba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od37_0 :
    m8a_15bbaba_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_1 :
    m8a_15bbaba_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_2 :
    m8a_15bbaba_odBoxOk 37
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_3 :
    m8a_15bbaba_odBoxOk 37
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_4 :
    m8a_15bbaba_odBoxOk 37
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_5 :
    m8a_15bbaba_odBoxOk 37
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_6 :
    m8a_15bbaba_odBoxOk 37
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_7 :
    m8a_15bbaba_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 37
      48 1 38 1 m8a_15bbaba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od37_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od38_0 :
    m8a_15bbaba_odBoxOk 38
      ⟨78, 79, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od38_1 :
    m8a_15bbaba_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od38_2 :
    m8a_15bbaba_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od38_3 :
    m8a_15bbaba_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od38_4 :
    m8a_15bbaba_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od38_5 :
    m8a_15bbaba_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 38
      48 1 39 1 m8a_15bbaba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od38_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od39_0 :
    m8a_15bbaba_odBoxOk 39
      ⟨80, 81, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od39_1 :
    m8a_15bbaba_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od39_2 :
    m8a_15bbaba_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od39_3 :
    m8a_15bbaba_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od39_4 :
    m8a_15bbaba_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od39_5 :
    m8a_15bbaba_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 39
      48 1 40 1 m8a_15bbaba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od39_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od40_0 :
    m8a_15bbaba_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od40_1 :
    m8a_15bbaba_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od40_2 :
    m8a_15bbaba_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od40_3 :
    m8a_15bbaba_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od40_4 :
    m8a_15bbaba_odBoxOk 40
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 40
      48 1 41 1 m8a_15bbaba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od40_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od41_0 :
    m8a_15bbaba_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od41_1 :
    m8a_15bbaba_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od41_2 :
    m8a_15bbaba_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od41_3 :
    m8a_15bbaba_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od41_4 :
    m8a_15bbaba_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 41
      48 1 42 1 m8a_15bbaba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od41_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od42_0 :
    m8a_15bbaba_odBoxOk 42
      ⟨86, 87, 2, 5, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od42_1 :
    m8a_15bbaba_odBoxOk 42
      ⟨87, 88, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od42_2 :
    m8a_15bbaba_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od42_3 :
    m8a_15bbaba_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od42_4 :
    m8a_15bbaba_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 42
      48 1 43 1 m8a_15bbaba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od43_0 :
    m8a_15bbaba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od43_1 :
    m8a_15bbaba_odBoxOk 43
      ⟨89, 90, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od43_2 :
    m8a_15bbaba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od43_3 :
    m8a_15bbaba_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 43
      48 1 44 1 m8a_15bbaba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od43_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od44_0 :
    m8a_15bbaba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od44_1 :
    m8a_15bbaba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od44_2 :
    m8a_15bbaba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od44_3 :
    m8a_15bbaba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 44
      48 1 45 1 m8a_15bbaba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od45_0 :
    m8a_15bbaba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od45_1 :
    m8a_15bbaba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od45_2 :
    m8a_15bbaba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 45
      48 1 46 1 m8a_15bbaba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_od46_0 :
    m8a_15bbaba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od46_1 :
    m8a_15bbaba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 46
      48 1 47 1 m8a_15bbaba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_15bbaba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000
      48 1 m8a_15bbaba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m8a_15bbaba_od0_ok
  | 1 => exact m8a_15bbaba_od1_ok
  | 2 => exact m8a_15bbaba_od2_ok
  | 3 => exact m8a_15bbaba_od3_ok
  | 4 => exact m8a_15bbaba_od4_ok
  | 5 => exact m8a_15bbaba_od5_ok
  | 6 => exact m8a_15bbaba_od6_ok
  | 7 => exact m8a_15bbaba_od7_ok
  | 8 => exact m8a_15bbaba_od8_ok
  | 9 => exact m8a_15bbaba_od9_ok
  | 10 => exact m8a_15bbaba_od10_ok
  | 11 => exact m8a_15bbaba_od11_ok
  | 12 => exact m8a_15bbaba_od12_ok
  | 13 => exact m8a_15bbaba_od13_ok
  | 14 => exact m8a_15bbaba_od14_ok
  | 15 => exact m8a_15bbaba_od15_ok
  | 16 => exact m8a_15bbaba_od16_ok
  | 17 => exact m8a_15bbaba_od17_ok
  | 18 => exact m8a_15bbaba_od18_ok
  | 19 => exact m8a_15bbaba_od19_ok
  | 20 => exact m8a_15bbaba_od20_ok
  | 21 => exact m8a_15bbaba_od21_ok
  | 22 => exact m8a_15bbaba_od22_ok
  | 23 => exact m8a_15bbaba_od23_ok
  | 24 => exact m8a_15bbaba_od24_ok
  | 25 => exact m8a_15bbaba_od25_ok
  | 26 => exact m8a_15bbaba_od26_ok
  | 27 => exact m8a_15bbaba_od27_ok
  | 28 => exact m8a_15bbaba_od28_ok
  | 29 => exact m8a_15bbaba_od29_ok
  | 30 => exact m8a_15bbaba_od30_ok
  | 31 => exact m8a_15bbaba_od31_ok
  | 32 => exact m8a_15bbaba_od32_ok
  | 33 => exact m8a_15bbaba_od33_ok
  | 34 => exact m8a_15bbaba_od34_ok
  | 35 => exact m8a_15bbaba_od35_ok
  | 36 => exact m8a_15bbaba_od36_ok
  | 37 => exact m8a_15bbaba_od37_ok
  | 38 => exact m8a_15bbaba_od38_ok
  | 39 => exact m8a_15bbaba_od39_ok
  | 40 => exact m8a_15bbaba_od40_ok
  | 41 => exact m8a_15bbaba_od41_ok
  | 42 => exact m8a_15bbaba_od42_ok
  | 43 => exact m8a_15bbaba_od43_ok
  | 44 => exact m8a_15bbaba_od44_ok
  | 45 => exact m8a_15bbaba_od45_ok
  | 46 => exact m8a_15bbaba_od46_ok
  | _ + 47 => simp [m8a_15bbaba_oddSpins] at hℓ

theorem m8a_15bbaba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4120 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4122 : ℝ) / 8000)
    (he0 : (10235 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10240 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m8a_15bbaba_excluded_of_cont
    m8a_15bbaba_even_ok
    m8a_15bbaba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
