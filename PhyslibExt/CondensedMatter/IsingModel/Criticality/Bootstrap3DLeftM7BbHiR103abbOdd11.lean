/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abbCore

/-!
# Mixed Odd Chunk 11 for `[0.514625,0.515]x[1.365375,1.36575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..16]` for `m7hr1_03abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03abb_od12_0 :
    m7hr1_03abb_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_1 :
    m7hr1_03abb_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_2 :
    m7hr1_03abb_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_3 :
    m7hr1_03abb_odBoxOk 12
      ⟨109, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_4 :
    m7hr1_03abb_odBoxOk 12
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_5 :
    m7hr1_03abb_odBoxOk 12
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_6 :
    m7hr1_03abb_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_7 :
    m7hr1_03abb_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_8 :
    m7hr1_03abb_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_9 :
    m7hr1_03abb_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_10 :
    m7hr1_03abb_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_11 :
    m7hr1_03abb_odBoxOk 12
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_12 :
    m7hr1_03abb_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_13 :
    m7hr1_03abb_odBoxOk 12
      ⟨129, 133, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_14 :
    m7hr1_03abb_odBoxOk 12
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_15 :
    m7hr1_03abb_odBoxOk 12
      ⟨137, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_16 :
    m7hr1_03abb_odBoxOk 12
      ⟨141, 145, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_17 :
    m7hr1_03abb_odBoxOk 12
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_18 :
    m7hr1_03abb_odBoxOk 12
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_19 :
    m7hr1_03abb_odBoxOk 12
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_20 :
    m7hr1_03abb_odBoxOk 12
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_21 :
    m7hr1_03abb_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_22 :
    m7hr1_03abb_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_23 :
    m7hr1_03abb_odBoxOk 12
      ⟨169, 177, 8, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_24 :
    m7hr1_03abb_odBoxOk 12
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_25 :
    m7hr1_03abb_odBoxOk 12
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_26 :
    m7hr1_03abb_odBoxOk 12
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_27 :
    m7hr1_03abb_odBoxOk 12
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_28 :
    m7hr1_03abb_odBoxOk 12
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_29 :
    m7hr1_03abb_odBoxOk 12
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_30 :
    m7hr1_03abb_odBoxOk 12
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_31 :
    m7hr1_03abb_odBoxOk 12
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_32 :
    m7hr1_03abb_odBoxOk 12
      ⟨241, 257, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_33 :
    m7hr1_03abb_odBoxOk 12
      ⟨257, 273, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_34 :
    m7hr1_03abb_odBoxOk 12
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_35 :
    m7hr1_03abb_odBoxOk 12
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_36 :
    m7hr1_03abb_odBoxOk 12
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_37 :
    m7hr1_03abb_odBoxOk 12
      ⟨321, 337, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_38 :
    m7hr1_03abb_odBoxOk 12
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_39 :
    m7hr1_03abb_odBoxOk 12
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od12_40 :
    m7hr1_03abb_odBoxOk 12
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 12
      48 1 13 1 m7hr1_03abb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od12_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od13_0 :
    m7hr1_03abb_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_1 :
    m7hr1_03abb_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_2 :
    m7hr1_03abb_odBoxOk 13
      ⟨58, 59, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_3 :
    m7hr1_03abb_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_4 :
    m7hr1_03abb_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_5 :
    m7hr1_03abb_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_6 :
    m7hr1_03abb_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_7 :
    m7hr1_03abb_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_8 :
    m7hr1_03abb_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_9 :
    m7hr1_03abb_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_10 :
    m7hr1_03abb_odBoxOk 13
      ⟨33, 34, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_11 :
    m7hr1_03abb_odBoxOk 13
      ⟨34, 35, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_12 :
    m7hr1_03abb_odBoxOk 13
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_13 :
    m7hr1_03abb_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_14 :
    m7hr1_03abb_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_15 :
    m7hr1_03abb_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_16 :
    m7hr1_03abb_odBoxOk 13
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_17 :
    m7hr1_03abb_odBoxOk 13
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_18 :
    m7hr1_03abb_odBoxOk 13
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_19 :
    m7hr1_03abb_odBoxOk 13
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_20 :
    m7hr1_03abb_odBoxOk 13
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_21 :
    m7hr1_03abb_odBoxOk 13
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_22 :
    m7hr1_03abb_odBoxOk 13
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_23 :
    m7hr1_03abb_odBoxOk 13
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_24 :
    m7hr1_03abb_odBoxOk 13
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_25 :
    m7hr1_03abb_odBoxOk 13
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_26 :
    m7hr1_03abb_odBoxOk 13
      ⟨57, 61, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_27 :
    m7hr1_03abb_odBoxOk 13
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_28 :
    m7hr1_03abb_odBoxOk 13
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_29 :
    m7hr1_03abb_odBoxOk 13
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_30 :
    m7hr1_03abb_odBoxOk 13
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_31 :
    m7hr1_03abb_odBoxOk 13
      ⟨77, 81, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_32 :
    m7hr1_03abb_odBoxOk 13
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_33 :
    m7hr1_03abb_odBoxOk 13
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od13_34 :
    m7hr1_03abb_odBoxOk 13
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 13
      48 1 14 1 m7hr1_03abb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od13_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od14_0 :
    m7hr1_03abb_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_1 :
    m7hr1_03abb_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_2 :
    m7hr1_03abb_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_3 :
    m7hr1_03abb_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_4 :
    m7hr1_03abb_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_5 :
    m7hr1_03abb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_6 :
    m7hr1_03abb_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_7 :
    m7hr1_03abb_odBoxOk 14
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_8 :
    m7hr1_03abb_odBoxOk 14
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_9 :
    m7hr1_03abb_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_10 :
    m7hr1_03abb_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_11 :
    m7hr1_03abb_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_12 :
    m7hr1_03abb_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_13 :
    m7hr1_03abb_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_14 :
    m7hr1_03abb_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_15 :
    m7hr1_03abb_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_16 :
    m7hr1_03abb_odBoxOk 14
      ⟨85, 89, 4, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_17 :
    m7hr1_03abb_odBoxOk 14
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_18 :
    m7hr1_03abb_odBoxOk 14
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_19 :
    m7hr1_03abb_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_20 :
    m7hr1_03abb_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_21 :
    m7hr1_03abb_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_22 :
    m7hr1_03abb_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_23 :
    m7hr1_03abb_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_24 :
    m7hr1_03abb_odBoxOk 14
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_25 :
    m7hr1_03abb_odBoxOk 14
      ⟨121, 129, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_26 :
    m7hr1_03abb_odBoxOk 14
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_27 :
    m7hr1_03abb_odBoxOk 14
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_28 :
    m7hr1_03abb_odBoxOk 14
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_29 :
    m7hr1_03abb_odBoxOk 14
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_30 :
    m7hr1_03abb_odBoxOk 14
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_31 :
    m7hr1_03abb_odBoxOk 14
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_32 :
    m7hr1_03abb_odBoxOk 14
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od14_33 :
    m7hr1_03abb_odBoxOk 14
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 14
      48 1 15 1 m7hr1_03abb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od14_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od15_0 :
    m7hr1_03abb_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_1 :
    m7hr1_03abb_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_2 :
    m7hr1_03abb_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_3 :
    m7hr1_03abb_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_4 :
    m7hr1_03abb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_5 :
    m7hr1_03abb_odBoxOk 15
      ⟨69, 70, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_6 :
    m7hr1_03abb_odBoxOk 15
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_7 :
    m7hr1_03abb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_8 :
    m7hr1_03abb_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_9 :
    m7hr1_03abb_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_10 :
    m7hr1_03abb_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_11 :
    m7hr1_03abb_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_12 :
    m7hr1_03abb_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_13 :
    m7hr1_03abb_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_14 :
    m7hr1_03abb_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_15 :
    m7hr1_03abb_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_16 :
    m7hr1_03abb_odBoxOk 15
      ⟨87, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_17 :
    m7hr1_03abb_odBoxOk 15
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_18 :
    m7hr1_03abb_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_19 :
    m7hr1_03abb_odBoxOk 15
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_20 :
    m7hr1_03abb_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_21 :
    m7hr1_03abb_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_22 :
    m7hr1_03abb_odBoxOk 15
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_23 :
    m7hr1_03abb_odBoxOk 15
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_24 :
    m7hr1_03abb_odBoxOk 15
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_25 :
    m7hr1_03abb_odBoxOk 15
      ⟨121, 129, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_26 :
    m7hr1_03abb_odBoxOk 15
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_27 :
    m7hr1_03abb_odBoxOk 15
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_28 :
    m7hr1_03abb_odBoxOk 15
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_29 :
    m7hr1_03abb_odBoxOk 15
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_30 :
    m7hr1_03abb_odBoxOk 15
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_31 :
    m7hr1_03abb_odBoxOk 15
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_32 :
    m7hr1_03abb_odBoxOk 15
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od15_33 :
    m7hr1_03abb_odBoxOk 15
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 15
      48 1 16 1 m7hr1_03abb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od15_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr1_03abb_od16_0 :
    m7hr1_03abb_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_1 :
    m7hr1_03abb_odBoxOk 16
      ⟨69, 70, 4, 31, 13, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_2 :
    m7hr1_03abb_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_3 :
    m7hr1_03abb_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_4 :
    m7hr1_03abb_odBoxOk 16
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_5 :
    m7hr1_03abb_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_6 :
    m7hr1_03abb_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_7 :
    m7hr1_03abb_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_8 :
    m7hr1_03abb_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_9 :
    m7hr1_03abb_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_10 :
    m7hr1_03abb_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_11 :
    m7hr1_03abb_odBoxOk 16
      ⟨43, 45, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_12 :
    m7hr1_03abb_odBoxOk 16
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_13 :
    m7hr1_03abb_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_14 :
    m7hr1_03abb_odBoxOk 16
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_15 :
    m7hr1_03abb_odBoxOk 16
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_16 :
    m7hr1_03abb_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_17 :
    m7hr1_03abb_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_18 :
    m7hr1_03abb_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_19 :
    m7hr1_03abb_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_20 :
    m7hr1_03abb_odBoxOk 16
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_21 :
    m7hr1_03abb_odBoxOk 16
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_22 :
    m7hr1_03abb_odBoxOk 16
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_23 :
    m7hr1_03abb_odBoxOk 16
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_24 :
    m7hr1_03abb_odBoxOk 16
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_25 :
    m7hr1_03abb_odBoxOk 16
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_26 :
    m7hr1_03abb_odBoxOk 16
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03abb_od16_27 :
    m7hr1_03abb_odBoxOk 16
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_03abb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03abb_pPos m7hr1_03abb_pNeg m7hr1_03abb_pPosCol m7hr1_03abb_pNegCol
      4117 4120 10923 10926 8000 16
      48 1 17 1 m7hr1_03abb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03abb_od16_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
