/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806aCore

/-!
# Mixed Odd Chunk 15 for `[0.516,0.5165]x[1.399,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..31]` for `m9t08_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06a_od25_0 :
    m9t08_06a_odBoxOk 25
      ⟨104, 105, 4, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_1 :
    m9t08_06a_odBoxOk 25
      ⟨105, 106, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_2 :
    m9t08_06a_odBoxOk 25
      ⟨106, 107, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_3 :
    m9t08_06a_odBoxOk 25
      ⟨107, 108, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_4 :
    m9t08_06a_odBoxOk 25
      ⟨54, 55, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_5 :
    m9t08_06a_odBoxOk 25
      ⟨55, 56, 2, 33, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_6 :
    m9t08_06a_odBoxOk 25
      ⟨56, 57, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_7 :
    m9t08_06a_odBoxOk 25
      ⟨57, 58, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_8 :
    m9t08_06a_odBoxOk 25
      ⟨58, 59, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_9 :
    m9t08_06a_odBoxOk 25
      ⟨59, 60, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_10 :
    m9t08_06a_odBoxOk 25
      ⟨30, 31, 1, 30, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_11 :
    m9t08_06a_odBoxOk 25
      ⟨31, 32, 1, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_12 :
    m9t08_06a_odBoxOk 25
      ⟨32, 33, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_13 :
    m9t08_06a_odBoxOk 25
      ⟨33, 34, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_14 :
    m9t08_06a_odBoxOk 25
      ⟨34, 35, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_15 :
    m9t08_06a_odBoxOk 25
      ⟨35, 36, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_16 :
    m9t08_06a_odBoxOk 25
      ⟨36, 37, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_17 :
    m9t08_06a_odBoxOk 25
      ⟨37, 38, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_18 :
    m9t08_06a_odBoxOk 25
      ⟨38, 39, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_19 :
    m9t08_06a_odBoxOk 25
      ⟨39, 40, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_20 :
    m9t08_06a_odBoxOk 25
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_21 :
    m9t08_06a_odBoxOk 25
      ⟨41, 42, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_22 :
    m9t08_06a_odBoxOk 25
      ⟨42, 43, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_23 :
    m9t08_06a_odBoxOk 25
      ⟨43, 44, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_24 :
    m9t08_06a_odBoxOk 25
      ⟨44, 46, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_25 :
    m9t08_06a_odBoxOk 25
      ⟨46, 48, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_26 :
    m9t08_06a_odBoxOk 25
      ⟨48, 50, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_27 :
    m9t08_06a_odBoxOk 25
      ⟨50, 52, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_28 :
    m9t08_06a_odBoxOk 25
      ⟨52, 54, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_29 :
    m9t08_06a_odBoxOk 25
      ⟨54, 56, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_30 :
    m9t08_06a_odBoxOk 25
      ⟨56, 58, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od25_31 :
    m9t08_06a_odBoxOk 25
      ⟨58, 60, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 25
      60 1 26 1 m9t08_06a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od25_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06a_od26_0 :
    m9t08_06a_odBoxOk 26
      ⟨108, 109, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_1 :
    m9t08_06a_odBoxOk 26
      ⟨109, 110, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_2 :
    m9t08_06a_odBoxOk 26
      ⟨110, 111, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_3 :
    m9t08_06a_odBoxOk 26
      ⟨111, 113, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_4 :
    m9t08_06a_odBoxOk 26
      ⟨113, 115, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_5 :
    m9t08_06a_odBoxOk 26
      ⟨115, 117, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_6 :
    m9t08_06a_odBoxOk 26
      ⟨117, 119, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_7 :
    m9t08_06a_odBoxOk 26
      ⟨119, 121, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_8 :
    m9t08_06a_odBoxOk 26
      ⟨121, 123, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_9 :
    m9t08_06a_odBoxOk 26
      ⟨123, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_10 :
    m9t08_06a_odBoxOk 26
      ⟨125, 127, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_11 :
    m9t08_06a_odBoxOk 26
      ⟨127, 129, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_12 :
    m9t08_06a_odBoxOk 26
      ⟨129, 131, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_13 :
    m9t08_06a_odBoxOk 26
      ⟨131, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_14 :
    m9t08_06a_odBoxOk 26
      ⟨133, 137, 4, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_15 :
    m9t08_06a_odBoxOk 26
      ⟨137, 141, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_16 :
    m9t08_06a_odBoxOk 26
      ⟨141, 145, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_17 :
    m9t08_06a_odBoxOk 26
      ⟨145, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_18 :
    m9t08_06a_odBoxOk 26
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_19 :
    m9t08_06a_odBoxOk 26
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_20 :
    m9t08_06a_odBoxOk 26
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_21 :
    m9t08_06a_odBoxOk 26
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_22 :
    m9t08_06a_odBoxOk 26
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_23 :
    m9t08_06a_odBoxOk 26
      ⟨169, 173, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_24 :
    m9t08_06a_odBoxOk 26
      ⟨173, 177, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_25 :
    m9t08_06a_odBoxOk 26
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_26 :
    m9t08_06a_odBoxOk 26
      ⟨181, 189, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_27 :
    m9t08_06a_odBoxOk 26
      ⟨189, 197, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_28 :
    m9t08_06a_odBoxOk 26
      ⟨197, 205, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_29 :
    m9t08_06a_odBoxOk 26
      ⟨205, 213, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_30 :
    m9t08_06a_odBoxOk 26
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_31 :
    m9t08_06a_odBoxOk 26
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od26_32 :
    m9t08_06a_odBoxOk 26
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 26
      60 1 27 1 m9t08_06a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od26_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06a_od27_0 :
    m9t08_06a_odBoxOk 27
      ⟨112, 113, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_1 :
    m9t08_06a_odBoxOk 27
      ⟨113, 114, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_2 :
    m9t08_06a_odBoxOk 27
      ⟨114, 115, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_3 :
    m9t08_06a_odBoxOk 27
      ⟨115, 117, 4, 32, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_4 :
    m9t08_06a_odBoxOk 27
      ⟨117, 119, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_5 :
    m9t08_06a_odBoxOk 27
      ⟨119, 121, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_6 :
    m9t08_06a_odBoxOk 27
      ⟨121, 123, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_7 :
    m9t08_06a_odBoxOk 27
      ⟨123, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_8 :
    m9t08_06a_odBoxOk 27
      ⟨125, 127, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_9 :
    m9t08_06a_odBoxOk 27
      ⟨127, 131, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_10 :
    m9t08_06a_odBoxOk 27
      ⟨131, 135, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_11 :
    m9t08_06a_odBoxOk 27
      ⟨135, 139, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_12 :
    m9t08_06a_odBoxOk 27
      ⟨139, 143, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_13 :
    m9t08_06a_odBoxOk 27
      ⟨143, 147, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_14 :
    m9t08_06a_odBoxOk 27
      ⟨147, 151, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_15 :
    m9t08_06a_odBoxOk 27
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_16 :
    m9t08_06a_odBoxOk 27
      ⟨155, 159, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_17 :
    m9t08_06a_odBoxOk 27
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_18 :
    m9t08_06a_odBoxOk 27
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_19 :
    m9t08_06a_odBoxOk 27
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_20 :
    m9t08_06a_odBoxOk 27
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_21 :
    m9t08_06a_odBoxOk 27
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_22 :
    m9t08_06a_odBoxOk 27
      ⟨179, 187, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_23 :
    m9t08_06a_odBoxOk 27
      ⟨187, 195, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_24 :
    m9t08_06a_odBoxOk 27
      ⟨195, 203, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_25 :
    m9t08_06a_odBoxOk 27
      ⟨203, 211, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_26 :
    m9t08_06a_odBoxOk 27
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_27 :
    m9t08_06a_odBoxOk 27
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_28 :
    m9t08_06a_odBoxOk 27
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od27_29 :
    m9t08_06a_odBoxOk 27
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 27
      60 1 28 1 m9t08_06a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od27_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06a_od28_0 :
    m9t08_06a_odBoxOk 28
      ⟨58, 59, 2, 31, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_1 :
    m9t08_06a_odBoxOk 28
      ⟨118, 119, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_2 :
    m9t08_06a_odBoxOk 28
      ⟨119, 121, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_3 :
    m9t08_06a_odBoxOk 28
      ⟨121, 123, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_4 :
    m9t08_06a_odBoxOk 28
      ⟨123, 125, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_5 :
    m9t08_06a_odBoxOk 28
      ⟨125, 127, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_6 :
    m9t08_06a_odBoxOk 28
      ⟨127, 129, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_7 :
    m9t08_06a_odBoxOk 28
      ⟨129, 131, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_8 :
    m9t08_06a_odBoxOk 28
      ⟨131, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_9 :
    m9t08_06a_odBoxOk 28
      ⟨133, 135, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_10 :
    m9t08_06a_odBoxOk 28
      ⟨135, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_11 :
    m9t08_06a_odBoxOk 28
      ⟨137, 139, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_12 :
    m9t08_06a_odBoxOk 28
      ⟨139, 143, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_13 :
    m9t08_06a_odBoxOk 28
      ⟨143, 147, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_14 :
    m9t08_06a_odBoxOk 28
      ⟨147, 151, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_15 :
    m9t08_06a_odBoxOk 28
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_16 :
    m9t08_06a_odBoxOk 28
      ⟨155, 159, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_17 :
    m9t08_06a_odBoxOk 28
      ⟨159, 163, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_18 :
    m9t08_06a_odBoxOk 28
      ⟨163, 167, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_19 :
    m9t08_06a_odBoxOk 28
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_20 :
    m9t08_06a_odBoxOk 28
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_21 :
    m9t08_06a_odBoxOk 28
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_22 :
    m9t08_06a_odBoxOk 28
      ⟨179, 183, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_23 :
    m9t08_06a_odBoxOk 28
      ⟨183, 191, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_24 :
    m9t08_06a_odBoxOk 28
      ⟨191, 199, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_25 :
    m9t08_06a_odBoxOk 28
      ⟨199, 207, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_26 :
    m9t08_06a_odBoxOk 28
      ⟨207, 215, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_27 :
    m9t08_06a_odBoxOk 28
      ⟨215, 223, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_28 :
    m9t08_06a_odBoxOk 28
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od28_29 :
    m9t08_06a_odBoxOk 28
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 28
      60 1 29 1 m9t08_06a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od28_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06a_od29_0 :
    m9t08_06a_odBoxOk 29
      ⟨60, 61, 2, 30, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_1 :
    m9t08_06a_odBoxOk 29
      ⟨122, 123, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_2 :
    m9t08_06a_odBoxOk 29
      ⟨123, 125, 4, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_3 :
    m9t08_06a_odBoxOk 29
      ⟨125, 127, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_4 :
    m9t08_06a_odBoxOk 29
      ⟨127, 129, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_5 :
    m9t08_06a_odBoxOk 29
      ⟨129, 131, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_6 :
    m9t08_06a_odBoxOk 29
      ⟨131, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_7 :
    m9t08_06a_odBoxOk 29
      ⟨133, 137, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_8 :
    m9t08_06a_odBoxOk 29
      ⟨137, 141, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_9 :
    m9t08_06a_odBoxOk 29
      ⟨141, 145, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_10 :
    m9t08_06a_odBoxOk 29
      ⟨145, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_11 :
    m9t08_06a_odBoxOk 29
      ⟨149, 153, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_12 :
    m9t08_06a_odBoxOk 29
      ⟨153, 157, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_13 :
    m9t08_06a_odBoxOk 29
      ⟨157, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_14 :
    m9t08_06a_odBoxOk 29
      ⟨161, 165, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_15 :
    m9t08_06a_odBoxOk 29
      ⟨165, 169, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_16 :
    m9t08_06a_odBoxOk 29
      ⟨169, 173, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_17 :
    m9t08_06a_odBoxOk 29
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_18 :
    m9t08_06a_odBoxOk 29
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_19 :
    m9t08_06a_odBoxOk 29
      ⟨181, 189, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_20 :
    m9t08_06a_odBoxOk 29
      ⟨189, 197, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_21 :
    m9t08_06a_odBoxOk 29
      ⟨197, 205, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_22 :
    m9t08_06a_odBoxOk 29
      ⟨205, 213, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_23 :
    m9t08_06a_odBoxOk 29
      ⟨213, 221, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_24 :
    m9t08_06a_odBoxOk 29
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_25 :
    m9t08_06a_odBoxOk 29
      ⟨458, 469, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od29_26 :
    m9t08_06a_odBoxOk 29
      ⟨469, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 29
      60 1 30 1 m9t08_06a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od29_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06a_od30_0 :
    m9t08_06a_odBoxOk 30
      ⟨62, 63, 2, 29, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_1 :
    m9t08_06a_odBoxOk 30
      ⟨126, 127, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_2 :
    m9t08_06a_odBoxOk 30
      ⟨127, 129, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_3 :
    m9t08_06a_odBoxOk 30
      ⟨129, 131, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_4 :
    m9t08_06a_odBoxOk 30
      ⟨131, 133, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_5 :
    m9t08_06a_odBoxOk 30
      ⟨133, 135, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_6 :
    m9t08_06a_odBoxOk 30
      ⟨135, 137, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_7 :
    m9t08_06a_odBoxOk 30
      ⟨137, 139, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_8 :
    m9t08_06a_odBoxOk 30
      ⟨139, 141, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_9 :
    m9t08_06a_odBoxOk 30
      ⟨141, 143, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_10 :
    m9t08_06a_odBoxOk 30
      ⟨143, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_11 :
    m9t08_06a_odBoxOk 30
      ⟨145, 149, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_12 :
    m9t08_06a_odBoxOk 30
      ⟨149, 153, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_13 :
    m9t08_06a_odBoxOk 30
      ⟨153, 157, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_14 :
    m9t08_06a_odBoxOk 30
      ⟨157, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_15 :
    m9t08_06a_odBoxOk 30
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_16 :
    m9t08_06a_odBoxOk 30
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_17 :
    m9t08_06a_odBoxOk 30
      ⟨169, 173, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_18 :
    m9t08_06a_odBoxOk 30
      ⟨173, 177, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_19 :
    m9t08_06a_odBoxOk 30
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_20 :
    m9t08_06a_odBoxOk 30
      ⟨181, 185, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_21 :
    m9t08_06a_odBoxOk 30
      ⟨185, 189, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_22 :
    m9t08_06a_odBoxOk 30
      ⟨189, 197, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_23 :
    m9t08_06a_odBoxOk 30
      ⟨197, 205, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_24 :
    m9t08_06a_odBoxOk 30
      ⟨205, 213, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_25 :
    m9t08_06a_odBoxOk 30
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_26 :
    m9t08_06a_odBoxOk 30
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od30_27 :
    m9t08_06a_odBoxOk 30
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 30
      60 1 31 1 m9t08_06a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od30_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06a_od31_0 :
    m9t08_06a_odBoxOk 31
      ⟨64, 65, 2, 28, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_1 :
    m9t08_06a_odBoxOk 31
      ⟨130, 131, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_2 :
    m9t08_06a_odBoxOk 31
      ⟨131, 133, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_3 :
    m9t08_06a_odBoxOk 31
      ⟨133, 135, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_4 :
    m9t08_06a_odBoxOk 31
      ⟨135, 137, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_5 :
    m9t08_06a_odBoxOk 31
      ⟨137, 139, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_6 :
    m9t08_06a_odBoxOk 31
      ⟨139, 143, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_7 :
    m9t08_06a_odBoxOk 31
      ⟨143, 147, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_8 :
    m9t08_06a_odBoxOk 31
      ⟨147, 151, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_9 :
    m9t08_06a_odBoxOk 31
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_10 :
    m9t08_06a_odBoxOk 31
      ⟨155, 159, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_11 :
    m9t08_06a_odBoxOk 31
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_12 :
    m9t08_06a_odBoxOk 31
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_13 :
    m9t08_06a_odBoxOk 31
      ⟨167, 171, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_14 :
    m9t08_06a_odBoxOk 31
      ⟨171, 175, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_15 :
    m9t08_06a_odBoxOk 31
      ⟨175, 179, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_16 :
    m9t08_06a_odBoxOk 31
      ⟨179, 183, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_17 :
    m9t08_06a_odBoxOk 31
      ⟨183, 191, 4, 15, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_18 :
    m9t08_06a_odBoxOk 31
      ⟨191, 199, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_19 :
    m9t08_06a_odBoxOk 31
      ⟨199, 207, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_20 :
    m9t08_06a_odBoxOk 31
      ⟨207, 215, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_21 :
    m9t08_06a_odBoxOk 31
      ⟨215, 223, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_22 :
    m9t08_06a_odBoxOk 31
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06a_od31_23 :
    m9t08_06a_odBoxOk 31
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06a_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_pPos m9t08_06a_pNeg m9t08_06a_pPosCol m9t08_06a_pNegCol
      1032 1033 2798 2799 2000 31
      60 1 32 1 m9t08_06a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_od31_23 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
