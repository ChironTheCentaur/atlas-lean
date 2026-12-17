/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1302Core

/-!
# Mixed Odd Chunk 10 for `[0.515,0.516]x[1.409,1.4095]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..13]` for `m9t13_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_02_od10_0 :
    m9t13_02_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_1 :
    m9t13_02_odBoxOk 10
      ⟨89, 91, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_2 :
    m9t13_02_odBoxOk 10
      ⟨91, 93, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_3 :
    m9t13_02_odBoxOk 10
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_4 :
    m9t13_02_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_5 :
    m9t13_02_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_6 :
    m9t13_02_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_7 :
    m9t13_02_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_8 :
    m9t13_02_odBoxOk 10
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_9 :
    m9t13_02_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_10 :
    m9t13_02_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_11 :
    m9t13_02_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_12 :
    m9t13_02_odBoxOk 10
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_13 :
    m9t13_02_odBoxOk 10
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_14 :
    m9t13_02_odBoxOk 10
      ⟨115, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_15 :
    m9t13_02_odBoxOk 10
      ⟨119, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_16 :
    m9t13_02_odBoxOk 10
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_17 :
    m9t13_02_odBoxOk 10
      ⟨127, 131, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_18 :
    m9t13_02_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_19 :
    m9t13_02_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_20 :
    m9t13_02_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_21 :
    m9t13_02_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_22 :
    m9t13_02_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_23 :
    m9t13_02_odBoxOk 10
      ⟨151, 159, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_24 :
    m9t13_02_odBoxOk 10
      ⟨159, 167, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_25 :
    m9t13_02_odBoxOk 10
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_26 :
    m9t13_02_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_27 :
    m9t13_02_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_28 :
    m9t13_02_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_29 :
    m9t13_02_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_30 :
    m9t13_02_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_31 :
    m9t13_02_odBoxOk 10
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_32 :
    m9t13_02_odBoxOk 10
      ⟨223, 239, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_33 :
    m9t13_02_odBoxOk 10
      ⟨239, 255, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_34 :
    m9t13_02_odBoxOk 10
      ⟨255, 271, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_35 :
    m9t13_02_odBoxOk 10
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_36 :
    m9t13_02_odBoxOk 10
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_37 :
    m9t13_02_odBoxOk 10
      ⟨303, 319, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_38 :
    m9t13_02_odBoxOk 10
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_39 :
    m9t13_02_odBoxOk 10
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_40 :
    m9t13_02_odBoxOk 10
      ⟨351, 383, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od10_41 :
    m9t13_02_odBoxOk 10
      ⟨383, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_02_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_02_pPos m9t13_02_pNeg m9t13_02_pPosCol m9t13_02_pNegCol
      1030 1032 2818 2819 2000 10
      48 1 11 1 m9t13_02_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od10_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_02_od11_0 :
    m9t13_02_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_1 :
    m9t13_02_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_2 :
    m9t13_02_odBoxOk 11
      ⟨50, 51, 4, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_3 :
    m9t13_02_odBoxOk 11
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_4 :
    m9t13_02_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_5 :
    m9t13_02_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_6 :
    m9t13_02_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_7 :
    m9t13_02_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_8 :
    m9t13_02_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_9 :
    m9t13_02_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_10 :
    m9t13_02_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_11 :
    m9t13_02_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_12 :
    m9t13_02_odBoxOk 11
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_13 :
    m9t13_02_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_14 :
    m9t13_02_odBoxOk 11
      ⟨32, 33, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_15 :
    m9t13_02_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_16 :
    m9t13_02_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_17 :
    m9t13_02_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_18 :
    m9t13_02_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_19 :
    m9t13_02_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_20 :
    m9t13_02_odBoxOk 11
      ⟨19, 20, 1, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_21 :
    m9t13_02_odBoxOk 11
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_22 :
    m9t13_02_odBoxOk 11
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_23 :
    m9t13_02_odBoxOk 11
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_24 :
    m9t13_02_odBoxOk 11
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_25 :
    m9t13_02_odBoxOk 11
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_26 :
    m9t13_02_odBoxOk 11
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_27 :
    m9t13_02_odBoxOk 11
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_28 :
    m9t13_02_odBoxOk 11
      ⟨27, 29, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_29 :
    m9t13_02_odBoxOk 11
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_30 :
    m9t13_02_odBoxOk 11
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_31 :
    m9t13_02_odBoxOk 11
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_32 :
    m9t13_02_odBoxOk 11
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_33 :
    m9t13_02_odBoxOk 11
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_34 :
    m9t13_02_odBoxOk 11
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_35 :
    m9t13_02_odBoxOk 11
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_36 :
    m9t13_02_odBoxOk 11
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od11_37 :
    m9t13_02_odBoxOk 11
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_02_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_02_pPos m9t13_02_pNeg m9t13_02_pPosCol m9t13_02_pNegCol
      1030 1032 2818 2819 2000 11
      48 1 12 1 m9t13_02_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od11_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_02_od12_0 :
    m9t13_02_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_1 :
    m9t13_02_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_2 :
    m9t13_02_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_3 :
    m9t13_02_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_4 :
    m9t13_02_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_5 :
    m9t13_02_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_6 :
    m9t13_02_odBoxOk 12
      ⟨29, 30, 2, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_7 :
    m9t13_02_odBoxOk 12
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_8 :
    m9t13_02_odBoxOk 12
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_9 :
    m9t13_02_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_10 :
    m9t13_02_odBoxOk 12
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_11 :
    m9t13_02_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_12 :
    m9t13_02_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_13 :
    m9t13_02_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_14 :
    m9t13_02_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_15 :
    m9t13_02_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_16 :
    m9t13_02_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_17 :
    m9t13_02_odBoxOk 12
      ⟨20, 21, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_18 :
    m9t13_02_odBoxOk 12
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_19 :
    m9t13_02_odBoxOk 12
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_20 :
    m9t13_02_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_21 :
    m9t13_02_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_22 :
    m9t13_02_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_23 :
    m9t13_02_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_24 :
    m9t13_02_odBoxOk 12
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_25 :
    m9t13_02_odBoxOk 12
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_26 :
    m9t13_02_odBoxOk 12
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_27 :
    m9t13_02_odBoxOk 12
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_28 :
    m9t13_02_odBoxOk 12
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_29 :
    m9t13_02_odBoxOk 12
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_30 :
    m9t13_02_odBoxOk 12
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_31 :
    m9t13_02_odBoxOk 12
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_32 :
    m9t13_02_odBoxOk 12
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od12_33 :
    m9t13_02_odBoxOk 12
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_02_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_02_pPos m9t13_02_pNeg m9t13_02_pPosCol m9t13_02_pNegCol
      1030 1032 2818 2819 2000 12
      48 1 13 1 m9t13_02_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od12_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_02_od13_0 :
    m9t13_02_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_1 :
    m9t13_02_odBoxOk 13
      ⟨57, 59, 4, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_2 :
    m9t13_02_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_3 :
    m9t13_02_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_4 :
    m9t13_02_odBoxOk 13
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_5 :
    m9t13_02_odBoxOk 13
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_6 :
    m9t13_02_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_7 :
    m9t13_02_odBoxOk 13
      ⟨67, 69, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_8 :
    m9t13_02_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_9 :
    m9t13_02_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_10 :
    m9t13_02_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_11 :
    m9t13_02_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_12 :
    m9t13_02_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_13 :
    m9t13_02_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_14 :
    m9t13_02_odBoxOk 13
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_15 :
    m9t13_02_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_16 :
    m9t13_02_odBoxOk 13
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_17 :
    m9t13_02_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_18 :
    m9t13_02_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_19 :
    m9t13_02_odBoxOk 13
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_20 :
    m9t13_02_odBoxOk 13
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_21 :
    m9t13_02_odBoxOk 13
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_22 :
    m9t13_02_odBoxOk 13
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_23 :
    m9t13_02_odBoxOk 13
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_24 :
    m9t13_02_odBoxOk 13
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_25 :
    m9t13_02_odBoxOk 13
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_26 :
    m9t13_02_odBoxOk 13
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_27 :
    m9t13_02_odBoxOk 13
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_28 :
    m9t13_02_odBoxOk 13
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_29 :
    m9t13_02_odBoxOk 13
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_02_od13_30 :
    m9t13_02_odBoxOk 13
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_02_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_02_pPos m9t13_02_pNeg m9t13_02_pPosCol m9t13_02_pNegCol
      1030 1032 2818 2819 2000 13
      48 1 14 1 m9t13_02_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_02_od13_30 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
