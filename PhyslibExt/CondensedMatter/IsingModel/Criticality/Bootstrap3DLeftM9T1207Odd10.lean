/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1207Core

/-!
# Mixed Odd Chunk 10 for `[0.516,0.517]x[1.4075,1.408]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..13]` for `m9t12_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_07_od10_0 :
    m9t12_07_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_1 :
    m9t12_07_odBoxOk 10
      ⟨89, 91, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_2 :
    m9t12_07_odBoxOk 10
      ⟨91, 93, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_3 :
    m9t12_07_odBoxOk 10
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_4 :
    m9t12_07_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_5 :
    m9t12_07_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_6 :
    m9t12_07_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_7 :
    m9t12_07_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_8 :
    m9t12_07_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_9 :
    m9t12_07_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_10 :
    m9t12_07_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_11 :
    m9t12_07_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_12 :
    m9t12_07_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_13 :
    m9t12_07_odBoxOk 10
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_14 :
    m9t12_07_odBoxOk 10
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_15 :
    m9t12_07_odBoxOk 10
      ⟨117, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_16 :
    m9t12_07_odBoxOk 10
      ⟨121, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_17 :
    m9t12_07_odBoxOk 10
      ⟨125, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_18 :
    m9t12_07_odBoxOk 10
      ⟨129, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_19 :
    m9t12_07_odBoxOk 10
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_20 :
    m9t12_07_odBoxOk 10
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_21 :
    m9t12_07_odBoxOk 10
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_22 :
    m9t12_07_odBoxOk 10
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_23 :
    m9t12_07_odBoxOk 10
      ⟨149, 157, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_24 :
    m9t12_07_odBoxOk 10
      ⟨157, 165, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_25 :
    m9t12_07_odBoxOk 10
      ⟨165, 173, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_26 :
    m9t12_07_odBoxOk 10
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_27 :
    m9t12_07_odBoxOk 10
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_28 :
    m9t12_07_odBoxOk 10
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_29 :
    m9t12_07_odBoxOk 10
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_30 :
    m9t12_07_odBoxOk 10
      ⟨205, 213, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_31 :
    m9t12_07_odBoxOk 10
      ⟨213, 229, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_32 :
    m9t12_07_odBoxOk 10
      ⟨229, 245, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_33 :
    m9t12_07_odBoxOk 10
      ⟨245, 261, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_34 :
    m9t12_07_odBoxOk 10
      ⟨261, 277, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_35 :
    m9t12_07_odBoxOk 10
      ⟨277, 293, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_36 :
    m9t12_07_odBoxOk 10
      ⟨293, 309, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_37 :
    m9t12_07_odBoxOk 10
      ⟨309, 325, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_38 :
    m9t12_07_odBoxOk 10
      ⟨325, 341, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_39 :
    m9t12_07_odBoxOk 10
      ⟨341, 373, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od10_40 :
    m9t12_07_odBoxOk 10
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_07_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 10
      48 1 11 1 m9t12_07_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od10_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_07_od11_0 :
    m9t12_07_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_1 :
    m9t12_07_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_2 :
    m9t12_07_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_3 :
    m9t12_07_odBoxOk 11
      ⟨101, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_4 :
    m9t12_07_odBoxOk 11
      ⟨103, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_5 :
    m9t12_07_odBoxOk 11
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_6 :
    m9t12_07_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_7 :
    m9t12_07_odBoxOk 11
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_8 :
    m9t12_07_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_9 :
    m9t12_07_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_10 :
    m9t12_07_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_11 :
    m9t12_07_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_12 :
    m9t12_07_odBoxOk 11
      ⟨119, 121, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_13 :
    m9t12_07_odBoxOk 11
      ⟨121, 125, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_14 :
    m9t12_07_odBoxOk 11
      ⟨125, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_15 :
    m9t12_07_odBoxOk 11
      ⟨129, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_16 :
    m9t12_07_odBoxOk 11
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_17 :
    m9t12_07_odBoxOk 11
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_18 :
    m9t12_07_odBoxOk 11
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_19 :
    m9t12_07_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_20 :
    m9t12_07_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_21 :
    m9t12_07_odBoxOk 11
      ⟨153, 161, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_22 :
    m9t12_07_odBoxOk 11
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_23 :
    m9t12_07_odBoxOk 11
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_24 :
    m9t12_07_odBoxOk 11
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_25 :
    m9t12_07_odBoxOk 11
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_26 :
    m9t12_07_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_27 :
    m9t12_07_odBoxOk 11
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_28 :
    m9t12_07_odBoxOk 11
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_29 :
    m9t12_07_odBoxOk 11
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_30 :
    m9t12_07_odBoxOk 11
      ⟨225, 241, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_31 :
    m9t12_07_odBoxOk 11
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_32 :
    m9t12_07_odBoxOk 11
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_33 :
    m9t12_07_odBoxOk 11
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_34 :
    m9t12_07_odBoxOk 11
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_35 :
    m9t12_07_odBoxOk 11
      ⟨305, 321, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_36 :
    m9t12_07_odBoxOk 11
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_37 :
    m9t12_07_odBoxOk 11
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od11_38 :
    m9t12_07_odBoxOk 11
      ⟨353, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_07_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 11
      48 1 12 1 m9t12_07_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od11_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_07_od12_0 :
    m9t12_07_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_1 :
    m9t12_07_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_2 :
    m9t12_07_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_3 :
    m9t12_07_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_4 :
    m9t12_07_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_5 :
    m9t12_07_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_6 :
    m9t12_07_odBoxOk 12
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_7 :
    m9t12_07_odBoxOk 12
      ⟨59, 61, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_8 :
    m9t12_07_odBoxOk 12
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_9 :
    m9t12_07_odBoxOk 12
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_10 :
    m9t12_07_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_11 :
    m9t12_07_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_12 :
    m9t12_07_odBoxOk 12
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_13 :
    m9t12_07_odBoxOk 12
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_14 :
    m9t12_07_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_15 :
    m9t12_07_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_16 :
    m9t12_07_odBoxOk 12
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_17 :
    m9t12_07_odBoxOk 12
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_18 :
    m9t12_07_odBoxOk 12
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_19 :
    m9t12_07_odBoxOk 12
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_20 :
    m9t12_07_odBoxOk 12
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_21 :
    m9t12_07_odBoxOk 12
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_22 :
    m9t12_07_odBoxOk 12
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_23 :
    m9t12_07_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_24 :
    m9t12_07_odBoxOk 12
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_25 :
    m9t12_07_odBoxOk 12
      ⟨111, 119, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_26 :
    m9t12_07_odBoxOk 12
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_27 :
    m9t12_07_odBoxOk 12
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_28 :
    m9t12_07_odBoxOk 12
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_29 :
    m9t12_07_odBoxOk 12
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_30 :
    m9t12_07_odBoxOk 12
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_31 :
    m9t12_07_odBoxOk 12
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_32 :
    m9t12_07_odBoxOk 12
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_33 :
    m9t12_07_odBoxOk 12
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od12_34 :
    m9t12_07_odBoxOk 12
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_07_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 12
      48 1 13 1 m9t12_07_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od12_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_07_od13_0 :
    m9t12_07_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_1 :
    m9t12_07_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_2 :
    m9t12_07_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_3 :
    m9t12_07_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_4 :
    m9t12_07_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_5 :
    m9t12_07_odBoxOk 13
      ⟨61, 62, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_6 :
    m9t12_07_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_7 :
    m9t12_07_odBoxOk 13
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_8 :
    m9t12_07_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_9 :
    m9t12_07_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_10 :
    m9t12_07_odBoxOk 13
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_11 :
    m9t12_07_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_12 :
    m9t12_07_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_13 :
    m9t12_07_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_14 :
    m9t12_07_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_15 :
    m9t12_07_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_16 :
    m9t12_07_odBoxOk 13
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_17 :
    m9t12_07_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_18 :
    m9t12_07_odBoxOk 13
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_19 :
    m9t12_07_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_20 :
    m9t12_07_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_21 :
    m9t12_07_odBoxOk 13
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_22 :
    m9t12_07_odBoxOk 13
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_23 :
    m9t12_07_odBoxOk 13
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_24 :
    m9t12_07_odBoxOk 13
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_25 :
    m9t12_07_odBoxOk 13
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_26 :
    m9t12_07_odBoxOk 13
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_27 :
    m9t12_07_odBoxOk 13
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_28 :
    m9t12_07_odBoxOk 13
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_29 :
    m9t12_07_odBoxOk 13
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_30 :
    m9t12_07_odBoxOk 13
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_31 :
    m9t12_07_odBoxOk 13
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_32 :
    m9t12_07_odBoxOk 13
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od13_33 :
    m9t12_07_odBoxOk 13
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_07_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 13
      48 1 14 1 m9t12_07_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od13_33 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
