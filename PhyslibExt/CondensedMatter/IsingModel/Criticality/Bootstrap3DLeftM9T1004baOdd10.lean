/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004baCore

/-!
# Mixed Odd Chunk 10 for `[0.5165,0.51675]x[1.402,1.4025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..13]` for `m9t10_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04ba_od10_0 :
    m9t10_04ba_odBoxOk 10
      ⟨44, 45, 4, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_1 :
    m9t10_04ba_odBoxOk 10
      ⟨45, 46, 4, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_2 :
    m9t10_04ba_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_3 :
    m9t10_04ba_odBoxOk 10
      ⟨93, 95, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_4 :
    m9t10_04ba_odBoxOk 10
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_5 :
    m9t10_04ba_odBoxOk 10
      ⟨97, 99, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_6 :
    m9t10_04ba_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_7 :
    m9t10_04ba_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_8 :
    m9t10_04ba_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_9 :
    m9t10_04ba_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_10 :
    m9t10_04ba_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_11 :
    m9t10_04ba_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_12 :
    m9t10_04ba_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_13 :
    m9t10_04ba_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_14 :
    m9t10_04ba_odBoxOk 10
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_15 :
    m9t10_04ba_odBoxOk 10
      ⟨117, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_16 :
    m9t10_04ba_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_17 :
    m9t10_04ba_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_18 :
    m9t10_04ba_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_19 :
    m9t10_04ba_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_20 :
    m9t10_04ba_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_21 :
    m9t10_04ba_odBoxOk 10
      ⟨129, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_22 :
    m9t10_04ba_odBoxOk 10
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_23 :
    m9t10_04ba_odBoxOk 10
      ⟨137, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_24 :
    m9t10_04ba_odBoxOk 10
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_25 :
    m9t10_04ba_odBoxOk 10
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_26 :
    m9t10_04ba_odBoxOk 10
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_27 :
    m9t10_04ba_odBoxOk 10
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_28 :
    m9t10_04ba_odBoxOk 10
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_29 :
    m9t10_04ba_odBoxOk 10
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_30 :
    m9t10_04ba_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_31 :
    m9t10_04ba_odBoxOk 10
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_32 :
    m9t10_04ba_odBoxOk 10
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_33 :
    m9t10_04ba_odBoxOk 10
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_34 :
    m9t10_04ba_odBoxOk 10
      ⟨181, 189, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_35 :
    m9t10_04ba_odBoxOk 10
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_36 :
    m9t10_04ba_odBoxOk 10
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_37 :
    m9t10_04ba_odBoxOk 10
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_38 :
    m9t10_04ba_odBoxOk 10
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_39 :
    m9t10_04ba_odBoxOk 10
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_40 :
    m9t10_04ba_odBoxOk 10
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_41 :
    m9t10_04ba_odBoxOk 10
      ⟨237, 245, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_42 :
    m9t10_04ba_odBoxOk 10
      ⟨245, 253, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_43 :
    m9t10_04ba_odBoxOk 10
      ⟨253, 261, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_44 :
    m9t10_04ba_odBoxOk 10
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_45 :
    m9t10_04ba_odBoxOk 10
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_46 :
    m9t10_04ba_odBoxOk 10
      ⟨277, 293, 8, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_47 :
    m9t10_04ba_odBoxOk 10
      ⟨293, 309, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_48 :
    m9t10_04ba_odBoxOk 10
      ⟨309, 325, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_49 :
    m9t10_04ba_odBoxOk 10
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_50 :
    m9t10_04ba_odBoxOk 10
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_51 :
    m9t10_04ba_odBoxOk 10
      ⟨714, 741, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od10_52 :
    m9t10_04ba_odBoxOk 10
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 10
      48 1 11 1 m9t10_04ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od10_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od11_0 :
    m9t10_04ba_odBoxOk 11
      ⟨48, 49, 4, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_1 :
    m9t10_04ba_odBoxOk 11
      ⟨98, 99, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_2 :
    m9t10_04ba_odBoxOk 11
      ⟨99, 100, 8, 36, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_3 :
    m9t10_04ba_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_4 :
    m9t10_04ba_odBoxOk 11
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_5 :
    m9t10_04ba_odBoxOk 11
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_6 :
    m9t10_04ba_odBoxOk 11
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_7 :
    m9t10_04ba_odBoxOk 11
      ⟨52, 53, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_8 :
    m9t10_04ba_odBoxOk 11
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_9 :
    m9t10_04ba_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_10 :
    m9t10_04ba_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_11 :
    m9t10_04ba_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_12 :
    m9t10_04ba_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_13 :
    m9t10_04ba_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_14 :
    m9t10_04ba_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_15 :
    m9t10_04ba_odBoxOk 11
      ⟨30, 31, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_16 :
    m9t10_04ba_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_17 :
    m9t10_04ba_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_18 :
    m9t10_04ba_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_19 :
    m9t10_04ba_odBoxOk 11
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_20 :
    m9t10_04ba_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_21 :
    m9t10_04ba_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_22 :
    m9t10_04ba_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_23 :
    m9t10_04ba_odBoxOk 11
      ⟨19, 20, 1, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_24 :
    m9t10_04ba_odBoxOk 11
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_25 :
    m9t10_04ba_odBoxOk 11
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_26 :
    m9t10_04ba_odBoxOk 11
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_27 :
    m9t10_04ba_odBoxOk 11
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_28 :
    m9t10_04ba_odBoxOk 11
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_29 :
    m9t10_04ba_odBoxOk 11
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_30 :
    m9t10_04ba_odBoxOk 11
      ⟨26, 28, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_31 :
    m9t10_04ba_odBoxOk 11
      ⟨28, 30, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_32 :
    m9t10_04ba_odBoxOk 11
      ⟨30, 32, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_33 :
    m9t10_04ba_odBoxOk 11
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_34 :
    m9t10_04ba_odBoxOk 11
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_35 :
    m9t10_04ba_odBoxOk 11
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_36 :
    m9t10_04ba_odBoxOk 11
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_37 :
    m9t10_04ba_odBoxOk 11
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_38 :
    m9t10_04ba_odBoxOk 11
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od11_39 :
    m9t10_04ba_odBoxOk 11
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 11
      48 1 12 1 m9t10_04ba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od11_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od12_0 :
    m9t10_04ba_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_1 :
    m9t10_04ba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_2 :
    m9t10_04ba_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_3 :
    m9t10_04ba_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_4 :
    m9t10_04ba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_5 :
    m9t10_04ba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_6 :
    m9t10_04ba_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_7 :
    m9t10_04ba_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_8 :
    m9t10_04ba_odBoxOk 12
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_9 :
    m9t10_04ba_odBoxOk 12
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_10 :
    m9t10_04ba_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_11 :
    m9t10_04ba_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_12 :
    m9t10_04ba_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_13 :
    m9t10_04ba_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_14 :
    m9t10_04ba_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_15 :
    m9t10_04ba_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_16 :
    m9t10_04ba_odBoxOk 12
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_17 :
    m9t10_04ba_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_18 :
    m9t10_04ba_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_19 :
    m9t10_04ba_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_20 :
    m9t10_04ba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_21 :
    m9t10_04ba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_22 :
    m9t10_04ba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_23 :
    m9t10_04ba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_24 :
    m9t10_04ba_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_25 :
    m9t10_04ba_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_26 :
    m9t10_04ba_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_27 :
    m9t10_04ba_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_28 :
    m9t10_04ba_odBoxOk 12
      ⟨47, 49, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_29 :
    m9t10_04ba_odBoxOk 12
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_30 :
    m9t10_04ba_odBoxOk 12
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_31 :
    m9t10_04ba_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_32 :
    m9t10_04ba_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_33 :
    m9t10_04ba_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_34 :
    m9t10_04ba_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_35 :
    m9t10_04ba_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_36 :
    m9t10_04ba_odBoxOk 12
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_37 :
    m9t10_04ba_odBoxOk 12
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_38 :
    m9t10_04ba_odBoxOk 12
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_39 :
    m9t10_04ba_odBoxOk 12
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_40 :
    m9t10_04ba_odBoxOk 12
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_41 :
    m9t10_04ba_odBoxOk 12
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_42 :
    m9t10_04ba_odBoxOk 12
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_43 :
    m9t10_04ba_odBoxOk 12
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_44 :
    m9t10_04ba_odBoxOk 12
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_45 :
    m9t10_04ba_odBoxOk 12
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od12_46 :
    m9t10_04ba_odBoxOk 12
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 12
      48 1 13 1 m9t10_04ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od12_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od13_0 :
    m9t10_04ba_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_1 :
    m9t10_04ba_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_2 :
    m9t10_04ba_odBoxOk 13
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_3 :
    m9t10_04ba_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_4 :
    m9t10_04ba_odBoxOk 13
      ⟨60, 61, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_5 :
    m9t10_04ba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_6 :
    m9t10_04ba_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_7 :
    m9t10_04ba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_8 :
    m9t10_04ba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_9 :
    m9t10_04ba_odBoxOk 13
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_10 :
    m9t10_04ba_odBoxOk 13
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_11 :
    m9t10_04ba_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_12 :
    m9t10_04ba_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_13 :
    m9t10_04ba_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_14 :
    m9t10_04ba_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_15 :
    m9t10_04ba_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_16 :
    m9t10_04ba_odBoxOk 13
      ⟨79, 83, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_17 :
    m9t10_04ba_odBoxOk 13
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_18 :
    m9t10_04ba_odBoxOk 13
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_19 :
    m9t10_04ba_odBoxOk 13
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_20 :
    m9t10_04ba_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_21 :
    m9t10_04ba_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_22 :
    m9t10_04ba_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_23 :
    m9t10_04ba_odBoxOk 13
      ⟨107, 115, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_24 :
    m9t10_04ba_odBoxOk 13
      ⟨115, 123, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_25 :
    m9t10_04ba_odBoxOk 13
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_26 :
    m9t10_04ba_odBoxOk 13
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_27 :
    m9t10_04ba_odBoxOk 13
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_28 :
    m9t10_04ba_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_29 :
    m9t10_04ba_odBoxOk 13
      ⟨155, 163, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_30 :
    m9t10_04ba_odBoxOk 13
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_31 :
    m9t10_04ba_odBoxOk 13
      ⟨171, 187, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od13_32 :
    m9t10_04ba_odBoxOk 13
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 13
      48 1 14 1 m9t10_04ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od13_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
