/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbabbCore

/-!
# Mixed Odd Chunk 10 for `[0.516875,0.517]x[1.406125,1.40625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..22]` for `m9t12_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbabb_od11_0 :
    m9t12_04bbabb_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_1 :
    m9t12_04bbabb_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_2 :
    m9t12_04bbabb_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_3 :
    m9t12_04bbabb_odBoxOk 11
      ⟨101, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_4 :
    m9t12_04bbabb_odBoxOk 11
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_5 :
    m9t12_04bbabb_odBoxOk 11
      ⟨105, 107, 8, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_6 :
    m9t12_04bbabb_odBoxOk 11
      ⟨107, 109, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_7 :
    m9t12_04bbabb_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_8 :
    m9t12_04bbabb_odBoxOk 11
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_9 :
    m9t12_04bbabb_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_10 :
    m9t12_04bbabb_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_11 :
    m9t12_04bbabb_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_12 :
    m9t12_04bbabb_odBoxOk 11
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_13 :
    m9t12_04bbabb_odBoxOk 11
      ⟨121, 125, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_14 :
    m9t12_04bbabb_odBoxOk 11
      ⟨125, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_15 :
    m9t12_04bbabb_odBoxOk 11
      ⟨129, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_16 :
    m9t12_04bbabb_odBoxOk 11
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_17 :
    m9t12_04bbabb_odBoxOk 11
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_18 :
    m9t12_04bbabb_odBoxOk 11
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_19 :
    m9t12_04bbabb_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_20 :
    m9t12_04bbabb_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_21 :
    m9t12_04bbabb_odBoxOk 11
      ⟨153, 161, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_22 :
    m9t12_04bbabb_odBoxOk 11
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_23 :
    m9t12_04bbabb_odBoxOk 11
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_24 :
    m9t12_04bbabb_odBoxOk 11
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_25 :
    m9t12_04bbabb_odBoxOk 11
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_26 :
    m9t12_04bbabb_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_27 :
    m9t12_04bbabb_odBoxOk 11
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_28 :
    m9t12_04bbabb_odBoxOk 11
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_29 :
    m9t12_04bbabb_odBoxOk 11
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_30 :
    m9t12_04bbabb_odBoxOk 11
      ⟨225, 241, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_31 :
    m9t12_04bbabb_odBoxOk 11
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_32 :
    m9t12_04bbabb_odBoxOk 11
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_33 :
    m9t12_04bbabb_odBoxOk 11
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_34 :
    m9t12_04bbabb_odBoxOk 11
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_35 :
    m9t12_04bbabb_odBoxOk 11
      ⟨305, 321, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_36 :
    m9t12_04bbabb_odBoxOk 11
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_37 :
    m9t12_04bbabb_odBoxOk 11
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od11_38 :
    m9t12_04bbabb_odBoxOk 11
      ⟨353, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 11
      48 1 12 1 m9t12_04bbabb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od11_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od12_0 :
    m9t12_04bbabb_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_1 :
    m9t12_04bbabb_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_2 :
    m9t12_04bbabb_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_3 :
    m9t12_04bbabb_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_4 :
    m9t12_04bbabb_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_5 :
    m9t12_04bbabb_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_6 :
    m9t12_04bbabb_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_7 :
    m9t12_04bbabb_odBoxOk 12
      ⟨59, 61, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_8 :
    m9t12_04bbabb_odBoxOk 12
      ⟨61, 63, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_9 :
    m9t12_04bbabb_odBoxOk 12
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_10 :
    m9t12_04bbabb_odBoxOk 12
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_11 :
    m9t12_04bbabb_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_12 :
    m9t12_04bbabb_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_13 :
    m9t12_04bbabb_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_14 :
    m9t12_04bbabb_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_15 :
    m9t12_04bbabb_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_16 :
    m9t12_04bbabb_odBoxOk 12
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_17 :
    m9t12_04bbabb_odBoxOk 12
      ⟨79, 83, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_18 :
    m9t12_04bbabb_odBoxOk 12
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_19 :
    m9t12_04bbabb_odBoxOk 12
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_20 :
    m9t12_04bbabb_odBoxOk 12
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_21 :
    m9t12_04bbabb_odBoxOk 12
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_22 :
    m9t12_04bbabb_odBoxOk 12
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_23 :
    m9t12_04bbabb_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_24 :
    m9t12_04bbabb_odBoxOk 12
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_25 :
    m9t12_04bbabb_odBoxOk 12
      ⟨111, 119, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_26 :
    m9t12_04bbabb_odBoxOk 12
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_27 :
    m9t12_04bbabb_odBoxOk 12
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_28 :
    m9t12_04bbabb_odBoxOk 12
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_29 :
    m9t12_04bbabb_odBoxOk 12
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_30 :
    m9t12_04bbabb_odBoxOk 12
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_31 :
    m9t12_04bbabb_odBoxOk 12
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_32 :
    m9t12_04bbabb_odBoxOk 12
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_33 :
    m9t12_04bbabb_odBoxOk 12
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od12_34 :
    m9t12_04bbabb_odBoxOk 12
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 12
      48 1 13 1 m9t12_04bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od12_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od13_0 :
    m9t12_04bbabb_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_1 :
    m9t12_04bbabb_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_2 :
    m9t12_04bbabb_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_3 :
    m9t12_04bbabb_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_4 :
    m9t12_04bbabb_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_5 :
    m9t12_04bbabb_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_6 :
    m9t12_04bbabb_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_7 :
    m9t12_04bbabb_odBoxOk 13
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_8 :
    m9t12_04bbabb_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_9 :
    m9t12_04bbabb_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_10 :
    m9t12_04bbabb_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_11 :
    m9t12_04bbabb_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_12 :
    m9t12_04bbabb_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_13 :
    m9t12_04bbabb_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_14 :
    m9t12_04bbabb_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_15 :
    m9t12_04bbabb_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_16 :
    m9t12_04bbabb_odBoxOk 13
      ⟨81, 85, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_17 :
    m9t12_04bbabb_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_18 :
    m9t12_04bbabb_odBoxOk 13
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_19 :
    m9t12_04bbabb_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_20 :
    m9t12_04bbabb_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_21 :
    m9t12_04bbabb_odBoxOk 13
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_22 :
    m9t12_04bbabb_odBoxOk 13
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_23 :
    m9t12_04bbabb_odBoxOk 13
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_24 :
    m9t12_04bbabb_odBoxOk 13
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_25 :
    m9t12_04bbabb_odBoxOk 13
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_26 :
    m9t12_04bbabb_odBoxOk 13
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_27 :
    m9t12_04bbabb_odBoxOk 13
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_28 :
    m9t12_04bbabb_odBoxOk 13
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_29 :
    m9t12_04bbabb_odBoxOk 13
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_30 :
    m9t12_04bbabb_odBoxOk 13
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_31 :
    m9t12_04bbabb_odBoxOk 13
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_32 :
    m9t12_04bbabb_odBoxOk 13
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od13_33 :
    m9t12_04bbabb_odBoxOk 13
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 13
      48 1 14 1 m9t12_04bbabb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od13_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od14_0 :
    m9t12_04bbabb_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_1 :
    m9t12_04bbabb_odBoxOk 14
      ⟨61, 63, 4, 33, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_2 :
    m9t12_04bbabb_odBoxOk 14
      ⟨63, 65, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_3 :
    m9t12_04bbabb_odBoxOk 14
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_4 :
    m9t12_04bbabb_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_5 :
    m9t12_04bbabb_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_6 :
    m9t12_04bbabb_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_7 :
    m9t12_04bbabb_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_8 :
    m9t12_04bbabb_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_9 :
    m9t12_04bbabb_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_10 :
    m9t12_04bbabb_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_11 :
    m9t12_04bbabb_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_12 :
    m9t12_04bbabb_odBoxOk 14
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_13 :
    m9t12_04bbabb_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_14 :
    m9t12_04bbabb_odBoxOk 14
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_15 :
    m9t12_04bbabb_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_16 :
    m9t12_04bbabb_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_17 :
    m9t12_04bbabb_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_18 :
    m9t12_04bbabb_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_19 :
    m9t12_04bbabb_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_20 :
    m9t12_04bbabb_odBoxOk 14
      ⟨115, 123, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_21 :
    m9t12_04bbabb_odBoxOk 14
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_22 :
    m9t12_04bbabb_odBoxOk 14
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_23 :
    m9t12_04bbabb_odBoxOk 14
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_24 :
    m9t12_04bbabb_odBoxOk 14
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_25 :
    m9t12_04bbabb_odBoxOk 14
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_26 :
    m9t12_04bbabb_odBoxOk 14
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_27 :
    m9t12_04bbabb_odBoxOk 14
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od14_28 :
    m9t12_04bbabb_odBoxOk 14
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 14
      48 1 15 1 m9t12_04bbabb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od14_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od15_0 :
    m9t12_04bbabb_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_1 :
    m9t12_04bbabb_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_2 :
    m9t12_04bbabb_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_3 :
    m9t12_04bbabb_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_4 :
    m9t12_04bbabb_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_5 :
    m9t12_04bbabb_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_6 :
    m9t12_04bbabb_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_7 :
    m9t12_04bbabb_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_8 :
    m9t12_04bbabb_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_9 :
    m9t12_04bbabb_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_10 :
    m9t12_04bbabb_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_11 :
    m9t12_04bbabb_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_12 :
    m9t12_04bbabb_odBoxOk 15
      ⟨87, 91, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_13 :
    m9t12_04bbabb_odBoxOk 15
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_14 :
    m9t12_04bbabb_odBoxOk 15
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_15 :
    m9t12_04bbabb_odBoxOk 15
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_16 :
    m9t12_04bbabb_odBoxOk 15
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_17 :
    m9t12_04bbabb_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_18 :
    m9t12_04bbabb_odBoxOk 15
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_19 :
    m9t12_04bbabb_odBoxOk 15
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_20 :
    m9t12_04bbabb_odBoxOk 15
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_21 :
    m9t12_04bbabb_odBoxOk 15
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_22 :
    m9t12_04bbabb_odBoxOk 15
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_23 :
    m9t12_04bbabb_odBoxOk 15
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_24 :
    m9t12_04bbabb_odBoxOk 15
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_25 :
    m9t12_04bbabb_odBoxOk 15
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_26 :
    m9t12_04bbabb_odBoxOk 15
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_27 :
    m9t12_04bbabb_odBoxOk 15
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od15_28 :
    m9t12_04bbabb_odBoxOk 15
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 15
      48 1 16 1 m9t12_04bbabb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od15_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od16_0 :
    m9t12_04bbabb_odBoxOk 16
      ⟨34, 35, 2, 31, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_1 :
    m9t12_04bbabb_odBoxOk 16
      ⟨35, 36, 2, 31, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_2 :
    m9t12_04bbabb_odBoxOk 16
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_3 :
    m9t12_04bbabb_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_4 :
    m9t12_04bbabb_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_5 :
    m9t12_04bbabb_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_6 :
    m9t12_04bbabb_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_7 :
    m9t12_04bbabb_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_8 :
    m9t12_04bbabb_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_9 :
    m9t12_04bbabb_odBoxOk 16
      ⟨43, 45, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_10 :
    m9t12_04bbabb_odBoxOk 16
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_11 :
    m9t12_04bbabb_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_12 :
    m9t12_04bbabb_odBoxOk 16
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_13 :
    m9t12_04bbabb_odBoxOk 16
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_14 :
    m9t12_04bbabb_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_15 :
    m9t12_04bbabb_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_16 :
    m9t12_04bbabb_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_17 :
    m9t12_04bbabb_odBoxOk 16
      ⟨59, 63, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_18 :
    m9t12_04bbabb_odBoxOk 16
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_19 :
    m9t12_04bbabb_odBoxOk 16
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_20 :
    m9t12_04bbabb_odBoxOk 16
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_21 :
    m9t12_04bbabb_odBoxOk 16
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_22 :
    m9t12_04bbabb_odBoxOk 16
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_23 :
    m9t12_04bbabb_odBoxOk 16
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_24 :
    m9t12_04bbabb_odBoxOk 16
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od16_25 :
    m9t12_04bbabb_odBoxOk 16
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 16
      48 1 17 1 m9t12_04bbabb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od16_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od17_0 :
    m9t12_04bbabb_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_1 :
    m9t12_04bbabb_odBoxOk 17
      ⟨37, 38, 2, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_2 :
    m9t12_04bbabb_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_3 :
    m9t12_04bbabb_odBoxOk 17
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_4 :
    m9t12_04bbabb_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_5 :
    m9t12_04bbabb_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_6 :
    m9t12_04bbabb_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_7 :
    m9t12_04bbabb_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_8 :
    m9t12_04bbabb_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_9 :
    m9t12_04bbabb_odBoxOk 17
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_10 :
    m9t12_04bbabb_odBoxOk 17
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_11 :
    m9t12_04bbabb_odBoxOk 17
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_12 :
    m9t12_04bbabb_odBoxOk 17
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_13 :
    m9t12_04bbabb_odBoxOk 17
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_14 :
    m9t12_04bbabb_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_15 :
    m9t12_04bbabb_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_16 :
    m9t12_04bbabb_odBoxOk 17
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_17 :
    m9t12_04bbabb_odBoxOk 17
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_18 :
    m9t12_04bbabb_odBoxOk 17
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_19 :
    m9t12_04bbabb_odBoxOk 17
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_20 :
    m9t12_04bbabb_odBoxOk 17
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_21 :
    m9t12_04bbabb_odBoxOk 17
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_22 :
    m9t12_04bbabb_odBoxOk 17
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_23 :
    m9t12_04bbabb_odBoxOk 17
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_24 :
    m9t12_04bbabb_odBoxOk 17
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od17_25 :
    m9t12_04bbabb_odBoxOk 17
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 17
      48 1 18 1 m9t12_04bbabb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od17_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od18_0 :
    m9t12_04bbabb_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_1 :
    m9t12_04bbabb_odBoxOk 18
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_2 :
    m9t12_04bbabb_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_3 :
    m9t12_04bbabb_odBoxOk 18
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_4 :
    m9t12_04bbabb_odBoxOk 18
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_5 :
    m9t12_04bbabb_odBoxOk 18
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_6 :
    m9t12_04bbabb_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_7 :
    m9t12_04bbabb_odBoxOk 18
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_8 :
    m9t12_04bbabb_odBoxOk 18
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_9 :
    m9t12_04bbabb_odBoxOk 18
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_10 :
    m9t12_04bbabb_odBoxOk 18
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_11 :
    m9t12_04bbabb_odBoxOk 18
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_12 :
    m9t12_04bbabb_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_13 :
    m9t12_04bbabb_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_14 :
    m9t12_04bbabb_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_15 :
    m9t12_04bbabb_odBoxOk 18
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_16 :
    m9t12_04bbabb_odBoxOk 18
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_17 :
    m9t12_04bbabb_odBoxOk 18
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_18 :
    m9t12_04bbabb_odBoxOk 18
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_19 :
    m9t12_04bbabb_odBoxOk 18
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_20 :
    m9t12_04bbabb_odBoxOk 18
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_21 :
    m9t12_04bbabb_odBoxOk 18
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od18_22 :
    m9t12_04bbabb_odBoxOk 18
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 18
      48 1 19 1 m9t12_04bbabb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od18_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od19_0 :
    m9t12_04bbabb_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_1 :
    m9t12_04bbabb_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_2 :
    m9t12_04bbabb_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_3 :
    m9t12_04bbabb_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_4 :
    m9t12_04bbabb_odBoxOk 19
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_5 :
    m9t12_04bbabb_odBoxOk 19
      ⟨45, 47, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_6 :
    m9t12_04bbabb_odBoxOk 19
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_7 :
    m9t12_04bbabb_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_8 :
    m9t12_04bbabb_odBoxOk 19
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_9 :
    m9t12_04bbabb_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_10 :
    m9t12_04bbabb_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_11 :
    m9t12_04bbabb_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_12 :
    m9t12_04bbabb_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_13 :
    m9t12_04bbabb_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_14 :
    m9t12_04bbabb_odBoxOk 19
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_15 :
    m9t12_04bbabb_odBoxOk 19
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_16 :
    m9t12_04bbabb_odBoxOk 19
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_17 :
    m9t12_04bbabb_odBoxOk 19
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_18 :
    m9t12_04bbabb_odBoxOk 19
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_19 :
    m9t12_04bbabb_odBoxOk 19
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_20 :
    m9t12_04bbabb_odBoxOk 19
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od19_21 :
    m9t12_04bbabb_odBoxOk 19
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 19
      48 1 20 1 m9t12_04bbabb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od19_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od20_0 :
    m9t12_04bbabb_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_1 :
    m9t12_04bbabb_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_2 :
    m9t12_04bbabb_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_3 :
    m9t12_04bbabb_odBoxOk 20
      ⟨45, 47, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_4 :
    m9t12_04bbabb_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_5 :
    m9t12_04bbabb_odBoxOk 20
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_6 :
    m9t12_04bbabb_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_7 :
    m9t12_04bbabb_odBoxOk 20
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_8 :
    m9t12_04bbabb_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_9 :
    m9t12_04bbabb_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_10 :
    m9t12_04bbabb_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_11 :
    m9t12_04bbabb_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_12 :
    m9t12_04bbabb_odBoxOk 20
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_13 :
    m9t12_04bbabb_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_14 :
    m9t12_04bbabb_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_15 :
    m9t12_04bbabb_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_16 :
    m9t12_04bbabb_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_17 :
    m9t12_04bbabb_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_18 :
    m9t12_04bbabb_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od20_19 :
    m9t12_04bbabb_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 20
      48 1 21 1 m9t12_04bbabb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od20_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od21_0 :
    m9t12_04bbabb_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_1 :
    m9t12_04bbabb_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_2 :
    m9t12_04bbabb_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_3 :
    m9t12_04bbabb_odBoxOk 21
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_4 :
    m9t12_04bbabb_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_5 :
    m9t12_04bbabb_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_6 :
    m9t12_04bbabb_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_7 :
    m9t12_04bbabb_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_8 :
    m9t12_04bbabb_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_9 :
    m9t12_04bbabb_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_10 :
    m9t12_04bbabb_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_11 :
    m9t12_04bbabb_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_12 :
    m9t12_04bbabb_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_13 :
    m9t12_04bbabb_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_14 :
    m9t12_04bbabb_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_15 :
    m9t12_04bbabb_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_16 :
    m9t12_04bbabb_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_17 :
    m9t12_04bbabb_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_18 :
    m9t12_04bbabb_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od21_19 :
    m9t12_04bbabb_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 21
      48 1 22 1 m9t12_04bbabb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od21_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t12_04bbabb_od22_0 :
    m9t12_04bbabb_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_1 :
    m9t12_04bbabb_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_2 :
    m9t12_04bbabb_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_3 :
    m9t12_04bbabb_odBoxOk 22
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_4 :
    m9t12_04bbabb_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_5 :
    m9t12_04bbabb_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_6 :
    m9t12_04bbabb_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_7 :
    m9t12_04bbabb_odBoxOk 22
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_8 :
    m9t12_04bbabb_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_9 :
    m9t12_04bbabb_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_10 :
    m9t12_04bbabb_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_11 :
    m9t12_04bbabb_odBoxOk 22
      ⟨65, 69, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_12 :
    m9t12_04bbabb_odBoxOk 22
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_13 :
    m9t12_04bbabb_odBoxOk 22
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_14 :
    m9t12_04bbabb_odBoxOk 22
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_15 :
    m9t12_04bbabb_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_16 :
    m9t12_04bbabb_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od22_17 :
    m9t12_04bbabb_odBoxOk 22
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 22
      48 1 23 1 m9t12_04bbabb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od22_17 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
