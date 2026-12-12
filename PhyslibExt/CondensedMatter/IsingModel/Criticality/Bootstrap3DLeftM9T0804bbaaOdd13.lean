/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 13 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..27]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od20_0 :
    m9t08_04bbaa_odBoxOk 20
      ⟨84, 85, 4, 39, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_1 :
    m9t08_04bbaa_odBoxOk 20
      ⟨85, 86, 4, 39, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_2 :
    m9t08_04bbaa_odBoxOk 20
      ⟨86, 87, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_3 :
    m9t08_04bbaa_odBoxOk 20
      ⟨87, 88, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_4 :
    m9t08_04bbaa_odBoxOk 20
      ⟨88, 89, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_5 :
    m9t08_04bbaa_odBoxOk 20
      ⟨89, 90, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_6 :
    m9t08_04bbaa_odBoxOk 20
      ⟨90, 91, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_7 :
    m9t08_04bbaa_odBoxOk 20
      ⟨91, 92, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_8 :
    m9t08_04bbaa_odBoxOk 20
      ⟨92, 93, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_9 :
    m9t08_04bbaa_odBoxOk 20
      ⟨93, 95, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_10 :
    m9t08_04bbaa_odBoxOk 20
      ⟨95, 97, 4, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_11 :
    m9t08_04bbaa_odBoxOk 20
      ⟨97, 99, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_12 :
    m9t08_04bbaa_odBoxOk 20
      ⟨99, 101, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_13 :
    m9t08_04bbaa_odBoxOk 20
      ⟨101, 103, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_14 :
    m9t08_04bbaa_odBoxOk 20
      ⟨103, 105, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_15 :
    m9t08_04bbaa_odBoxOk 20
      ⟨105, 107, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_16 :
    m9t08_04bbaa_odBoxOk 20
      ⟨107, 109, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_17 :
    m9t08_04bbaa_odBoxOk 20
      ⟨109, 111, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_18 :
    m9t08_04bbaa_odBoxOk 20
      ⟨111, 113, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_19 :
    m9t08_04bbaa_odBoxOk 20
      ⟨113, 115, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_20 :
    m9t08_04bbaa_odBoxOk 20
      ⟨115, 117, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_21 :
    m9t08_04bbaa_odBoxOk 20
      ⟨117, 121, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_22 :
    m9t08_04bbaa_odBoxOk 20
      ⟨121, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_23 :
    m9t08_04bbaa_odBoxOk 20
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_24 :
    m9t08_04bbaa_odBoxOk 20
      ⟨129, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_25 :
    m9t08_04bbaa_odBoxOk 20
      ⟨133, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_26 :
    m9t08_04bbaa_odBoxOk 20
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_27 :
    m9t08_04bbaa_odBoxOk 20
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_28 :
    m9t08_04bbaa_odBoxOk 20
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_29 :
    m9t08_04bbaa_odBoxOk 20
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_30 :
    m9t08_04bbaa_odBoxOk 20
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_31 :
    m9t08_04bbaa_odBoxOk 20
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_32 :
    m9t08_04bbaa_odBoxOk 20
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_33 :
    m9t08_04bbaa_odBoxOk 20
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_34 :
    m9t08_04bbaa_odBoxOk 20
      ⟨169, 173, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_35 :
    m9t08_04bbaa_odBoxOk 20
      ⟨173, 181, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_36 :
    m9t08_04bbaa_odBoxOk 20
      ⟨181, 189, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_37 :
    m9t08_04bbaa_odBoxOk 20
      ⟨189, 197, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_38 :
    m9t08_04bbaa_odBoxOk 20
      ⟨197, 205, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_39 :
    m9t08_04bbaa_odBoxOk 20
      ⟨205, 213, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_40 :
    m9t08_04bbaa_odBoxOk 20
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_41 :
    m9t08_04bbaa_odBoxOk 20
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od20_42 :
    m9t08_04bbaa_odBoxOk 20
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 20
      60 1 21 1 m9t08_04bbaa_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od20_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od21_0 :
    m9t08_04bbaa_odBoxOk 21
      ⟨88, 89, 4, 38, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_1 :
    m9t08_04bbaa_odBoxOk 21
      ⟨89, 90, 4, 38, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_2 :
    m9t08_04bbaa_odBoxOk 21
      ⟨90, 91, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_3 :
    m9t08_04bbaa_odBoxOk 21
      ⟨91, 92, 4, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_4 :
    m9t08_04bbaa_odBoxOk 21
      ⟨92, 93, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_5 :
    m9t08_04bbaa_odBoxOk 21
      ⟨93, 95, 4, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_6 :
    m9t08_04bbaa_odBoxOk 21
      ⟨95, 97, 4, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_7 :
    m9t08_04bbaa_odBoxOk 21
      ⟨97, 99, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_8 :
    m9t08_04bbaa_odBoxOk 21
      ⟨99, 101, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_9 :
    m9t08_04bbaa_odBoxOk 21
      ⟨101, 103, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_10 :
    m9t08_04bbaa_odBoxOk 21
      ⟨103, 105, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_11 :
    m9t08_04bbaa_odBoxOk 21
      ⟨105, 107, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_12 :
    m9t08_04bbaa_odBoxOk 21
      ⟨107, 111, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_13 :
    m9t08_04bbaa_odBoxOk 21
      ⟨111, 115, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_14 :
    m9t08_04bbaa_odBoxOk 21
      ⟨115, 119, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_15 :
    m9t08_04bbaa_odBoxOk 21
      ⟨119, 123, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_16 :
    m9t08_04bbaa_odBoxOk 21
      ⟨123, 127, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_17 :
    m9t08_04bbaa_odBoxOk 21
      ⟨127, 131, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_18 :
    m9t08_04bbaa_odBoxOk 21
      ⟨131, 135, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_19 :
    m9t08_04bbaa_odBoxOk 21
      ⟨135, 139, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_20 :
    m9t08_04bbaa_odBoxOk 21
      ⟨139, 143, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_21 :
    m9t08_04bbaa_odBoxOk 21
      ⟨143, 147, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_22 :
    m9t08_04bbaa_odBoxOk 21
      ⟨147, 151, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_23 :
    m9t08_04bbaa_odBoxOk 21
      ⟨151, 155, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_24 :
    m9t08_04bbaa_odBoxOk 21
      ⟨155, 159, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_25 :
    m9t08_04bbaa_odBoxOk 21
      ⟨159, 163, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_26 :
    m9t08_04bbaa_odBoxOk 21
      ⟨163, 167, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_27 :
    m9t08_04bbaa_odBoxOk 21
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_28 :
    m9t08_04bbaa_odBoxOk 21
      ⟨171, 179, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_29 :
    m9t08_04bbaa_odBoxOk 21
      ⟨179, 187, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_30 :
    m9t08_04bbaa_odBoxOk 21
      ⟨187, 195, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_31 :
    m9t08_04bbaa_odBoxOk 21
      ⟨195, 203, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_32 :
    m9t08_04bbaa_odBoxOk 21
      ⟨203, 211, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_33 :
    m9t08_04bbaa_odBoxOk 21
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_34 :
    m9t08_04bbaa_odBoxOk 21
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_35 :
    m9t08_04bbaa_odBoxOk 21
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od21_36 :
    m9t08_04bbaa_odBoxOk 21
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 21
      60 1 22 1 m9t08_04bbaa_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od21_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od22_0 :
    m9t08_04bbaa_odBoxOk 22
      ⟨92, 93, 4, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_1 :
    m9t08_04bbaa_odBoxOk 22
      ⟨93, 94, 4, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_2 :
    m9t08_04bbaa_odBoxOk 22
      ⟨94, 95, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_3 :
    m9t08_04bbaa_odBoxOk 22
      ⟨95, 96, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_4 :
    m9t08_04bbaa_odBoxOk 22
      ⟨96, 97, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_5 :
    m9t08_04bbaa_odBoxOk 22
      ⟨97, 98, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_6 :
    m9t08_04bbaa_odBoxOk 22
      ⟨49, 50, 2, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_7 :
    m9t08_04bbaa_odBoxOk 22
      ⟨50, 51, 2, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_8 :
    m9t08_04bbaa_odBoxOk 22
      ⟨51, 52, 2, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_9 :
    m9t08_04bbaa_odBoxOk 22
      ⟨52, 53, 2, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_10 :
    m9t08_04bbaa_odBoxOk 22
      ⟨53, 54, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_11 :
    m9t08_04bbaa_odBoxOk 22
      ⟨54, 55, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_12 :
    m9t08_04bbaa_odBoxOk 22
      ⟨55, 56, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_13 :
    m9t08_04bbaa_odBoxOk 22
      ⟨56, 57, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_14 :
    m9t08_04bbaa_odBoxOk 22
      ⟨57, 58, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_15 :
    m9t08_04bbaa_odBoxOk 22
      ⟨58, 59, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_16 :
    m9t08_04bbaa_odBoxOk 22
      ⟨59, 60, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_17 :
    m9t08_04bbaa_odBoxOk 22
      ⟨60, 61, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_18 :
    m9t08_04bbaa_odBoxOk 22
      ⟨61, 63, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_19 :
    m9t08_04bbaa_odBoxOk 22
      ⟨63, 65, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_20 :
    m9t08_04bbaa_odBoxOk 22
      ⟨65, 67, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_21 :
    m9t08_04bbaa_odBoxOk 22
      ⟨67, 69, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_22 :
    m9t08_04bbaa_odBoxOk 22
      ⟨69, 71, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_23 :
    m9t08_04bbaa_odBoxOk 22
      ⟨71, 73, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_24 :
    m9t08_04bbaa_odBoxOk 22
      ⟨73, 75, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_25 :
    m9t08_04bbaa_odBoxOk 22
      ⟨75, 77, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_26 :
    m9t08_04bbaa_odBoxOk 22
      ⟨77, 79, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_27 :
    m9t08_04bbaa_odBoxOk 22
      ⟨79, 81, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_28 :
    m9t08_04bbaa_odBoxOk 22
      ⟨81, 83, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_29 :
    m9t08_04bbaa_odBoxOk 22
      ⟨83, 85, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_30 :
    m9t08_04bbaa_odBoxOk 22
      ⟨85, 87, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_31 :
    m9t08_04bbaa_odBoxOk 22
      ⟨87, 91, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_32 :
    m9t08_04bbaa_odBoxOk 22
      ⟨91, 95, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_33 :
    m9t08_04bbaa_odBoxOk 22
      ⟨95, 99, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_34 :
    m9t08_04bbaa_odBoxOk 22
      ⟨99, 103, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_35 :
    m9t08_04bbaa_odBoxOk 22
      ⟨103, 107, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_36 :
    m9t08_04bbaa_odBoxOk 22
      ⟨107, 111, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_37 :
    m9t08_04bbaa_odBoxOk 22
      ⟨111, 115, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od22_38 :
    m9t08_04bbaa_odBoxOk 22
      ⟨115, 120, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 22
      60 1 23 1 m9t08_04bbaa_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od22_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od23_0 :
    m9t08_04bbaa_odBoxOk 23
      ⟨96, 97, 4, 36, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_1 :
    m9t08_04bbaa_odBoxOk 23
      ⟨97, 98, 4, 36, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_2 :
    m9t08_04bbaa_odBoxOk 23
      ⟨98, 99, 4, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_3 :
    m9t08_04bbaa_odBoxOk 23
      ⟨99, 100, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_4 :
    m9t08_04bbaa_odBoxOk 23
      ⟨100, 101, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_5 :
    m9t08_04bbaa_odBoxOk 23
      ⟨101, 103, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_6 :
    m9t08_04bbaa_odBoxOk 23
      ⟨103, 105, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_7 :
    m9t08_04bbaa_odBoxOk 23
      ⟨105, 107, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_8 :
    m9t08_04bbaa_odBoxOk 23
      ⟨107, 109, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_9 :
    m9t08_04bbaa_odBoxOk 23
      ⟨109, 111, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_10 :
    m9t08_04bbaa_odBoxOk 23
      ⟨111, 113, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_11 :
    m9t08_04bbaa_odBoxOk 23
      ⟨113, 117, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_12 :
    m9t08_04bbaa_odBoxOk 23
      ⟨117, 121, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_13 :
    m9t08_04bbaa_odBoxOk 23
      ⟨121, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_14 :
    m9t08_04bbaa_odBoxOk 23
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_15 :
    m9t08_04bbaa_odBoxOk 23
      ⟨129, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_16 :
    m9t08_04bbaa_odBoxOk 23
      ⟨133, 137, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_17 :
    m9t08_04bbaa_odBoxOk 23
      ⟨137, 141, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_18 :
    m9t08_04bbaa_odBoxOk 23
      ⟨141, 145, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_19 :
    m9t08_04bbaa_odBoxOk 23
      ⟨145, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_20 :
    m9t08_04bbaa_odBoxOk 23
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_21 :
    m9t08_04bbaa_odBoxOk 23
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_22 :
    m9t08_04bbaa_odBoxOk 23
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_23 :
    m9t08_04bbaa_odBoxOk 23
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_24 :
    m9t08_04bbaa_odBoxOk 23
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_25 :
    m9t08_04bbaa_odBoxOk 23
      ⟨169, 173, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_26 :
    m9t08_04bbaa_odBoxOk 23
      ⟨173, 181, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_27 :
    m9t08_04bbaa_odBoxOk 23
      ⟨181, 189, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_28 :
    m9t08_04bbaa_odBoxOk 23
      ⟨189, 197, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_29 :
    m9t08_04bbaa_odBoxOk 23
      ⟨197, 205, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_30 :
    m9t08_04bbaa_odBoxOk 23
      ⟨205, 213, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_31 :
    m9t08_04bbaa_odBoxOk 23
      ⟨213, 221, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_32 :
    m9t08_04bbaa_odBoxOk 23
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od23_33 :
    m9t08_04bbaa_odBoxOk 23
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 23
      60 1 24 1 m9t08_04bbaa_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od23_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od24_0 :
    m9t08_04bbaa_odBoxOk 24
      ⟨100, 101, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_1 :
    m9t08_04bbaa_odBoxOk 24
      ⟨101, 102, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_2 :
    m9t08_04bbaa_odBoxOk 24
      ⟨102, 103, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_3 :
    m9t08_04bbaa_odBoxOk 24
      ⟨103, 104, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_4 :
    m9t08_04bbaa_odBoxOk 24
      ⟨52, 53, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_5 :
    m9t08_04bbaa_odBoxOk 24
      ⟨53, 54, 2, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_6 :
    m9t08_04bbaa_odBoxOk 24
      ⟨54, 55, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_7 :
    m9t08_04bbaa_odBoxOk 24
      ⟨55, 56, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_8 :
    m9t08_04bbaa_odBoxOk 24
      ⟨56, 57, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_9 :
    m9t08_04bbaa_odBoxOk 24
      ⟨57, 58, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_10 :
    m9t08_04bbaa_odBoxOk 24
      ⟨58, 59, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_11 :
    m9t08_04bbaa_odBoxOk 24
      ⟨59, 60, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_12 :
    m9t08_04bbaa_odBoxOk 24
      ⟨60, 61, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_13 :
    m9t08_04bbaa_odBoxOk 24
      ⟨61, 62, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_14 :
    m9t08_04bbaa_odBoxOk 24
      ⟨62, 63, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_15 :
    m9t08_04bbaa_odBoxOk 24
      ⟨63, 65, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_16 :
    m9t08_04bbaa_odBoxOk 24
      ⟨65, 67, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_17 :
    m9t08_04bbaa_odBoxOk 24
      ⟨67, 69, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_18 :
    m9t08_04bbaa_odBoxOk 24
      ⟨69, 71, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_19 :
    m9t08_04bbaa_odBoxOk 24
      ⟨71, 73, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_20 :
    m9t08_04bbaa_odBoxOk 24
      ⟨73, 75, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_21 :
    m9t08_04bbaa_odBoxOk 24
      ⟨75, 77, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_22 :
    m9t08_04bbaa_odBoxOk 24
      ⟨77, 79, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_23 :
    m9t08_04bbaa_odBoxOk 24
      ⟨79, 81, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_24 :
    m9t08_04bbaa_odBoxOk 24
      ⟨81, 83, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_25 :
    m9t08_04bbaa_odBoxOk 24
      ⟨83, 85, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_26 :
    m9t08_04bbaa_odBoxOk 24
      ⟨85, 87, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_27 :
    m9t08_04bbaa_odBoxOk 24
      ⟨87, 89, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_28 :
    m9t08_04bbaa_odBoxOk 24
      ⟨89, 93, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_29 :
    m9t08_04bbaa_odBoxOk 24
      ⟨93, 97, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_30 :
    m9t08_04bbaa_odBoxOk 24
      ⟨97, 101, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_31 :
    m9t08_04bbaa_odBoxOk 24
      ⟨101, 105, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_32 :
    m9t08_04bbaa_odBoxOk 24
      ⟨105, 109, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_33 :
    m9t08_04bbaa_odBoxOk 24
      ⟨109, 113, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_34 :
    m9t08_04bbaa_odBoxOk 24
      ⟨226, 233, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od24_35 :
    m9t08_04bbaa_odBoxOk 24
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 24
      60 1 25 1 m9t08_04bbaa_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od24_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od25_0 :
    m9t08_04bbaa_odBoxOk 25
      ⟨104, 105, 4, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_1 :
    m9t08_04bbaa_odBoxOk 25
      ⟨105, 106, 4, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_2 :
    m9t08_04bbaa_odBoxOk 25
      ⟨106, 107, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_3 :
    m9t08_04bbaa_odBoxOk 25
      ⟨107, 108, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_4 :
    m9t08_04bbaa_odBoxOk 25
      ⟨54, 55, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_5 :
    m9t08_04bbaa_odBoxOk 25
      ⟨55, 56, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_6 :
    m9t08_04bbaa_odBoxOk 25
      ⟨56, 57, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_7 :
    m9t08_04bbaa_odBoxOk 25
      ⟨57, 58, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_8 :
    m9t08_04bbaa_odBoxOk 25
      ⟨58, 59, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_9 :
    m9t08_04bbaa_odBoxOk 25
      ⟨59, 60, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_10 :
    m9t08_04bbaa_odBoxOk 25
      ⟨30, 31, 1, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_11 :
    m9t08_04bbaa_odBoxOk 25
      ⟨31, 32, 1, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_12 :
    m9t08_04bbaa_odBoxOk 25
      ⟨32, 33, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_13 :
    m9t08_04bbaa_odBoxOk 25
      ⟨33, 34, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_14 :
    m9t08_04bbaa_odBoxOk 25
      ⟨34, 35, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_15 :
    m9t08_04bbaa_odBoxOk 25
      ⟨35, 36, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_16 :
    m9t08_04bbaa_odBoxOk 25
      ⟨36, 37, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_17 :
    m9t08_04bbaa_odBoxOk 25
      ⟨37, 38, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_18 :
    m9t08_04bbaa_odBoxOk 25
      ⟨38, 39, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_19 :
    m9t08_04bbaa_odBoxOk 25
      ⟨39, 40, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_20 :
    m9t08_04bbaa_odBoxOk 25
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_21 :
    m9t08_04bbaa_odBoxOk 25
      ⟨41, 42, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_22 :
    m9t08_04bbaa_odBoxOk 25
      ⟨42, 43, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_23 :
    m9t08_04bbaa_odBoxOk 25
      ⟨43, 44, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_24 :
    m9t08_04bbaa_odBoxOk 25
      ⟨44, 46, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_25 :
    m9t08_04bbaa_odBoxOk 25
      ⟨46, 48, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_26 :
    m9t08_04bbaa_odBoxOk 25
      ⟨48, 50, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_27 :
    m9t08_04bbaa_odBoxOk 25
      ⟨50, 52, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_28 :
    m9t08_04bbaa_odBoxOk 25
      ⟨52, 54, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_29 :
    m9t08_04bbaa_odBoxOk 25
      ⟨54, 56, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_30 :
    m9t08_04bbaa_odBoxOk 25
      ⟨56, 58, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od25_31 :
    m9t08_04bbaa_odBoxOk 25
      ⟨58, 60, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 25
      60 1 26 1 m9t08_04bbaa_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od25_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od26_0 :
    m9t08_04bbaa_odBoxOk 26
      ⟨108, 109, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_1 :
    m9t08_04bbaa_odBoxOk 26
      ⟨109, 110, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_2 :
    m9t08_04bbaa_odBoxOk 26
      ⟨110, 111, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_3 :
    m9t08_04bbaa_odBoxOk 26
      ⟨111, 113, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_4 :
    m9t08_04bbaa_odBoxOk 26
      ⟨113, 115, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_5 :
    m9t08_04bbaa_odBoxOk 26
      ⟨115, 117, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_6 :
    m9t08_04bbaa_odBoxOk 26
      ⟨117, 119, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_7 :
    m9t08_04bbaa_odBoxOk 26
      ⟨119, 121, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_8 :
    m9t08_04bbaa_odBoxOk 26
      ⟨121, 123, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_9 :
    m9t08_04bbaa_odBoxOk 26
      ⟨123, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_10 :
    m9t08_04bbaa_odBoxOk 26
      ⟨125, 127, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_11 :
    m9t08_04bbaa_odBoxOk 26
      ⟨127, 129, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_12 :
    m9t08_04bbaa_odBoxOk 26
      ⟨129, 131, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_13 :
    m9t08_04bbaa_odBoxOk 26
      ⟨131, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_14 :
    m9t08_04bbaa_odBoxOk 26
      ⟨133, 137, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_15 :
    m9t08_04bbaa_odBoxOk 26
      ⟨137, 141, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_16 :
    m9t08_04bbaa_odBoxOk 26
      ⟨141, 145, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_17 :
    m9t08_04bbaa_odBoxOk 26
      ⟨145, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_18 :
    m9t08_04bbaa_odBoxOk 26
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_19 :
    m9t08_04bbaa_odBoxOk 26
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_20 :
    m9t08_04bbaa_odBoxOk 26
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_21 :
    m9t08_04bbaa_odBoxOk 26
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_22 :
    m9t08_04bbaa_odBoxOk 26
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_23 :
    m9t08_04bbaa_odBoxOk 26
      ⟨169, 173, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_24 :
    m9t08_04bbaa_odBoxOk 26
      ⟨173, 177, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_25 :
    m9t08_04bbaa_odBoxOk 26
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_26 :
    m9t08_04bbaa_odBoxOk 26
      ⟨181, 189, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_27 :
    m9t08_04bbaa_odBoxOk 26
      ⟨189, 197, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_28 :
    m9t08_04bbaa_odBoxOk 26
      ⟨197, 205, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_29 :
    m9t08_04bbaa_odBoxOk 26
      ⟨205, 213, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_30 :
    m9t08_04bbaa_odBoxOk 26
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_31 :
    m9t08_04bbaa_odBoxOk 26
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od26_32 :
    m9t08_04bbaa_odBoxOk 26
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 26
      60 1 27 1 m9t08_04bbaa_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od26_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od27_0 :
    m9t08_04bbaa_odBoxOk 27
      ⟨112, 113, 4, 32, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_1 :
    m9t08_04bbaa_odBoxOk 27
      ⟨113, 114, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_2 :
    m9t08_04bbaa_odBoxOk 27
      ⟨114, 115, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_3 :
    m9t08_04bbaa_odBoxOk 27
      ⟨115, 117, 4, 32, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_4 :
    m9t08_04bbaa_odBoxOk 27
      ⟨117, 119, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_5 :
    m9t08_04bbaa_odBoxOk 27
      ⟨119, 121, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_6 :
    m9t08_04bbaa_odBoxOk 27
      ⟨121, 123, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_7 :
    m9t08_04bbaa_odBoxOk 27
      ⟨123, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_8 :
    m9t08_04bbaa_odBoxOk 27
      ⟨125, 127, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_9 :
    m9t08_04bbaa_odBoxOk 27
      ⟨127, 131, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_10 :
    m9t08_04bbaa_odBoxOk 27
      ⟨131, 135, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_11 :
    m9t08_04bbaa_odBoxOk 27
      ⟨135, 139, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_12 :
    m9t08_04bbaa_odBoxOk 27
      ⟨139, 143, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_13 :
    m9t08_04bbaa_odBoxOk 27
      ⟨143, 147, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_14 :
    m9t08_04bbaa_odBoxOk 27
      ⟨147, 151, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_15 :
    m9t08_04bbaa_odBoxOk 27
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_16 :
    m9t08_04bbaa_odBoxOk 27
      ⟨155, 159, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_17 :
    m9t08_04bbaa_odBoxOk 27
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_18 :
    m9t08_04bbaa_odBoxOk 27
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_19 :
    m9t08_04bbaa_odBoxOk 27
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_20 :
    m9t08_04bbaa_odBoxOk 27
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_21 :
    m9t08_04bbaa_odBoxOk 27
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_22 :
    m9t08_04bbaa_odBoxOk 27
      ⟨179, 187, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_23 :
    m9t08_04bbaa_odBoxOk 27
      ⟨187, 195, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_24 :
    m9t08_04bbaa_odBoxOk 27
      ⟨195, 203, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_25 :
    m9t08_04bbaa_odBoxOk 27
      ⟨203, 211, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_26 :
    m9t08_04bbaa_odBoxOk 27
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_27 :
    m9t08_04bbaa_odBoxOk 27
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_28 :
    m9t08_04bbaa_odBoxOk 27
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od27_29 :
    m9t08_04bbaa_odBoxOk 27
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 27
      60 1 28 1 m9t08_04bbaa_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od27_29 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
