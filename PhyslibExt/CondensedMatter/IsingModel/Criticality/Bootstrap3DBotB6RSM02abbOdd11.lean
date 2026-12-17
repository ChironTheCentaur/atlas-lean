/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Odd Chunk 11 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..41]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_od19_0 :
    b6rsm_02abb_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_1 :
    b6rsm_02abb_odBoxOk 19
      ⟨81, 83, 4, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_2 :
    b6rsm_02abb_odBoxOk 19
      ⟨83, 85, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_3 :
    b6rsm_02abb_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_4 :
    b6rsm_02abb_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_5 :
    b6rsm_02abb_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_6 :
    b6rsm_02abb_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_7 :
    b6rsm_02abb_odBoxOk 19
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_8 :
    b6rsm_02abb_odBoxOk 19
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_9 :
    b6rsm_02abb_odBoxOk 19
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_10 :
    b6rsm_02abb_odBoxOk 19
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_11 :
    b6rsm_02abb_odBoxOk 19
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_12 :
    b6rsm_02abb_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_13 :
    b6rsm_02abb_odBoxOk 19
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_14 :
    b6rsm_02abb_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_15 :
    b6rsm_02abb_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_16 :
    b6rsm_02abb_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_17 :
    b6rsm_02abb_odBoxOk 19
      ⟨131, 139, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_18 :
    b6rsm_02abb_odBoxOk 19
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_19 :
    b6rsm_02abb_odBoxOk 19
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_20 :
    b6rsm_02abb_odBoxOk 19
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_21 :
    b6rsm_02abb_odBoxOk 19
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_22 :
    b6rsm_02abb_odBoxOk 19
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od19_23 :
    b6rsm_02abb_odBoxOk 19
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 19
      48 1 20 1 b6rsm_02abb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od19_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od20_0 :
    b6rsm_02abb_odBoxOk 20
      ⟨84, 85, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_1 :
    b6rsm_02abb_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_2 :
    b6rsm_02abb_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_3 :
    b6rsm_02abb_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_4 :
    b6rsm_02abb_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_5 :
    b6rsm_02abb_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_6 :
    b6rsm_02abb_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_7 :
    b6rsm_02abb_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_8 :
    b6rsm_02abb_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_9 :
    b6rsm_02abb_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_10 :
    b6rsm_02abb_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_11 :
    b6rsm_02abb_odBoxOk 20
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_12 :
    b6rsm_02abb_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_13 :
    b6rsm_02abb_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_14 :
    b6rsm_02abb_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_15 :
    b6rsm_02abb_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_16 :
    b6rsm_02abb_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_17 :
    b6rsm_02abb_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_18 :
    b6rsm_02abb_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_19 :
    b6rsm_02abb_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_20 :
    b6rsm_02abb_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_21 :
    b6rsm_02abb_odBoxOk 20
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_22 :
    b6rsm_02abb_odBoxOk 20
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_23 :
    b6rsm_02abb_odBoxOk 20
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_24 :
    b6rsm_02abb_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_25 :
    b6rsm_02abb_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_26 :
    b6rsm_02abb_odBoxOk 20
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od20_27 :
    b6rsm_02abb_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 20
      48 1 21 1 b6rsm_02abb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od20_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od21_0 :
    b6rsm_02abb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_1 :
    b6rsm_02abb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_2 :
    b6rsm_02abb_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_3 :
    b6rsm_02abb_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_4 :
    b6rsm_02abb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_5 :
    b6rsm_02abb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_6 :
    b6rsm_02abb_odBoxOk 21
      ⟨99, 103, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_7 :
    b6rsm_02abb_odBoxOk 21
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_8 :
    b6rsm_02abb_odBoxOk 21
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_9 :
    b6rsm_02abb_odBoxOk 21
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_10 :
    b6rsm_02abb_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_11 :
    b6rsm_02abb_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_12 :
    b6rsm_02abb_odBoxOk 21
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_13 :
    b6rsm_02abb_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_14 :
    b6rsm_02abb_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_15 :
    b6rsm_02abb_odBoxOk 21
      ⟨135, 143, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_16 :
    b6rsm_02abb_odBoxOk 21
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_17 :
    b6rsm_02abb_odBoxOk 21
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_18 :
    b6rsm_02abb_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_19 :
    b6rsm_02abb_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_20 :
    b6rsm_02abb_odBoxOk 21
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od21_21 :
    b6rsm_02abb_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 21
      48 1 22 1 b6rsm_02abb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od21_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od22_0 :
    b6rsm_02abb_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_1 :
    b6rsm_02abb_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_2 :
    b6rsm_02abb_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_3 :
    b6rsm_02abb_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_4 :
    b6rsm_02abb_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_5 :
    b6rsm_02abb_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_6 :
    b6rsm_02abb_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_7 :
    b6rsm_02abb_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_8 :
    b6rsm_02abb_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_9 :
    b6rsm_02abb_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_10 :
    b6rsm_02abb_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_11 :
    b6rsm_02abb_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_12 :
    b6rsm_02abb_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_13 :
    b6rsm_02abb_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_14 :
    b6rsm_02abb_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_15 :
    b6rsm_02abb_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_16 :
    b6rsm_02abb_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_17 :
    b6rsm_02abb_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_18 :
    b6rsm_02abb_odBoxOk 22
      ⟨147, 155, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_19 :
    b6rsm_02abb_odBoxOk 22
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_20 :
    b6rsm_02abb_odBoxOk 22
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_21 :
    b6rsm_02abb_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_22 :
    b6rsm_02abb_odBoxOk 22
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od22_23 :
    b6rsm_02abb_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 22
      48 1 23 1 b6rsm_02abb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od22_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od23_0 :
    b6rsm_02abb_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_1 :
    b6rsm_02abb_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_2 :
    b6rsm_02abb_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_3 :
    b6rsm_02abb_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_4 :
    b6rsm_02abb_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_5 :
    b6rsm_02abb_odBoxOk 23
      ⟨105, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_6 :
    b6rsm_02abb_odBoxOk 23
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_7 :
    b6rsm_02abb_odBoxOk 23
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_8 :
    b6rsm_02abb_odBoxOk 23
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_9 :
    b6rsm_02abb_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_10 :
    b6rsm_02abb_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_11 :
    b6rsm_02abb_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_12 :
    b6rsm_02abb_odBoxOk 23
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_13 :
    b6rsm_02abb_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_14 :
    b6rsm_02abb_odBoxOk 23
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_15 :
    b6rsm_02abb_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_16 :
    b6rsm_02abb_odBoxOk 23
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_17 :
    b6rsm_02abb_odBoxOk 23
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_18 :
    b6rsm_02abb_odBoxOk 23
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od23_19 :
    b6rsm_02abb_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 23
      48 1 24 1 b6rsm_02abb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od23_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od24_0 :
    b6rsm_02abb_odBoxOk 24
      ⟨50, 51, 2, 23, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_1 :
    b6rsm_02abb_odBoxOk 24
      ⟨102, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_2 :
    b6rsm_02abb_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_3 :
    b6rsm_02abb_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_4 :
    b6rsm_02abb_odBoxOk 24
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_5 :
    b6rsm_02abb_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_6 :
    b6rsm_02abb_odBoxOk 24
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_7 :
    b6rsm_02abb_odBoxOk 24
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_8 :
    b6rsm_02abb_odBoxOk 24
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_9 :
    b6rsm_02abb_odBoxOk 24
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_10 :
    b6rsm_02abb_odBoxOk 24
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_11 :
    b6rsm_02abb_odBoxOk 24
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_12 :
    b6rsm_02abb_odBoxOk 24
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_13 :
    b6rsm_02abb_odBoxOk 24
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_14 :
    b6rsm_02abb_odBoxOk 24
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_15 :
    b6rsm_02abb_odBoxOk 24
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_16 :
    b6rsm_02abb_odBoxOk 24
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_17 :
    b6rsm_02abb_odBoxOk 24
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_18 :
    b6rsm_02abb_odBoxOk 24
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_19 :
    b6rsm_02abb_odBoxOk 24
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_20 :
    b6rsm_02abb_odBoxOk 24
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od24_21 :
    b6rsm_02abb_odBoxOk 24
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 24
      48 1 25 1 b6rsm_02abb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od24_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od25_0 :
    b6rsm_02abb_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_1 :
    b6rsm_02abb_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_2 :
    b6rsm_02abb_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_3 :
    b6rsm_02abb_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_4 :
    b6rsm_02abb_odBoxOk 25
      ⟨111, 115, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_5 :
    b6rsm_02abb_odBoxOk 25
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_6 :
    b6rsm_02abb_odBoxOk 25
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_7 :
    b6rsm_02abb_odBoxOk 25
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_8 :
    b6rsm_02abb_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_9 :
    b6rsm_02abb_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_10 :
    b6rsm_02abb_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_11 :
    b6rsm_02abb_odBoxOk 25
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_12 :
    b6rsm_02abb_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_13 :
    b6rsm_02abb_odBoxOk 25
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_14 :
    b6rsm_02abb_odBoxOk 25
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_15 :
    b6rsm_02abb_odBoxOk 25
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_16 :
    b6rsm_02abb_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_17 :
    b6rsm_02abb_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od25_18 :
    b6rsm_02abb_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 25
      48 1 26 1 b6rsm_02abb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od25_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od26_0 :
    b6rsm_02abb_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_1 :
    b6rsm_02abb_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_2 :
    b6rsm_02abb_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_3 :
    b6rsm_02abb_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_4 :
    b6rsm_02abb_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_5 :
    b6rsm_02abb_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_6 :
    b6rsm_02abb_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_7 :
    b6rsm_02abb_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_8 :
    b6rsm_02abb_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_9 :
    b6rsm_02abb_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_10 :
    b6rsm_02abb_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_11 :
    b6rsm_02abb_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_12 :
    b6rsm_02abb_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_13 :
    b6rsm_02abb_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_14 :
    b6rsm_02abb_odBoxOk 26
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_15 :
    b6rsm_02abb_odBoxOk 26
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_16 :
    b6rsm_02abb_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_17 :
    b6rsm_02abb_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od26_18 :
    b6rsm_02abb_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 26
      48 1 27 1 b6rsm_02abb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od26_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od27_0 :
    b6rsm_02abb_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_1 :
    b6rsm_02abb_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_2 :
    b6rsm_02abb_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_3 :
    b6rsm_02abb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_4 :
    b6rsm_02abb_odBoxOk 27
      ⟨119, 123, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_5 :
    b6rsm_02abb_odBoxOk 27
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_6 :
    b6rsm_02abb_odBoxOk 27
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_7 :
    b6rsm_02abb_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_8 :
    b6rsm_02abb_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_9 :
    b6rsm_02abb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_10 :
    b6rsm_02abb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_11 :
    b6rsm_02abb_odBoxOk 27
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_12 :
    b6rsm_02abb_odBoxOk 27
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_13 :
    b6rsm_02abb_odBoxOk 27
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_14 :
    b6rsm_02abb_odBoxOk 27
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_15 :
    b6rsm_02abb_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od27_16 :
    b6rsm_02abb_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 27
      48 1 28 1 b6rsm_02abb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od27_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od28_0 :
    b6rsm_02abb_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_1 :
    b6rsm_02abb_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_2 :
    b6rsm_02abb_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_3 :
    b6rsm_02abb_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_4 :
    b6rsm_02abb_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_5 :
    b6rsm_02abb_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_6 :
    b6rsm_02abb_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_7 :
    b6rsm_02abb_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_8 :
    b6rsm_02abb_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_9 :
    b6rsm_02abb_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_10 :
    b6rsm_02abb_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_11 :
    b6rsm_02abb_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_12 :
    b6rsm_02abb_odBoxOk 28
      ⟨39, 41, 1, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_13 :
    b6rsm_02abb_odBoxOk 28
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_14 :
    b6rsm_02abb_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_15 :
    b6rsm_02abb_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od28_16 :
    b6rsm_02abb_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 28
      48 1 29 1 b6rsm_02abb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od28_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od29_0 :
    b6rsm_02abb_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_1 :
    b6rsm_02abb_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_2 :
    b6rsm_02abb_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_3 :
    b6rsm_02abb_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_4 :
    b6rsm_02abb_odBoxOk 29
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_5 :
    b6rsm_02abb_odBoxOk 29
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_6 :
    b6rsm_02abb_odBoxOk 29
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_7 :
    b6rsm_02abb_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_8 :
    b6rsm_02abb_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_9 :
    b6rsm_02abb_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_10 :
    b6rsm_02abb_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_11 :
    b6rsm_02abb_odBoxOk 29
      ⟨155, 163, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_12 :
    b6rsm_02abb_odBoxOk 29
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_13 :
    b6rsm_02abb_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_14 :
    b6rsm_02abb_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od29_15 :
    b6rsm_02abb_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 29
      48 1 30 1 b6rsm_02abb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od29_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od30_0 :
    b6rsm_02abb_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_1 :
    b6rsm_02abb_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_2 :
    b6rsm_02abb_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_3 :
    b6rsm_02abb_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_4 :
    b6rsm_02abb_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_5 :
    b6rsm_02abb_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_6 :
    b6rsm_02abb_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_7 :
    b6rsm_02abb_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_8 :
    b6rsm_02abb_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_9 :
    b6rsm_02abb_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_10 :
    b6rsm_02abb_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_11 :
    b6rsm_02abb_odBoxOk 30
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_12 :
    b6rsm_02abb_odBoxOk 30
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_13 :
    b6rsm_02abb_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od30_14 :
    b6rsm_02abb_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 30
      48 1 31 1 b6rsm_02abb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od30_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od31_0 :
    b6rsm_02abb_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_1 :
    b6rsm_02abb_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_2 :
    b6rsm_02abb_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_3 :
    b6rsm_02abb_odBoxOk 31
      ⟨133, 137, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_4 :
    b6rsm_02abb_odBoxOk 31
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_5 :
    b6rsm_02abb_odBoxOk 31
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_6 :
    b6rsm_02abb_odBoxOk 31
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_7 :
    b6rsm_02abb_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_8 :
    b6rsm_02abb_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_9 :
    b6rsm_02abb_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_10 :
    b6rsm_02abb_odBoxOk 31
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_11 :
    b6rsm_02abb_odBoxOk 31
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_12 :
    b6rsm_02abb_odBoxOk 31
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od31_13 :
    b6rsm_02abb_odBoxOk 31
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 31
      48 1 32 1 b6rsm_02abb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od31_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od32_0 :
    b6rsm_02abb_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_1 :
    b6rsm_02abb_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_2 :
    b6rsm_02abb_odBoxOk 32
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_3 :
    b6rsm_02abb_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_4 :
    b6rsm_02abb_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_5 :
    b6rsm_02abb_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_6 :
    b6rsm_02abb_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_7 :
    b6rsm_02abb_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_8 :
    b6rsm_02abb_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_9 :
    b6rsm_02abb_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_10 :
    b6rsm_02abb_odBoxOk 32
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_11 :
    b6rsm_02abb_odBoxOk 32
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_12 :
    b6rsm_02abb_odBoxOk 32
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od32_13 :
    b6rsm_02abb_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 32
      48 1 33 1 b6rsm_02abb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od33_0 :
    b6rsm_02abb_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_1 :
    b6rsm_02abb_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_2 :
    b6rsm_02abb_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_3 :
    b6rsm_02abb_odBoxOk 33
      ⟨141, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_4 :
    b6rsm_02abb_odBoxOk 33
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_5 :
    b6rsm_02abb_odBoxOk 33
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_6 :
    b6rsm_02abb_odBoxOk 33
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_7 :
    b6rsm_02abb_odBoxOk 33
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_8 :
    b6rsm_02abb_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_9 :
    b6rsm_02abb_odBoxOk 33
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_10 :
    b6rsm_02abb_odBoxOk 33
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_11 :
    b6rsm_02abb_odBoxOk 33
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od33_12 :
    b6rsm_02abb_odBoxOk 33
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 33
      48 1 34 1 b6rsm_02abb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od33_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od34_0 :
    b6rsm_02abb_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_1 :
    b6rsm_02abb_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_2 :
    b6rsm_02abb_odBoxOk 34
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_3 :
    b6rsm_02abb_odBoxOk 34
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_4 :
    b6rsm_02abb_odBoxOk 34
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_5 :
    b6rsm_02abb_odBoxOk 34
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_6 :
    b6rsm_02abb_odBoxOk 34
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_7 :
    b6rsm_02abb_odBoxOk 34
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_8 :
    b6rsm_02abb_odBoxOk 34
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_9 :
    b6rsm_02abb_odBoxOk 34
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_10 :
    b6rsm_02abb_odBoxOk 34
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od34_11 :
    b6rsm_02abb_odBoxOk 34
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 34
      48 1 35 1 b6rsm_02abb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od35_0 :
    b6rsm_02abb_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_1 :
    b6rsm_02abb_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_2 :
    b6rsm_02abb_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_3 :
    b6rsm_02abb_odBoxOk 35
      ⟨149, 153, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_4 :
    b6rsm_02abb_odBoxOk 35
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_5 :
    b6rsm_02abb_odBoxOk 35
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_6 :
    b6rsm_02abb_odBoxOk 35
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_7 :
    b6rsm_02abb_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_8 :
    b6rsm_02abb_odBoxOk 35
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_9 :
    b6rsm_02abb_odBoxOk 35
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od35_10 :
    b6rsm_02abb_odBoxOk 35
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 35
      48 1 36 1 b6rsm_02abb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od35_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od36_0 :
    b6rsm_02abb_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_1 :
    b6rsm_02abb_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_2 :
    b6rsm_02abb_odBoxOk 36
      ⟨38, 39, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_3 :
    b6rsm_02abb_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_4 :
    b6rsm_02abb_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_5 :
    b6rsm_02abb_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_6 :
    b6rsm_02abb_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_7 :
    b6rsm_02abb_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_8 :
    b6rsm_02abb_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od36_9 :
    b6rsm_02abb_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 36
      48 1 37 1 b6rsm_02abb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od36_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od37_0 :
    b6rsm_02abb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_1 :
    b6rsm_02abb_odBoxOk 37
      ⟨77, 78, 2, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_2 :
    b6rsm_02abb_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_3 :
    b6rsm_02abb_odBoxOk 37
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_4 :
    b6rsm_02abb_odBoxOk 37
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_5 :
    b6rsm_02abb_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_6 :
    b6rsm_02abb_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_7 :
    b6rsm_02abb_odBoxOk 37
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_8 :
    b6rsm_02abb_odBoxOk 37
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od37_9 :
    b6rsm_02abb_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 37
      48 1 38 1 b6rsm_02abb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od37_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od38_0 :
    b6rsm_02abb_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_1 :
    b6rsm_02abb_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_2 :
    b6rsm_02abb_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_3 :
    b6rsm_02abb_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_4 :
    b6rsm_02abb_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_5 :
    b6rsm_02abb_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_6 :
    b6rsm_02abb_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_7 :
    b6rsm_02abb_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od38_8 :
    b6rsm_02abb_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 38
      48 1 39 1 b6rsm_02abb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od38_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od39_0 :
    b6rsm_02abb_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_1 :
    b6rsm_02abb_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_2 :
    b6rsm_02abb_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_3 :
    b6rsm_02abb_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_4 :
    b6rsm_02abb_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_5 :
    b6rsm_02abb_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_6 :
    b6rsm_02abb_odBoxOk 39
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od39_7 :
    b6rsm_02abb_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 39
      48 1 40 1 b6rsm_02abb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od39_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od40_0 :
    b6rsm_02abb_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_1 :
    b6rsm_02abb_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_2 :
    b6rsm_02abb_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_3 :
    b6rsm_02abb_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_4 :
    b6rsm_02abb_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_5 :
    b6rsm_02abb_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_6 :
    b6rsm_02abb_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od40_7 :
    b6rsm_02abb_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 40
      48 1 41 1 b6rsm_02abb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od40_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od41_0 :
    b6rsm_02abb_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od41_1 :
    b6rsm_02abb_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od41_2 :
    b6rsm_02abb_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od41_3 :
    b6rsm_02abb_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od41_4 :
    b6rsm_02abb_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od41_5 :
    b6rsm_02abb_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 41
      48 1 42 1 b6rsm_02abb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od41_5 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
