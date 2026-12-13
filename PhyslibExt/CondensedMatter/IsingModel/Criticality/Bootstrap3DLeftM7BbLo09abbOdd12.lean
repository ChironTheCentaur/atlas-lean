/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo09abbCore

/-!
# Mixed Odd Chunk 12 for `[0.51425,0.515]x[1.347187,1.348125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..27]` for `m7bblo_09abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_09abb_od16_0 :
    m7bblo_09abb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_1 :
    m7bblo_09abb_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_2 :
    m7bblo_09abb_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_3 :
    m7bblo_09abb_odBoxOk 16
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_4 :
    m7bblo_09abb_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_5 :
    m7bblo_09abb_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_6 :
    m7bblo_09abb_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_7 :
    m7bblo_09abb_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_8 :
    m7bblo_09abb_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_9 :
    m7bblo_09abb_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_10 :
    m7bblo_09abb_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_11 :
    m7bblo_09abb_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_12 :
    m7bblo_09abb_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_13 :
    m7bblo_09abb_odBoxOk 16
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_14 :
    m7bblo_09abb_odBoxOk 16
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_15 :
    m7bblo_09abb_odBoxOk 16
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_16 :
    m7bblo_09abb_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_17 :
    m7bblo_09abb_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_18 :
    m7bblo_09abb_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_19 :
    m7bblo_09abb_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_20 :
    m7bblo_09abb_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_21 :
    m7bblo_09abb_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_22 :
    m7bblo_09abb_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_23 :
    m7bblo_09abb_odBoxOk 16
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_24 :
    m7bblo_09abb_odBoxOk 16
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_25 :
    m7bblo_09abb_odBoxOk 16
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_26 :
    m7bblo_09abb_odBoxOk 16
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_27 :
    m7bblo_09abb_odBoxOk 16
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_28 :
    m7bblo_09abb_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_29 :
    m7bblo_09abb_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_30 :
    m7bblo_09abb_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od16_31 :
    m7bblo_09abb_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 16
      48 1 17 1 m7bblo_09abb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od16_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od17_0 :
    m7bblo_09abb_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_1 :
    m7bblo_09abb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_2 :
    m7bblo_09abb_odBoxOk 17
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_3 :
    m7bblo_09abb_odBoxOk 17
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_4 :
    m7bblo_09abb_odBoxOk 17
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_5 :
    m7bblo_09abb_odBoxOk 17
      ⟨81, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_6 :
    m7bblo_09abb_odBoxOk 17
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_7 :
    m7bblo_09abb_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_8 :
    m7bblo_09abb_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_9 :
    m7bblo_09abb_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_10 :
    m7bblo_09abb_odBoxOk 17
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_11 :
    m7bblo_09abb_odBoxOk 17
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_12 :
    m7bblo_09abb_odBoxOk 17
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_13 :
    m7bblo_09abb_odBoxOk 17
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_14 :
    m7bblo_09abb_odBoxOk 17
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_15 :
    m7bblo_09abb_odBoxOk 17
      ⟨111, 119, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_16 :
    m7bblo_09abb_odBoxOk 17
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_17 :
    m7bblo_09abb_odBoxOk 17
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_18 :
    m7bblo_09abb_odBoxOk 17
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_19 :
    m7bblo_09abb_odBoxOk 17
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_20 :
    m7bblo_09abb_odBoxOk 17
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_21 :
    m7bblo_09abb_odBoxOk 17
      ⟨159, 175, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_22 :
    m7bblo_09abb_odBoxOk 17
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od17_23 :
    m7bblo_09abb_odBoxOk 17
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 17
      48 1 18 1 m7bblo_09abb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od17_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od18_0 :
    m7bblo_09abb_odBoxOk 18
      ⟨38, 39, 2, 29, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_1 :
    m7bblo_09abb_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_2 :
    m7bblo_09abb_odBoxOk 18
      ⟨79, 81, 4, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_3 :
    m7bblo_09abb_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_4 :
    m7bblo_09abb_odBoxOk 18
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_5 :
    m7bblo_09abb_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_6 :
    m7bblo_09abb_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_7 :
    m7bblo_09abb_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_8 :
    m7bblo_09abb_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_9 :
    m7bblo_09abb_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_10 :
    m7bblo_09abb_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_11 :
    m7bblo_09abb_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_12 :
    m7bblo_09abb_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_13 :
    m7bblo_09abb_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_14 :
    m7bblo_09abb_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_15 :
    m7bblo_09abb_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_16 :
    m7bblo_09abb_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_17 :
    m7bblo_09abb_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_18 :
    m7bblo_09abb_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_19 :
    m7bblo_09abb_odBoxOk 18
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_20 :
    m7bblo_09abb_odBoxOk 18
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_21 :
    m7bblo_09abb_odBoxOk 18
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_22 :
    m7bblo_09abb_odBoxOk 18
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_23 :
    m7bblo_09abb_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_24 :
    m7bblo_09abb_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_25 :
    m7bblo_09abb_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od18_26 :
    m7bblo_09abb_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 18
      48 1 19 1 m7bblo_09abb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od18_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od19_0 :
    m7bblo_09abb_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_1 :
    m7bblo_09abb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_2 :
    m7bblo_09abb_odBoxOk 19
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_3 :
    m7bblo_09abb_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_4 :
    m7bblo_09abb_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_5 :
    m7bblo_09abb_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_6 :
    m7bblo_09abb_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_7 :
    m7bblo_09abb_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_8 :
    m7bblo_09abb_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_9 :
    m7bblo_09abb_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_10 :
    m7bblo_09abb_odBoxOk 19
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_11 :
    m7bblo_09abb_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_12 :
    m7bblo_09abb_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_13 :
    m7bblo_09abb_odBoxOk 19
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_14 :
    m7bblo_09abb_odBoxOk 19
      ⟨117, 125, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_15 :
    m7bblo_09abb_odBoxOk 19
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_16 :
    m7bblo_09abb_odBoxOk 19
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_17 :
    m7bblo_09abb_odBoxOk 19
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_18 :
    m7bblo_09abb_odBoxOk 19
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_19 :
    m7bblo_09abb_odBoxOk 19
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_20 :
    m7bblo_09abb_odBoxOk 19
      ⟨165, 181, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od19_21 :
    m7bblo_09abb_odBoxOk 19
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 19
      48 1 20 1 m7bblo_09abb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od19_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od20_0 :
    m7bblo_09abb_odBoxOk 20
      ⟨42, 43, 2, 27, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_1 :
    m7bblo_09abb_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_2 :
    m7bblo_09abb_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_3 :
    m7bblo_09abb_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_4 :
    m7bblo_09abb_odBoxOk 20
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_5 :
    m7bblo_09abb_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_6 :
    m7bblo_09abb_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_7 :
    m7bblo_09abb_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_8 :
    m7bblo_09abb_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_9 :
    m7bblo_09abb_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_10 :
    m7bblo_09abb_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_11 :
    m7bblo_09abb_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_12 :
    m7bblo_09abb_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_13 :
    m7bblo_09abb_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_14 :
    m7bblo_09abb_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_15 :
    m7bblo_09abb_odBoxOk 20
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_16 :
    m7bblo_09abb_odBoxOk 20
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_17 :
    m7bblo_09abb_odBoxOk 20
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_18 :
    m7bblo_09abb_odBoxOk 20
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_19 :
    m7bblo_09abb_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_20 :
    m7bblo_09abb_odBoxOk 20
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_21 :
    m7bblo_09abb_odBoxOk 20
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_22 :
    m7bblo_09abb_odBoxOk 20
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od20_23 :
    m7bblo_09abb_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 20
      48 1 21 1 m7bblo_09abb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od20_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od21_0 :
    m7bblo_09abb_odBoxOk 21
      ⟨44, 45, 2, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_1 :
    m7bblo_09abb_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_2 :
    m7bblo_09abb_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_3 :
    m7bblo_09abb_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_4 :
    m7bblo_09abb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_5 :
    m7bblo_09abb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_6 :
    m7bblo_09abb_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_7 :
    m7bblo_09abb_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_8 :
    m7bblo_09abb_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_9 :
    m7bblo_09abb_odBoxOk 21
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_10 :
    m7bblo_09abb_odBoxOk 21
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_11 :
    m7bblo_09abb_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_12 :
    m7bblo_09abb_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_13 :
    m7bblo_09abb_odBoxOk 21
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_14 :
    m7bblo_09abb_odBoxOk 21
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_15 :
    m7bblo_09abb_odBoxOk 21
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_16 :
    m7bblo_09abb_odBoxOk 21
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_17 :
    m7bblo_09abb_odBoxOk 21
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_18 :
    m7bblo_09abb_odBoxOk 21
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_19 :
    m7bblo_09abb_odBoxOk 21
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_20 :
    m7bblo_09abb_odBoxOk 21
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od21_21 :
    m7bblo_09abb_odBoxOk 21
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 21
      48 1 22 1 m7bblo_09abb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od21_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od22_0 :
    m7bblo_09abb_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_1 :
    m7bblo_09abb_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_2 :
    m7bblo_09abb_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_3 :
    m7bblo_09abb_odBoxOk 22
      ⟨49, 51, 2, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_4 :
    m7bblo_09abb_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_5 :
    m7bblo_09abb_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_6 :
    m7bblo_09abb_odBoxOk 22
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_7 :
    m7bblo_09abb_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_8 :
    m7bblo_09abb_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_9 :
    m7bblo_09abb_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_10 :
    m7bblo_09abb_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_11 :
    m7bblo_09abb_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_12 :
    m7bblo_09abb_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_13 :
    m7bblo_09abb_odBoxOk 22
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_14 :
    m7bblo_09abb_odBoxOk 22
      ⟨71, 75, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_15 :
    m7bblo_09abb_odBoxOk 22
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_16 :
    m7bblo_09abb_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_17 :
    m7bblo_09abb_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_18 :
    m7bblo_09abb_odBoxOk 22
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od22_19 :
    m7bblo_09abb_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 22
      48 1 23 1 m7bblo_09abb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od22_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od23_0 :
    m7bblo_09abb_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_1 :
    m7bblo_09abb_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_2 :
    m7bblo_09abb_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_3 :
    m7bblo_09abb_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_4 :
    m7bblo_09abb_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_5 :
    m7bblo_09abb_odBoxOk 23
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_6 :
    m7bblo_09abb_odBoxOk 23
      ⟨109, 113, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_7 :
    m7bblo_09abb_odBoxOk 23
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_8 :
    m7bblo_09abb_odBoxOk 23
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_9 :
    m7bblo_09abb_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_10 :
    m7bblo_09abb_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_11 :
    m7bblo_09abb_odBoxOk 23
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_12 :
    m7bblo_09abb_odBoxOk 23
      ⟨133, 141, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_13 :
    m7bblo_09abb_odBoxOk 23
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_14 :
    m7bblo_09abb_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_15 :
    m7bblo_09abb_odBoxOk 23
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_16 :
    m7bblo_09abb_odBoxOk 23
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_17 :
    m7bblo_09abb_odBoxOk 23
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od23_18 :
    m7bblo_09abb_odBoxOk 23
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 23
      48 1 24 1 m7bblo_09abb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od23_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od24_0 :
    m7bblo_09abb_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_1 :
    m7bblo_09abb_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_2 :
    m7bblo_09abb_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_3 :
    m7bblo_09abb_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_4 :
    m7bblo_09abb_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_5 :
    m7bblo_09abb_odBoxOk 24
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_6 :
    m7bblo_09abb_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_7 :
    m7bblo_09abb_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_8 :
    m7bblo_09abb_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_9 :
    m7bblo_09abb_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_10 :
    m7bblo_09abb_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_11 :
    m7bblo_09abb_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_12 :
    m7bblo_09abb_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_13 :
    m7bblo_09abb_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_14 :
    m7bblo_09abb_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_15 :
    m7bblo_09abb_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_16 :
    m7bblo_09abb_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od24_17 :
    m7bblo_09abb_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 24
      48 1 25 1 m7bblo_09abb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od24_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od25_0 :
    m7bblo_09abb_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_1 :
    m7bblo_09abb_odBoxOk 25
      ⟨106, 107, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_2 :
    m7bblo_09abb_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_3 :
    m7bblo_09abb_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_4 :
    m7bblo_09abb_odBoxOk 25
      ⟨111, 115, 4, 21, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_5 :
    m7bblo_09abb_odBoxOk 25
      ⟨115, 119, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_6 :
    m7bblo_09abb_odBoxOk 25
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_7 :
    m7bblo_09abb_odBoxOk 25
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_8 :
    m7bblo_09abb_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_9 :
    m7bblo_09abb_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_10 :
    m7bblo_09abb_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_11 :
    m7bblo_09abb_odBoxOk 25
      ⟨139, 147, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_12 :
    m7bblo_09abb_odBoxOk 25
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_13 :
    m7bblo_09abb_odBoxOk 25
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_14 :
    m7bblo_09abb_odBoxOk 25
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_15 :
    m7bblo_09abb_odBoxOk 25
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od25_16 :
    m7bblo_09abb_odBoxOk 25
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 25
      48 1 26 1 m7bblo_09abb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od25_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od26_0 :
    m7bblo_09abb_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_1 :
    m7bblo_09abb_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_2 :
    m7bblo_09abb_odBoxOk 26
      ⟨28, 29, 1, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_3 :
    m7bblo_09abb_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_4 :
    m7bblo_09abb_odBoxOk 26
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_5 :
    m7bblo_09abb_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_6 :
    m7bblo_09abb_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_7 :
    m7bblo_09abb_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_8 :
    m7bblo_09abb_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_9 :
    m7bblo_09abb_odBoxOk 26
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_10 :
    m7bblo_09abb_odBoxOk 26
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_11 :
    m7bblo_09abb_odBoxOk 26
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_12 :
    m7bblo_09abb_odBoxOk 26
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_13 :
    m7bblo_09abb_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_14 :
    m7bblo_09abb_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od26_15 :
    m7bblo_09abb_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 26
      48 1 27 1 m7bblo_09abb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od26_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bblo_09abb_od27_0 :
    m7bblo_09abb_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_1 :
    m7bblo_09abb_odBoxOk 27
      ⟨114, 115, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_2 :
    m7bblo_09abb_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_3 :
    m7bblo_09abb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_4 :
    m7bblo_09abb_odBoxOk 27
      ⟨119, 123, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_5 :
    m7bblo_09abb_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_6 :
    m7bblo_09abb_odBoxOk 27
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_7 :
    m7bblo_09abb_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_8 :
    m7bblo_09abb_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_9 :
    m7bblo_09abb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_10 :
    m7bblo_09abb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_11 :
    m7bblo_09abb_odBoxOk 27
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_12 :
    m7bblo_09abb_odBoxOk 27
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_13 :
    m7bblo_09abb_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_14 :
    m7bblo_09abb_odBoxOk 27
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09abb_od27_15 :
    m7bblo_09abb_odBoxOk 27
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_09abb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09abb_pPos m7bblo_09abb_pNeg m7bblo_09abb_pPosCol m7bblo_09abb_pNegCol
      8228 8240 21555 21570 16000 27
      48 1 28 1 m7bblo_09abb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09abb_od27_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
