/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba11bbaCore

/-!
# Mixed Odd Chunk 13 for `[0.51425,0.515]x[1.3025,1.30375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..22]` for `m7ba_11bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_11bba_od17_0 :
    m7ba_11bba_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_1 :
    m7ba_11bba_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_2 :
    m7ba_11bba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_3 :
    m7ba_11bba_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_4 :
    m7ba_11bba_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_5 :
    m7ba_11bba_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_6 :
    m7ba_11bba_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_7 :
    m7ba_11bba_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_8 :
    m7ba_11bba_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_9 :
    m7ba_11bba_odBoxOk 17
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_10 :
    m7ba_11bba_odBoxOk 17
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_11 :
    m7ba_11bba_odBoxOk 17
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_12 :
    m7ba_11bba_odBoxOk 17
      ⟨85, 86, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_13 :
    m7ba_11bba_odBoxOk 17
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_14 :
    m7ba_11bba_odBoxOk 17
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_15 :
    m7ba_11bba_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_16 :
    m7ba_11bba_odBoxOk 17
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_17 :
    m7ba_11bba_odBoxOk 17
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_18 :
    m7ba_11bba_odBoxOk 17
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_19 :
    m7ba_11bba_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_20 :
    m7ba_11bba_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_21 :
    m7ba_11bba_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_22 :
    m7ba_11bba_odBoxOk 17
      ⟨103, 107, 4, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_23 :
    m7ba_11bba_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_24 :
    m7ba_11bba_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_25 :
    m7ba_11bba_odBoxOk 17
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_26 :
    m7ba_11bba_odBoxOk 17
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_27 :
    m7ba_11bba_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_28 :
    m7ba_11bba_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_29 :
    m7ba_11bba_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_30 :
    m7ba_11bba_odBoxOk 17
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_31 :
    m7ba_11bba_odBoxOk 17
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_32 :
    m7ba_11bba_odBoxOk 17
      ⟨143, 151, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_33 :
    m7ba_11bba_odBoxOk 17
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_34 :
    m7ba_11bba_odBoxOk 17
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_35 :
    m7ba_11bba_odBoxOk 17
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_36 :
    m7ba_11bba_odBoxOk 17
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od17_37 :
    m7ba_11bba_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_11bba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bba_pPos m7ba_11bba_pNeg m7ba_11bba_pPosCol m7ba_11bba_pNegCol
      2057 2060 5210 5215 4000 17
      48 1 18 1 m7ba_11bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od17_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_11bba_od18_0 :
    m7ba_11bba_odBoxOk 18
      ⟨76, 77, 4, 29, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_1 :
    m7ba_11bba_odBoxOk 18
      ⟨77, 78, 4, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_2 :
    m7ba_11bba_odBoxOk 18
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_3 :
    m7ba_11bba_odBoxOk 18
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_4 :
    m7ba_11bba_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_5 :
    m7ba_11bba_odBoxOk 18
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_6 :
    m7ba_11bba_odBoxOk 18
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_7 :
    m7ba_11bba_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_8 :
    m7ba_11bba_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_9 :
    m7ba_11bba_odBoxOk 18
      ⟨23, 24, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_10 :
    m7ba_11bba_odBoxOk 18
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_11 :
    m7ba_11bba_odBoxOk 18
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_12 :
    m7ba_11bba_odBoxOk 18
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_13 :
    m7ba_11bba_odBoxOk 18
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_14 :
    m7ba_11bba_odBoxOk 18
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_15 :
    m7ba_11bba_odBoxOk 18
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_16 :
    m7ba_11bba_odBoxOk 18
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_17 :
    m7ba_11bba_odBoxOk 18
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_18 :
    m7ba_11bba_odBoxOk 18
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_19 :
    m7ba_11bba_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_20 :
    m7ba_11bba_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_21 :
    m7ba_11bba_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_22 :
    m7ba_11bba_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_23 :
    m7ba_11bba_odBoxOk 18
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_24 :
    m7ba_11bba_odBoxOk 18
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_25 :
    m7ba_11bba_odBoxOk 18
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_26 :
    m7ba_11bba_odBoxOk 18
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_27 :
    m7ba_11bba_odBoxOk 18
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_28 :
    m7ba_11bba_odBoxOk 18
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_29 :
    m7ba_11bba_odBoxOk 18
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od18_30 :
    m7ba_11bba_odBoxOk 18
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_11bba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bba_pPos m7ba_11bba_pNeg m7ba_11bba_pPosCol m7ba_11bba_pNegCol
      2057 2060 5210 5215 4000 18
      48 1 19 1 m7ba_11bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od18_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_11bba_od19_0 :
    m7ba_11bba_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_1 :
    m7ba_11bba_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_2 :
    m7ba_11bba_odBoxOk 19
      ⟨83, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_3 :
    m7ba_11bba_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_4 :
    m7ba_11bba_odBoxOk 19
      ⟨87, 88, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_5 :
    m7ba_11bba_odBoxOk 19
      ⟨88, 89, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_6 :
    m7ba_11bba_odBoxOk 19
      ⟨89, 90, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_7 :
    m7ba_11bba_odBoxOk 19
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_8 :
    m7ba_11bba_odBoxOk 19
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_9 :
    m7ba_11bba_odBoxOk 19
      ⟨92, 93, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_10 :
    m7ba_11bba_odBoxOk 19
      ⟨93, 95, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_11 :
    m7ba_11bba_odBoxOk 19
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_12 :
    m7ba_11bba_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_13 :
    m7ba_11bba_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_14 :
    m7ba_11bba_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_15 :
    m7ba_11bba_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_16 :
    m7ba_11bba_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_17 :
    m7ba_11bba_odBoxOk 19
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_18 :
    m7ba_11bba_odBoxOk 19
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_19 :
    m7ba_11bba_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_20 :
    m7ba_11bba_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_21 :
    m7ba_11bba_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_22 :
    m7ba_11bba_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_23 :
    m7ba_11bba_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_24 :
    m7ba_11bba_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_25 :
    m7ba_11bba_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_26 :
    m7ba_11bba_odBoxOk 19
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_27 :
    m7ba_11bba_odBoxOk 19
      ⟨145, 153, 4, 12, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_28 :
    m7ba_11bba_odBoxOk 19
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_29 :
    m7ba_11bba_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_30 :
    m7ba_11bba_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_31 :
    m7ba_11bba_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od19_32 :
    m7ba_11bba_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_11bba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bba_pPos m7ba_11bba_pNeg m7ba_11bba_pPosCol m7ba_11bba_pNegCol
      2057 2060 5210 5215 4000 19
      48 1 20 1 m7ba_11bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od19_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_11bba_od20_0 :
    m7ba_11bba_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_1 :
    m7ba_11bba_odBoxOk 20
      ⟨85, 87, 4, 27, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_2 :
    m7ba_11bba_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_3 :
    m7ba_11bba_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_4 :
    m7ba_11bba_odBoxOk 20
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_5 :
    m7ba_11bba_odBoxOk 20
      ⟨93, 97, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_6 :
    m7ba_11bba_odBoxOk 20
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_7 :
    m7ba_11bba_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_8 :
    m7ba_11bba_odBoxOk 20
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_9 :
    m7ba_11bba_odBoxOk 20
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_10 :
    m7ba_11bba_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_11 :
    m7ba_11bba_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_12 :
    m7ba_11bba_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_13 :
    m7ba_11bba_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_14 :
    m7ba_11bba_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_15 :
    m7ba_11bba_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_16 :
    m7ba_11bba_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_17 :
    m7ba_11bba_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_18 :
    m7ba_11bba_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_19 :
    m7ba_11bba_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_20 :
    m7ba_11bba_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_21 :
    m7ba_11bba_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_22 :
    m7ba_11bba_odBoxOk 20
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_23 :
    m7ba_11bba_odBoxOk 20
      ⟨165, 173, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_24 :
    m7ba_11bba_odBoxOk 20
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_25 :
    m7ba_11bba_odBoxOk 20
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od20_26 :
    m7ba_11bba_odBoxOk 20
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_11bba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bba_pPos m7ba_11bba_pNeg m7ba_11bba_pPosCol m7ba_11bba_pNegCol
      2057 2060 5210 5215 4000 20
      48 1 21 1 m7ba_11bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od20_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_11bba_od21_0 :
    m7ba_11bba_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_1 :
    m7ba_11bba_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_2 :
    m7ba_11bba_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_3 :
    m7ba_11bba_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_4 :
    m7ba_11bba_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_5 :
    m7ba_11bba_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_6 :
    m7ba_11bba_odBoxOk 21
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_7 :
    m7ba_11bba_odBoxOk 21
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_8 :
    m7ba_11bba_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_9 :
    m7ba_11bba_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_10 :
    m7ba_11bba_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_11 :
    m7ba_11bba_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_12 :
    m7ba_11bba_odBoxOk 21
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_13 :
    m7ba_11bba_odBoxOk 21
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_14 :
    m7ba_11bba_odBoxOk 21
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_15 :
    m7ba_11bba_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_16 :
    m7ba_11bba_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_17 :
    m7ba_11bba_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_18 :
    m7ba_11bba_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_19 :
    m7ba_11bba_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_20 :
    m7ba_11bba_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_21 :
    m7ba_11bba_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_22 :
    m7ba_11bba_odBoxOk 21
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_23 :
    m7ba_11bba_odBoxOk 21
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_24 :
    m7ba_11bba_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_25 :
    m7ba_11bba_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_26 :
    m7ba_11bba_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od21_27 :
    m7ba_11bba_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_11bba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bba_pPos m7ba_11bba_pNeg m7ba_11bba_pPosCol m7ba_11bba_pNegCol
      2057 2060 5210 5215 4000 21
      48 1 22 1 m7ba_11bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od21_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_11bba_od22_0 :
    m7ba_11bba_odBoxOk 22
      ⟨46, 47, 2, 25, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_1 :
    m7ba_11bba_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_2 :
    m7ba_11bba_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_3 :
    m7ba_11bba_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_4 :
    m7ba_11bba_odBoxOk 22
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_5 :
    m7ba_11bba_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_6 :
    m7ba_11bba_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_7 :
    m7ba_11bba_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_8 :
    m7ba_11bba_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_9 :
    m7ba_11bba_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_10 :
    m7ba_11bba_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_11 :
    m7ba_11bba_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_12 :
    m7ba_11bba_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_13 :
    m7ba_11bba_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_14 :
    m7ba_11bba_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_15 :
    m7ba_11bba_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_16 :
    m7ba_11bba_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_17 :
    m7ba_11bba_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_18 :
    m7ba_11bba_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_19 :
    m7ba_11bba_odBoxOk 22
      ⟨81, 85, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_20 :
    m7ba_11bba_odBoxOk 22
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_21 :
    m7ba_11bba_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_11bba_od22_22 :
    m7ba_11bba_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_11bba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11bba_pPos m7ba_11bba_pNeg m7ba_11bba_pPosCol m7ba_11bba_pNegCol
      2057 2060 5210 5215 4000 22
      48 1 23 1 m7ba_11bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_11bba_od22_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
