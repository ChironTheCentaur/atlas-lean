/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Mixed Odd Chunk 9 for `[0.512,0.512375]x[1.289375,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..11]` for `m7a_17babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babab_od9_0 :
    m7a_17babab_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_1 :
    m7a_17babab_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_2 :
    m7a_17babab_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_3 :
    m7a_17babab_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_4 :
    m7a_17babab_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_5 :
    m7a_17babab_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_6 :
    m7a_17babab_odBoxOk 9
      ⟨167, 169, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_7 :
    m7a_17babab_odBoxOk 9
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_8 :
    m7a_17babab_odBoxOk 9
      ⟨85, 86, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_9 :
    m7a_17babab_odBoxOk 9
      ⟨86, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_10 :
    m7a_17babab_odBoxOk 9
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_11 :
    m7a_17babab_odBoxOk 9
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_12 :
    m7a_17babab_odBoxOk 9
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_13 :
    m7a_17babab_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_14 :
    m7a_17babab_odBoxOk 9
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_15 :
    m7a_17babab_odBoxOk 9
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_16 :
    m7a_17babab_odBoxOk 9
      ⟨93, 95, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_17 :
    m7a_17babab_odBoxOk 9
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_18 :
    m7a_17babab_odBoxOk 9
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_19 :
    m7a_17babab_odBoxOk 9
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_20 :
    m7a_17babab_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_21 :
    m7a_17babab_odBoxOk 9
      ⟨103, 105, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_22 :
    m7a_17babab_odBoxOk 9
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_23 :
    m7a_17babab_odBoxOk 9
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_24 :
    m7a_17babab_odBoxOk 9
      ⟨109, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_25 :
    m7a_17babab_odBoxOk 9
      ⟨113, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_26 :
    m7a_17babab_odBoxOk 9
      ⟨117, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_27 :
    m7a_17babab_odBoxOk 9
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_28 :
    m7a_17babab_odBoxOk 9
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_29 :
    m7a_17babab_odBoxOk 9
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_30 :
    m7a_17babab_odBoxOk 9
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_31 :
    m7a_17babab_odBoxOk 9
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_32 :
    m7a_17babab_odBoxOk 9
      ⟨141, 149, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_33 :
    m7a_17babab_odBoxOk 9
      ⟨149, 157, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_34 :
    m7a_17babab_odBoxOk 9
      ⟨157, 165, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_35 :
    m7a_17babab_odBoxOk 9
      ⟨165, 173, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_36 :
    m7a_17babab_odBoxOk 9
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_37 :
    m7a_17babab_odBoxOk 9
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_38 :
    m7a_17babab_odBoxOk 9
      ⟨189, 197, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_39 :
    m7a_17babab_odBoxOk 9
      ⟨197, 205, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_40 :
    m7a_17babab_odBoxOk 9
      ⟨205, 213, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_41 :
    m7a_17babab_odBoxOk 9
      ⟨213, 229, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_42 :
    m7a_17babab_odBoxOk 9
      ⟨229, 245, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_43 :
    m7a_17babab_odBoxOk 9
      ⟨245, 261, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_44 :
    m7a_17babab_odBoxOk 9
      ⟨261, 277, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_45 :
    m7a_17babab_odBoxOk 9
      ⟨277, 293, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_46 :
    m7a_17babab_odBoxOk 9
      ⟨293, 309, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_47 :
    m7a_17babab_odBoxOk 9
      ⟨309, 325, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_48 :
    m7a_17babab_odBoxOk 9
      ⟨325, 341, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_49 :
    m7a_17babab_odBoxOk 9
      ⟨341, 357, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od9_50 :
    m7a_17babab_odBoxOk 9
      ⟨357, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 9
      48 1 10 1 m7a_17babab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od9_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od10_0 :
    m7a_17babab_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_1 :
    m7a_17babab_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_2 :
    m7a_17babab_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_3 :
    m7a_17babab_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_4 :
    m7a_17babab_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_5 :
    m7a_17babab_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_6 :
    m7a_17babab_odBoxOk 10
      ⟨47, 48, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_7 :
    m7a_17babab_odBoxOk 10
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_8 :
    m7a_17babab_odBoxOk 10
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_9 :
    m7a_17babab_odBoxOk 10
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_10 :
    m7a_17babab_odBoxOk 10
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_11 :
    m7a_17babab_odBoxOk 10
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_12 :
    m7a_17babab_odBoxOk 10
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_13 :
    m7a_17babab_odBoxOk 10
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_14 :
    m7a_17babab_odBoxOk 10
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_15 :
    m7a_17babab_odBoxOk 10
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_16 :
    m7a_17babab_odBoxOk 10
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_17 :
    m7a_17babab_odBoxOk 10
      ⟨29, 30, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_18 :
    m7a_17babab_odBoxOk 10
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_19 :
    m7a_17babab_odBoxOk 10
      ⟨31, 32, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_20 :
    m7a_17babab_odBoxOk 10
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_21 :
    m7a_17babab_odBoxOk 10
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_22 :
    m7a_17babab_odBoxOk 10
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_23 :
    m7a_17babab_odBoxOk 10
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_24 :
    m7a_17babab_odBoxOk 10
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_25 :
    m7a_17babab_odBoxOk 10
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_26 :
    m7a_17babab_odBoxOk 10
      ⟨19, 20, 1, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_27 :
    m7a_17babab_odBoxOk 10
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_28 :
    m7a_17babab_odBoxOk 10
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_29 :
    m7a_17babab_odBoxOk 10
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_30 :
    m7a_17babab_odBoxOk 10
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_31 :
    m7a_17babab_odBoxOk 10
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_32 :
    m7a_17babab_odBoxOk 10
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_33 :
    m7a_17babab_odBoxOk 10
      ⟨26, 28, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_34 :
    m7a_17babab_odBoxOk 10
      ⟨28, 30, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_35 :
    m7a_17babab_odBoxOk 10
      ⟨30, 32, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_36 :
    m7a_17babab_odBoxOk 10
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_37 :
    m7a_17babab_odBoxOk 10
      ⟨34, 36, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_38 :
    m7a_17babab_odBoxOk 10
      ⟨36, 38, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_39 :
    m7a_17babab_odBoxOk 10
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_40 :
    m7a_17babab_odBoxOk 10
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_41 :
    m7a_17babab_odBoxOk 10
      ⟨42, 46, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od10_42 :
    m7a_17babab_odBoxOk 10
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 10
      48 1 11 1 m7a_17babab_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od10_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babab_od11_0 :
    m7a_17babab_odBoxOk 11
      ⟨48, 49, 4, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_1 :
    m7a_17babab_odBoxOk 11
      ⟨49, 50, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_2 :
    m7a_17babab_odBoxOk 11
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_3 :
    m7a_17babab_odBoxOk 11
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_4 :
    m7a_17babab_odBoxOk 11
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_5 :
    m7a_17babab_odBoxOk 11
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_6 :
    m7a_17babab_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_7 :
    m7a_17babab_odBoxOk 11
      ⟨55, 56, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_8 :
    m7a_17babab_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_9 :
    m7a_17babab_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_10 :
    m7a_17babab_odBoxOk 11
      ⟨29, 30, 2, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_11 :
    m7a_17babab_odBoxOk 11
      ⟨30, 31, 2, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_12 :
    m7a_17babab_odBoxOk 11
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_13 :
    m7a_17babab_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_14 :
    m7a_17babab_odBoxOk 11
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_15 :
    m7a_17babab_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_16 :
    m7a_17babab_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_17 :
    m7a_17babab_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_18 :
    m7a_17babab_odBoxOk 11
      ⟨37, 39, 2, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_19 :
    m7a_17babab_odBoxOk 11
      ⟨39, 41, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_20 :
    m7a_17babab_odBoxOk 11
      ⟨41, 43, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_21 :
    m7a_17babab_odBoxOk 11
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_22 :
    m7a_17babab_odBoxOk 11
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_23 :
    m7a_17babab_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_24 :
    m7a_17babab_odBoxOk 11
      ⟨49, 51, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_25 :
    m7a_17babab_odBoxOk 11
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_26 :
    m7a_17babab_odBoxOk 11
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_27 :
    m7a_17babab_odBoxOk 11
      ⟨55, 59, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_28 :
    m7a_17babab_odBoxOk 11
      ⟨59, 63, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_29 :
    m7a_17babab_odBoxOk 11
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_30 :
    m7a_17babab_odBoxOk 11
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_31 :
    m7a_17babab_odBoxOk 11
      ⟨71, 75, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_32 :
    m7a_17babab_odBoxOk 11
      ⟨75, 79, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_33 :
    m7a_17babab_odBoxOk 11
      ⟨79, 83, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_34 :
    m7a_17babab_odBoxOk 11
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_35 :
    m7a_17babab_odBoxOk 11
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od11_36 :
    m7a_17babab_odBoxOk 11
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 11
      48 1 12 1 m7a_17babab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od11_36 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
