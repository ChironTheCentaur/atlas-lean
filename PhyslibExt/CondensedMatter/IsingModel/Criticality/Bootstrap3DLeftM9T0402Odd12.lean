/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0402Core

/-!
# Mixed Odd Chunk 12 for `[0.515,0.516]x[1.391,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..19]` for `m9t04_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_02_od15_0 :
    m9t04_02_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_1 :
    m9t04_02_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_2 :
    m9t04_02_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_3 :
    m9t04_02_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_4 :
    m9t04_02_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_5 :
    m9t04_02_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_6 :
    m9t04_02_odBoxOk 15
      ⟨35, 36, 2, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_7 :
    m9t04_02_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_8 :
    m9t04_02_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_9 :
    m9t04_02_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_10 :
    m9t04_02_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_11 :
    m9t04_02_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_12 :
    m9t04_02_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_13 :
    m9t04_02_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_14 :
    m9t04_02_odBoxOk 15
      ⟨43, 45, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_15 :
    m9t04_02_odBoxOk 15
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_16 :
    m9t04_02_odBoxOk 15
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_17 :
    m9t04_02_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_18 :
    m9t04_02_odBoxOk 15
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_19 :
    m9t04_02_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_20 :
    m9t04_02_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_21 :
    m9t04_02_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_22 :
    m9t04_02_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_23 :
    m9t04_02_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_24 :
    m9t04_02_odBoxOk 15
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_25 :
    m9t04_02_odBoxOk 15
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_26 :
    m9t04_02_odBoxOk 15
      ⟨67, 71, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_27 :
    m9t04_02_odBoxOk 15
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_28 :
    m9t04_02_odBoxOk 15
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_29 :
    m9t04_02_odBoxOk 15
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_30 :
    m9t04_02_odBoxOk 15
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_31 :
    m9t04_02_odBoxOk 15
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od15_32 :
    m9t04_02_odBoxOk 15
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_02_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_02_pPos m9t04_02_pNeg m9t04_02_pPosCol m9t04_02_pNegCol
      1030 1032 2782 2783 2000 15
      48 1 16 1 m9t04_02_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od15_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_02_od16_0 :
    m9t04_02_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_1 :
    m9t04_02_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_2 :
    m9t04_02_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_3 :
    m9t04_02_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_4 :
    m9t04_02_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_5 :
    m9t04_02_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_6 :
    m9t04_02_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_7 :
    m9t04_02_odBoxOk 16
      ⟨75, 76, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_8 :
    m9t04_02_odBoxOk 16
      ⟨76, 77, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_9 :
    m9t04_02_odBoxOk 16
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_10 :
    m9t04_02_odBoxOk 16
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_11 :
    m9t04_02_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_12 :
    m9t04_02_odBoxOk 16
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_13 :
    m9t04_02_odBoxOk 16
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_14 :
    m9t04_02_odBoxOk 16
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_15 :
    m9t04_02_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_16 :
    m9t04_02_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_17 :
    m9t04_02_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_18 :
    m9t04_02_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_19 :
    m9t04_02_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_20 :
    m9t04_02_odBoxOk 16
      ⟨99, 103, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_21 :
    m9t04_02_odBoxOk 16
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_22 :
    m9t04_02_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_23 :
    m9t04_02_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_24 :
    m9t04_02_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_25 :
    m9t04_02_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_26 :
    m9t04_02_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_27 :
    m9t04_02_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_28 :
    m9t04_02_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_29 :
    m9t04_02_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_30 :
    m9t04_02_odBoxOk 16
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_31 :
    m9t04_02_odBoxOk 16
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_32 :
    m9t04_02_odBoxOk 16
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_33 :
    m9t04_02_odBoxOk 16
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_34 :
    m9t04_02_odBoxOk 16
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_35 :
    m9t04_02_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_36 :
    m9t04_02_odBoxOk 16
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od16_37 :
    m9t04_02_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_02_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_02_pPos m9t04_02_pNeg m9t04_02_pPosCol m9t04_02_pNegCol
      1030 1032 2782 2783 2000 16
      48 1 17 1 m9t04_02_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od16_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_02_od17_0 :
    m9t04_02_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_1 :
    m9t04_02_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_2 :
    m9t04_02_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_3 :
    m9t04_02_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_4 :
    m9t04_02_odBoxOk 17
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_5 :
    m9t04_02_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_6 :
    m9t04_02_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_7 :
    m9t04_02_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_8 :
    m9t04_02_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_9 :
    m9t04_02_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_10 :
    m9t04_02_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_11 :
    m9t04_02_odBoxOk 17
      ⟨45, 47, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_12 :
    m9t04_02_odBoxOk 17
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_13 :
    m9t04_02_odBoxOk 17
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_14 :
    m9t04_02_odBoxOk 17
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_15 :
    m9t04_02_odBoxOk 17
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_16 :
    m9t04_02_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_17 :
    m9t04_02_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_18 :
    m9t04_02_odBoxOk 17
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_19 :
    m9t04_02_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_20 :
    m9t04_02_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_21 :
    m9t04_02_odBoxOk 17
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_22 :
    m9t04_02_odBoxOk 17
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_23 :
    m9t04_02_odBoxOk 17
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_24 :
    m9t04_02_odBoxOk 17
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_25 :
    m9t04_02_odBoxOk 17
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_26 :
    m9t04_02_odBoxOk 17
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_27 :
    m9t04_02_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_28 :
    m9t04_02_odBoxOk 17
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od17_29 :
    m9t04_02_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_02_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_02_pPos m9t04_02_pNeg m9t04_02_pPosCol m9t04_02_pNegCol
      1030 1032 2782 2783 2000 17
      48 1 18 1 m9t04_02_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od17_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_02_od18_0 :
    m9t04_02_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_1 :
    m9t04_02_odBoxOk 18
      ⟨77, 78, 4, 29, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_2 :
    m9t04_02_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_3 :
    m9t04_02_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_4 :
    m9t04_02_odBoxOk 18
      ⟨40, 41, 2, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_5 :
    m9t04_02_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_6 :
    m9t04_02_odBoxOk 18
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_7 :
    m9t04_02_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_8 :
    m9t04_02_odBoxOk 18
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_9 :
    m9t04_02_odBoxOk 18
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_10 :
    m9t04_02_odBoxOk 18
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_11 :
    m9t04_02_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_12 :
    m9t04_02_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_13 :
    m9t04_02_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_14 :
    m9t04_02_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_15 :
    m9t04_02_odBoxOk 18
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_16 :
    m9t04_02_odBoxOk 18
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_17 :
    m9t04_02_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_18 :
    m9t04_02_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_19 :
    m9t04_02_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_20 :
    m9t04_02_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_21 :
    m9t04_02_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_22 :
    m9t04_02_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_23 :
    m9t04_02_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_24 :
    m9t04_02_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_25 :
    m9t04_02_odBoxOk 18
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_26 :
    m9t04_02_odBoxOk 18
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_27 :
    m9t04_02_odBoxOk 18
      ⟨75, 79, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_28 :
    m9t04_02_odBoxOk 18
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_29 :
    m9t04_02_odBoxOk 18
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_30 :
    m9t04_02_odBoxOk 18
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od18_31 :
    m9t04_02_odBoxOk 18
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_02_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_02_pPos m9t04_02_pNeg m9t04_02_pPosCol m9t04_02_pNegCol
      1030 1032 2782 2783 2000 18
      48 1 19 1 m9t04_02_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od18_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t04_02_od19_0 :
    m9t04_02_odBoxOk 19
      ⟨80, 81, 4, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_1 :
    m9t04_02_odBoxOk 19
      ⟨81, 83, 4, 28, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_2 :
    m9t04_02_odBoxOk 19
      ⟨83, 85, 4, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_3 :
    m9t04_02_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_4 :
    m9t04_02_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_5 :
    m9t04_02_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_6 :
    m9t04_02_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_7 :
    m9t04_02_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_8 :
    m9t04_02_odBoxOk 19
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_9 :
    m9t04_02_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_10 :
    m9t04_02_odBoxOk 19
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_11 :
    m9t04_02_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_12 :
    m9t04_02_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_13 :
    m9t04_02_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_14 :
    m9t04_02_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_15 :
    m9t04_02_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_16 :
    m9t04_02_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_17 :
    m9t04_02_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_18 :
    m9t04_02_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_19 :
    m9t04_02_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_20 :
    m9t04_02_odBoxOk 19
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_21 :
    m9t04_02_odBoxOk 19
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_22 :
    m9t04_02_odBoxOk 19
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_23 :
    m9t04_02_odBoxOk 19
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_24 :
    m9t04_02_odBoxOk 19
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_02_od19_25 :
    m9t04_02_odBoxOk 19
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_02_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_02_pPos m9t04_02_pNeg m9t04_02_pPosCol m9t04_02_pNegCol
      1030 1032 2782 2783 2000 19
      48 1 20 1 m9t04_02_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_02_od19_25 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
