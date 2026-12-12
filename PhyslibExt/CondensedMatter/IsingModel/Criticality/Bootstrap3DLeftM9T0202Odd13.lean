/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0202Core

/-!
# Mixed Odd Chunk 13 for `[0.515,0.516]x[1.387,1.3875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..34]` for `m9t02_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_02_od21_0 :
    m9t02_02_odBoxOk 21
      ⟨44, 45, 2, 26, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_1 :
    m9t02_02_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_2 :
    m9t02_02_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_3 :
    m9t02_02_odBoxOk 21
      ⟨93, 95, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_4 :
    m9t02_02_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_5 :
    m9t02_02_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_6 :
    m9t02_02_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_7 :
    m9t02_02_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_8 :
    m9t02_02_odBoxOk 21
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_9 :
    m9t02_02_odBoxOk 21
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_10 :
    m9t02_02_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_11 :
    m9t02_02_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_12 :
    m9t02_02_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_13 :
    m9t02_02_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_14 :
    m9t02_02_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_15 :
    m9t02_02_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_16 :
    m9t02_02_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_17 :
    m9t02_02_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_18 :
    m9t02_02_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_19 :
    m9t02_02_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_20 :
    m9t02_02_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_21 :
    m9t02_02_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_22 :
    m9t02_02_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_23 :
    m9t02_02_odBoxOk 21
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_24 :
    m9t02_02_odBoxOk 21
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_25 :
    m9t02_02_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od21_26 :
    m9t02_02_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 21
      48 1 22 1 m9t02_02_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od21_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od22_0 :
    m9t02_02_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_1 :
    m9t02_02_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_2 :
    m9t02_02_odBoxOk 22
      ⟨95, 97, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_3 :
    m9t02_02_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_4 :
    m9t02_02_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_5 :
    m9t02_02_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_6 :
    m9t02_02_odBoxOk 22
      ⟨103, 107, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_7 :
    m9t02_02_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_8 :
    m9t02_02_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_9 :
    m9t02_02_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_10 :
    m9t02_02_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_11 :
    m9t02_02_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_12 :
    m9t02_02_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_13 :
    m9t02_02_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_14 :
    m9t02_02_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_15 :
    m9t02_02_odBoxOk 22
      ⟨139, 147, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_16 :
    m9t02_02_odBoxOk 22
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_17 :
    m9t02_02_odBoxOk 22
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_18 :
    m9t02_02_odBoxOk 22
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_19 :
    m9t02_02_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_20 :
    m9t02_02_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od22_21 :
    m9t02_02_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 22
      48 1 23 1 m9t02_02_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od22_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od23_0 :
    m9t02_02_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_1 :
    m9t02_02_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_2 :
    m9t02_02_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_3 :
    m9t02_02_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_4 :
    m9t02_02_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_5 :
    m9t02_02_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_6 :
    m9t02_02_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_7 :
    m9t02_02_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_8 :
    m9t02_02_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_9 :
    m9t02_02_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_10 :
    m9t02_02_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_11 :
    m9t02_02_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_12 :
    m9t02_02_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_13 :
    m9t02_02_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_14 :
    m9t02_02_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_15 :
    m9t02_02_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_16 :
    m9t02_02_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_17 :
    m9t02_02_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_18 :
    m9t02_02_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_19 :
    m9t02_02_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_20 :
    m9t02_02_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_21 :
    m9t02_02_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_22 :
    m9t02_02_odBoxOk 23
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_23 :
    m9t02_02_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od23_24 :
    m9t02_02_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 23
      48 1 24 1 m9t02_02_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od23_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od24_0 :
    m9t02_02_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_1 :
    m9t02_02_odBoxOk 24
      ⟨51, 52, 2, 23, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_2 :
    m9t02_02_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_3 :
    m9t02_02_odBoxOk 24
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_4 :
    m9t02_02_odBoxOk 24
      ⟨27, 28, 1, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_5 :
    m9t02_02_odBoxOk 24
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_6 :
    m9t02_02_odBoxOk 24
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_7 :
    m9t02_02_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_8 :
    m9t02_02_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_9 :
    m9t02_02_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_10 :
    m9t02_02_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_11 :
    m9t02_02_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_12 :
    m9t02_02_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_13 :
    m9t02_02_odBoxOk 24
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_14 :
    m9t02_02_odBoxOk 24
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_15 :
    m9t02_02_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_16 :
    m9t02_02_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_17 :
    m9t02_02_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od24_18 :
    m9t02_02_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 24
      48 1 25 1 m9t02_02_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od24_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od25_0 :
    m9t02_02_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_1 :
    m9t02_02_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_2 :
    m9t02_02_odBoxOk 25
      ⟨107, 109, 4, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_3 :
    m9t02_02_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_4 :
    m9t02_02_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_5 :
    m9t02_02_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_6 :
    m9t02_02_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_7 :
    m9t02_02_odBoxOk 25
      ⟨117, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_8 :
    m9t02_02_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_9 :
    m9t02_02_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_10 :
    m9t02_02_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_11 :
    m9t02_02_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_12 :
    m9t02_02_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_13 :
    m9t02_02_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_14 :
    m9t02_02_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_15 :
    m9t02_02_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_16 :
    m9t02_02_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_17 :
    m9t02_02_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_18 :
    m9t02_02_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_19 :
    m9t02_02_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_20 :
    m9t02_02_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_21 :
    m9t02_02_odBoxOk 25
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_22 :
    m9t02_02_odBoxOk 25
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od25_23 :
    m9t02_02_odBoxOk 25
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 25
      48 1 26 1 m9t02_02_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od25_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od26_0 :
    m9t02_02_odBoxOk 26
      ⟨54, 55, 2, 21, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_1 :
    m9t02_02_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_2 :
    m9t02_02_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_3 :
    m9t02_02_odBoxOk 26
      ⟨57, 59, 2, 20, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_4 :
    m9t02_02_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_5 :
    m9t02_02_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_6 :
    m9t02_02_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_7 :
    m9t02_02_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_8 :
    m9t02_02_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_9 :
    m9t02_02_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_10 :
    m9t02_02_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_11 :
    m9t02_02_odBoxOk 26
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_12 :
    m9t02_02_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_13 :
    m9t02_02_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_14 :
    m9t02_02_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_15 :
    m9t02_02_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od26_16 :
    m9t02_02_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 26
      48 1 27 1 m9t02_02_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od26_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od27_0 :
    m9t02_02_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_1 :
    m9t02_02_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_2 :
    m9t02_02_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_3 :
    m9t02_02_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_4 :
    m9t02_02_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_5 :
    m9t02_02_odBoxOk 27
      ⟨121, 125, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_6 :
    m9t02_02_odBoxOk 27
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_7 :
    m9t02_02_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_8 :
    m9t02_02_odBoxOk 27
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_9 :
    m9t02_02_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_10 :
    m9t02_02_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_11 :
    m9t02_02_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_12 :
    m9t02_02_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_13 :
    m9t02_02_odBoxOk 27
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_14 :
    m9t02_02_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_15 :
    m9t02_02_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_16 :
    m9t02_02_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_17 :
    m9t02_02_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_18 :
    m9t02_02_odBoxOk 27
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_19 :
    m9t02_02_odBoxOk 27
      ⟨177, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od27_20 :
    m9t02_02_odBoxOk 27
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 27
      48 1 28 1 m9t02_02_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od28_0 :
    m9t02_02_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_1 :
    m9t02_02_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_2 :
    m9t02_02_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_3 :
    m9t02_02_odBoxOk 28
      ⟨61, 63, 2, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_4 :
    m9t02_02_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_5 :
    m9t02_02_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_6 :
    m9t02_02_odBoxOk 28
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_7 :
    m9t02_02_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_8 :
    m9t02_02_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_9 :
    m9t02_02_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_10 :
    m9t02_02_odBoxOk 28
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_11 :
    m9t02_02_odBoxOk 28
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_12 :
    m9t02_02_odBoxOk 28
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_13 :
    m9t02_02_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od28_14 :
    m9t02_02_odBoxOk 28
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 28
      48 1 29 1 m9t02_02_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od28_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od29_0 :
    m9t02_02_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_1 :
    m9t02_02_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_2 :
    m9t02_02_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_3 :
    m9t02_02_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_4 :
    m9t02_02_odBoxOk 29
      ⟨127, 131, 4, 17, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_5 :
    m9t02_02_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_6 :
    m9t02_02_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_7 :
    m9t02_02_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_8 :
    m9t02_02_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_9 :
    m9t02_02_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_10 :
    m9t02_02_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_11 :
    m9t02_02_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_12 :
    m9t02_02_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_13 :
    m9t02_02_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_14 :
    m9t02_02_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_15 :
    m9t02_02_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_16 :
    m9t02_02_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_17 :
    m9t02_02_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_18 :
    m9t02_02_odBoxOk 29
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od29_19 :
    m9t02_02_odBoxOk 29
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 29
      48 1 30 1 m9t02_02_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od29_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od30_0 :
    m9t02_02_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_1 :
    m9t02_02_odBoxOk 30
      ⟨63, 64, 2, 17, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_2 :
    m9t02_02_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_3 :
    m9t02_02_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_4 :
    m9t02_02_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_5 :
    m9t02_02_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_6 :
    m9t02_02_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_7 :
    m9t02_02_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_8 :
    m9t02_02_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_9 :
    m9t02_02_odBoxOk 30
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_10 :
    m9t02_02_odBoxOk 30
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_11 :
    m9t02_02_odBoxOk 30
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_12 :
    m9t02_02_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od30_13 :
    m9t02_02_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 30
      48 1 31 1 m9t02_02_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od30_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od31_0 :
    m9t02_02_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_1 :
    m9t02_02_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_2 :
    m9t02_02_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_3 :
    m9t02_02_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_4 :
    m9t02_02_odBoxOk 31
      ⟨135, 139, 4, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_5 :
    m9t02_02_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_6 :
    m9t02_02_odBoxOk 31
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_7 :
    m9t02_02_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_8 :
    m9t02_02_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_9 :
    m9t02_02_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_10 :
    m9t02_02_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_11 :
    m9t02_02_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_12 :
    m9t02_02_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_13 :
    m9t02_02_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_14 :
    m9t02_02_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_15 :
    m9t02_02_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_16 :
    m9t02_02_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od31_17 :
    m9t02_02_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 31
      48 1 32 1 m9t02_02_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od31_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od32_0 :
    m9t02_02_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_1 :
    m9t02_02_odBoxOk 32
      ⟨67, 68, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_2 :
    m9t02_02_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_3 :
    m9t02_02_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_4 :
    m9t02_02_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_5 :
    m9t02_02_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_6 :
    m9t02_02_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_7 :
    m9t02_02_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_8 :
    m9t02_02_odBoxOk 32
      ⟨79, 83, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_9 :
    m9t02_02_odBoxOk 32
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_10 :
    m9t02_02_odBoxOk 32
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od32_11 :
    m9t02_02_odBoxOk 32
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 32
      48 1 33 1 m9t02_02_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od32_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od33_0 :
    m9t02_02_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_1 :
    m9t02_02_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_2 :
    m9t02_02_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_3 :
    m9t02_02_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_4 :
    m9t02_02_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_5 :
    m9t02_02_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_6 :
    m9t02_02_odBoxOk 33
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_7 :
    m9t02_02_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_8 :
    m9t02_02_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_9 :
    m9t02_02_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_10 :
    m9t02_02_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_11 :
    m9t02_02_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_12 :
    m9t02_02_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_13 :
    m9t02_02_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_14 :
    m9t02_02_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od33_15 :
    m9t02_02_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 33
      48 1 34 1 m9t02_02_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_02_od34_0 :
    m9t02_02_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_1 :
    m9t02_02_odBoxOk 34
      ⟨71, 72, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_2 :
    m9t02_02_odBoxOk 34
      ⟨36, 37, 1, 12, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_3 :
    m9t02_02_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_4 :
    m9t02_02_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_5 :
    m9t02_02_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_6 :
    m9t02_02_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_7 :
    m9t02_02_odBoxOk 34
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_8 :
    m9t02_02_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_9 :
    m9t02_02_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od34_10 :
    m9t02_02_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_02_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 34
      48 1 35 1 m9t02_02_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od34_10 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
