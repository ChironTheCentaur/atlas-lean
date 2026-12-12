/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baCore

/-!
# Mixed Odd Chunk 13 for `[0.5165,0.51675]x[1.393,1.3935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [22..36]` for `m9t05_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_06ba_od22_0 :
    m9t05_06ba_odBoxOk 22
      ⟨46, 47, 2, 25, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_1 :
    m9t05_06ba_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_2 :
    m9t05_06ba_odBoxOk 22
      ⟨95, 97, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_3 :
    m9t05_06ba_odBoxOk 22
      ⟨97, 99, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_4 :
    m9t05_06ba_odBoxOk 22
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_5 :
    m9t05_06ba_odBoxOk 22
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_6 :
    m9t05_06ba_odBoxOk 22
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_7 :
    m9t05_06ba_odBoxOk 22
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_8 :
    m9t05_06ba_odBoxOk 22
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_9 :
    m9t05_06ba_odBoxOk 22
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_10 :
    m9t05_06ba_odBoxOk 22
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_11 :
    m9t05_06ba_odBoxOk 22
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_12 :
    m9t05_06ba_odBoxOk 22
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_13 :
    m9t05_06ba_odBoxOk 22
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_14 :
    m9t05_06ba_odBoxOk 22
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_15 :
    m9t05_06ba_odBoxOk 22
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_16 :
    m9t05_06ba_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_17 :
    m9t05_06ba_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_18 :
    m9t05_06ba_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_19 :
    m9t05_06ba_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_20 :
    m9t05_06ba_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_21 :
    m9t05_06ba_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_22 :
    m9t05_06ba_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_23 :
    m9t05_06ba_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_24 :
    m9t05_06ba_odBoxOk 22
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_25 :
    m9t05_06ba_odBoxOk 22
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_26 :
    m9t05_06ba_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_27 :
    m9t05_06ba_odBoxOk 22
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od22_28 :
    m9t05_06ba_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 22
      48 1 23 1 m9t05_06ba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od23_0 :
    m9t05_06ba_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_1 :
    m9t05_06ba_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_2 :
    m9t05_06ba_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_3 :
    m9t05_06ba_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_4 :
    m9t05_06ba_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_5 :
    m9t05_06ba_odBoxOk 23
      ⟨105, 109, 4, 22, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_6 :
    m9t05_06ba_odBoxOk 23
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_7 :
    m9t05_06ba_odBoxOk 23
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_8 :
    m9t05_06ba_odBoxOk 23
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_9 :
    m9t05_06ba_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_10 :
    m9t05_06ba_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_11 :
    m9t05_06ba_odBoxOk 23
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_12 :
    m9t05_06ba_odBoxOk 23
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_13 :
    m9t05_06ba_odBoxOk 23
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_14 :
    m9t05_06ba_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_15 :
    m9t05_06ba_odBoxOk 23
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_16 :
    m9t05_06ba_odBoxOk 23
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_17 :
    m9t05_06ba_odBoxOk 23
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od23_18 :
    m9t05_06ba_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 23
      48 1 24 1 m9t05_06ba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od23_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od24_0 :
    m9t05_06ba_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_1 :
    m9t05_06ba_odBoxOk 24
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_2 :
    m9t05_06ba_odBoxOk 24
      ⟨103, 105, 4, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_3 :
    m9t05_06ba_odBoxOk 24
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_4 :
    m9t05_06ba_odBoxOk 24
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_5 :
    m9t05_06ba_odBoxOk 24
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_6 :
    m9t05_06ba_odBoxOk 24
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_7 :
    m9t05_06ba_odBoxOk 24
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_8 :
    m9t05_06ba_odBoxOk 24
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_9 :
    m9t05_06ba_odBoxOk 24
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_10 :
    m9t05_06ba_odBoxOk 24
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_11 :
    m9t05_06ba_odBoxOk 24
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_12 :
    m9t05_06ba_odBoxOk 24
      ⟨123, 127, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_13 :
    m9t05_06ba_odBoxOk 24
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_14 :
    m9t05_06ba_odBoxOk 24
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_15 :
    m9t05_06ba_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_16 :
    m9t05_06ba_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_17 :
    m9t05_06ba_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_18 :
    m9t05_06ba_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_19 :
    m9t05_06ba_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_20 :
    m9t05_06ba_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_21 :
    m9t05_06ba_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_22 :
    m9t05_06ba_odBoxOk 24
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_23 :
    m9t05_06ba_odBoxOk 24
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_24 :
    m9t05_06ba_odBoxOk 24
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od24_25 :
    m9t05_06ba_odBoxOk 24
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 24
      48 1 25 1 m9t05_06ba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od24_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od25_0 :
    m9t05_06ba_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_1 :
    m9t05_06ba_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_2 :
    m9t05_06ba_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_3 :
    m9t05_06ba_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_4 :
    m9t05_06ba_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_5 :
    m9t05_06ba_odBoxOk 25
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_6 :
    m9t05_06ba_odBoxOk 25
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_7 :
    m9t05_06ba_odBoxOk 25
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_8 :
    m9t05_06ba_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_9 :
    m9t05_06ba_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_10 :
    m9t05_06ba_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_11 :
    m9t05_06ba_odBoxOk 25
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_12 :
    m9t05_06ba_odBoxOk 25
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_13 :
    m9t05_06ba_odBoxOk 25
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_14 :
    m9t05_06ba_odBoxOk 25
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_15 :
    m9t05_06ba_odBoxOk 25
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_16 :
    m9t05_06ba_odBoxOk 25
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od25_17 :
    m9t05_06ba_odBoxOk 25
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 25
      48 1 26 1 m9t05_06ba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od25_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od26_0 :
    m9t05_06ba_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_1 :
    m9t05_06ba_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_2 :
    m9t05_06ba_odBoxOk 26
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_3 :
    m9t05_06ba_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_4 :
    m9t05_06ba_odBoxOk 26
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_5 :
    m9t05_06ba_odBoxOk 26
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_6 :
    m9t05_06ba_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_7 :
    m9t05_06ba_odBoxOk 26
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_8 :
    m9t05_06ba_odBoxOk 26
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_9 :
    m9t05_06ba_odBoxOk 26
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_10 :
    m9t05_06ba_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_11 :
    m9t05_06ba_odBoxOk 26
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_12 :
    m9t05_06ba_odBoxOk 26
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_13 :
    m9t05_06ba_odBoxOk 26
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_14 :
    m9t05_06ba_odBoxOk 26
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_15 :
    m9t05_06ba_odBoxOk 26
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_16 :
    m9t05_06ba_odBoxOk 26
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_17 :
    m9t05_06ba_odBoxOk 26
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_18 :
    m9t05_06ba_odBoxOk 26
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_19 :
    m9t05_06ba_odBoxOk 26
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_20 :
    m9t05_06ba_odBoxOk 26
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_21 :
    m9t05_06ba_odBoxOk 26
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_22 :
    m9t05_06ba_odBoxOk 26
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od26_23 :
    m9t05_06ba_odBoxOk 26
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 26
      48 1 27 1 m9t05_06ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od26_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od27_0 :
    m9t05_06ba_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_1 :
    m9t05_06ba_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_2 :
    m9t05_06ba_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_3 :
    m9t05_06ba_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_4 :
    m9t05_06ba_odBoxOk 27
      ⟨119, 123, 4, 19, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_5 :
    m9t05_06ba_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_6 :
    m9t05_06ba_odBoxOk 27
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_7 :
    m9t05_06ba_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_8 :
    m9t05_06ba_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_9 :
    m9t05_06ba_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_10 :
    m9t05_06ba_odBoxOk 27
      ⟨143, 151, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_11 :
    m9t05_06ba_odBoxOk 27
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_12 :
    m9t05_06ba_odBoxOk 27
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_13 :
    m9t05_06ba_odBoxOk 27
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_14 :
    m9t05_06ba_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od27_15 :
    m9t05_06ba_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 27
      48 1 28 1 m9t05_06ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od27_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od28_0 :
    m9t05_06ba_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_1 :
    m9t05_06ba_odBoxOk 28
      ⟨118, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_2 :
    m9t05_06ba_odBoxOk 28
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_3 :
    m9t05_06ba_odBoxOk 28
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_4 :
    m9t05_06ba_odBoxOk 28
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_5 :
    m9t05_06ba_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_6 :
    m9t05_06ba_odBoxOk 28
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_7 :
    m9t05_06ba_odBoxOk 28
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_8 :
    m9t05_06ba_odBoxOk 28
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_9 :
    m9t05_06ba_odBoxOk 28
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_10 :
    m9t05_06ba_odBoxOk 28
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_11 :
    m9t05_06ba_odBoxOk 28
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_12 :
    m9t05_06ba_odBoxOk 28
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_13 :
    m9t05_06ba_odBoxOk 28
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_14 :
    m9t05_06ba_odBoxOk 28
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_15 :
    m9t05_06ba_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_16 :
    m9t05_06ba_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_17 :
    m9t05_06ba_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_18 :
    m9t05_06ba_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_19 :
    m9t05_06ba_odBoxOk 28
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_20 :
    m9t05_06ba_odBoxOk 28
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_21 :
    m9t05_06ba_odBoxOk 28
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od28_22 :
    m9t05_06ba_odBoxOk 28
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 28
      48 1 29 1 m9t05_06ba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od28_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od29_0 :
    m9t05_06ba_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_1 :
    m9t05_06ba_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_2 :
    m9t05_06ba_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_3 :
    m9t05_06ba_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_4 :
    m9t05_06ba_odBoxOk 29
      ⟨127, 131, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_5 :
    m9t05_06ba_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_6 :
    m9t05_06ba_odBoxOk 29
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_7 :
    m9t05_06ba_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_8 :
    m9t05_06ba_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_9 :
    m9t05_06ba_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_10 :
    m9t05_06ba_odBoxOk 29
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_11 :
    m9t05_06ba_odBoxOk 29
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_12 :
    m9t05_06ba_odBoxOk 29
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_13 :
    m9t05_06ba_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od29_14 :
    m9t05_06ba_odBoxOk 29
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 29
      48 1 30 1 m9t05_06ba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od29_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od30_0 :
    m9t05_06ba_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_1 :
    m9t05_06ba_odBoxOk 30
      ⟨63, 64, 2, 17, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_2 :
    m9t05_06ba_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_3 :
    m9t05_06ba_odBoxOk 30
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_4 :
    m9t05_06ba_odBoxOk 30
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_5 :
    m9t05_06ba_odBoxOk 30
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_6 :
    m9t05_06ba_odBoxOk 30
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_7 :
    m9t05_06ba_odBoxOk 30
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_8 :
    m9t05_06ba_odBoxOk 30
      ⟨35, 36, 1, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_9 :
    m9t05_06ba_odBoxOk 30
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_10 :
    m9t05_06ba_odBoxOk 30
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_11 :
    m9t05_06ba_odBoxOk 30
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_12 :
    m9t05_06ba_odBoxOk 30
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_13 :
    m9t05_06ba_odBoxOk 30
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_14 :
    m9t05_06ba_odBoxOk 30
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_15 :
    m9t05_06ba_odBoxOk 30
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_16 :
    m9t05_06ba_odBoxOk 30
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_17 :
    m9t05_06ba_odBoxOk 30
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_18 :
    m9t05_06ba_odBoxOk 30
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od30_19 :
    m9t05_06ba_odBoxOk 30
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 30
      48 1 31 1 m9t05_06ba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od30_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od31_0 :
    m9t05_06ba_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_1 :
    m9t05_06ba_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_2 :
    m9t05_06ba_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_3 :
    m9t05_06ba_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_4 :
    m9t05_06ba_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_5 :
    m9t05_06ba_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_6 :
    m9t05_06ba_odBoxOk 31
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_7 :
    m9t05_06ba_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_8 :
    m9t05_06ba_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_9 :
    m9t05_06ba_odBoxOk 31
      ⟨155, 163, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_10 :
    m9t05_06ba_odBoxOk 31
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_11 :
    m9t05_06ba_odBoxOk 31
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_12 :
    m9t05_06ba_odBoxOk 31
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od31_13 :
    m9t05_06ba_odBoxOk 31
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 31
      48 1 32 1 m9t05_06ba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od31_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od32_0 :
    m9t05_06ba_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_1 :
    m9t05_06ba_odBoxOk 32
      ⟨67, 68, 2, 15, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_2 :
    m9t05_06ba_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_3 :
    m9t05_06ba_odBoxOk 32
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_4 :
    m9t05_06ba_odBoxOk 32
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_5 :
    m9t05_06ba_odBoxOk 32
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_6 :
    m9t05_06ba_odBoxOk 32
      ⟨36, 37, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_7 :
    m9t05_06ba_odBoxOk 32
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_8 :
    m9t05_06ba_odBoxOk 32
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_9 :
    m9t05_06ba_odBoxOk 32
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_10 :
    m9t05_06ba_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_11 :
    m9t05_06ba_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_12 :
    m9t05_06ba_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_13 :
    m9t05_06ba_odBoxOk 32
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_14 :
    m9t05_06ba_odBoxOk 32
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_15 :
    m9t05_06ba_odBoxOk 32
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od32_16 :
    m9t05_06ba_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 32
      48 1 33 1 m9t05_06ba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od32_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od33_0 :
    m9t05_06ba_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_1 :
    m9t05_06ba_odBoxOk 33
      ⟨69, 70, 2, 14, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_2 :
    m9t05_06ba_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_3 :
    m9t05_06ba_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_4 :
    m9t05_06ba_odBoxOk 33
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_5 :
    m9t05_06ba_odBoxOk 33
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_6 :
    m9t05_06ba_odBoxOk 33
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_7 :
    m9t05_06ba_odBoxOk 33
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_8 :
    m9t05_06ba_odBoxOk 33
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_9 :
    m9t05_06ba_odBoxOk 33
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_10 :
    m9t05_06ba_odBoxOk 33
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od33_11 :
    m9t05_06ba_odBoxOk 33
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 33
      48 1 34 1 m9t05_06ba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od33_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od34_0 :
    m9t05_06ba_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_1 :
    m9t05_06ba_odBoxOk 34
      ⟨71, 72, 2, 13, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_2 :
    m9t05_06ba_odBoxOk 34
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_3 :
    m9t05_06ba_odBoxOk 34
      ⟨73, 74, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_4 :
    m9t05_06ba_odBoxOk 34
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_5 :
    m9t05_06ba_odBoxOk 34
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_6 :
    m9t05_06ba_odBoxOk 34
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_7 :
    m9t05_06ba_odBoxOk 34
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_8 :
    m9t05_06ba_odBoxOk 34
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_9 :
    m9t05_06ba_odBoxOk 34
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_10 :
    m9t05_06ba_odBoxOk 34
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_11 :
    m9t05_06ba_odBoxOk 34
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_12 :
    m9t05_06ba_odBoxOk 34
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_13 :
    m9t05_06ba_odBoxOk 34
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od34_14 :
    m9t05_06ba_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 34
      48 1 35 1 m9t05_06ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od34_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od35_0 :
    m9t05_06ba_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_1 :
    m9t05_06ba_odBoxOk 35
      ⟨73, 74, 2, 12, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_2 :
    m9t05_06ba_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_3 :
    m9t05_06ba_odBoxOk 35
      ⟨75, 77, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_4 :
    m9t05_06ba_odBoxOk 35
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_5 :
    m9t05_06ba_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_6 :
    m9t05_06ba_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_7 :
    m9t05_06ba_odBoxOk 35
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_8 :
    m9t05_06ba_odBoxOk 35
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od35_9 :
    m9t05_06ba_odBoxOk 35
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 35
      48 1 36 1 m9t05_06ba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od35_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od36_0 :
    m9t05_06ba_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_1 :
    m9t05_06ba_odBoxOk 36
      ⟨75, 76, 2, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_2 :
    m9t05_06ba_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_3 :
    m9t05_06ba_odBoxOk 36
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_4 :
    m9t05_06ba_odBoxOk 36
      ⟨39, 40, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_5 :
    m9t05_06ba_odBoxOk 36
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_6 :
    m9t05_06ba_odBoxOk 36
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_7 :
    m9t05_06ba_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_8 :
    m9t05_06ba_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_9 :
    m9t05_06ba_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_10 :
    m9t05_06ba_odBoxOk 36
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_11 :
    m9t05_06ba_odBoxOk 36
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od36_12 :
    m9t05_06ba_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_06ba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 36
      48 1 37 1 m9t05_06ba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od36_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
