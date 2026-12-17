/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 13 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..39]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od21_0 :
    b4_00ababb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_1 :
    b4_00ababb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_2 :
    b4_00ababb_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_3 :
    b4_00ababb_odBoxOk 21
      ⟨93, 95, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_4 :
    b4_00ababb_odBoxOk 21
      ⟨95, 97, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_5 :
    b4_00ababb_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_6 :
    b4_00ababb_odBoxOk 21
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_7 :
    b4_00ababb_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_8 :
    b4_00ababb_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_9 :
    b4_00ababb_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_10 :
    b4_00ababb_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_11 :
    b4_00ababb_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_12 :
    b4_00ababb_odBoxOk 21
      ⟨111, 115, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_13 :
    b4_00ababb_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_14 :
    b4_00ababb_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_15 :
    b4_00ababb_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_16 :
    b4_00ababb_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_17 :
    b4_00ababb_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_18 :
    b4_00ababb_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_19 :
    b4_00ababb_odBoxOk 21
      ⟨139, 147, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_20 :
    b4_00ababb_odBoxOk 21
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_21 :
    b4_00ababb_odBoxOk 21
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_22 :
    b4_00ababb_odBoxOk 21
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_23 :
    b4_00ababb_odBoxOk 21
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od21_24 :
    b4_00ababb_odBoxOk 21
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 21
      48 1 22 1 b4_00ababb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od21_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od22_0 :
    b4_00ababb_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_1 :
    b4_00ababb_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_2 :
    b4_00ababb_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_3 :
    b4_00ababb_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_4 :
    b4_00ababb_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_5 :
    b4_00ababb_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_6 :
    b4_00ababb_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_7 :
    b4_00ababb_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_8 :
    b4_00ababb_odBoxOk 22
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_9 :
    b4_00ababb_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_10 :
    b4_00ababb_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_11 :
    b4_00ababb_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_12 :
    b4_00ababb_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_13 :
    b4_00ababb_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_14 :
    b4_00ababb_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_15 :
    b4_00ababb_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_16 :
    b4_00ababb_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_17 :
    b4_00ababb_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_18 :
    b4_00ababb_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_19 :
    b4_00ababb_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_20 :
    b4_00ababb_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_21 :
    b4_00ababb_odBoxOk 22
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_22 :
    b4_00ababb_odBoxOk 22
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_23 :
    b4_00ababb_odBoxOk 22
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_24 :
    b4_00ababb_odBoxOk 22
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_25 :
    b4_00ababb_odBoxOk 22
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_26 :
    b4_00ababb_odBoxOk 22
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_27 :
    b4_00ababb_odBoxOk 22
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od22_28 :
    b4_00ababb_odBoxOk 22
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 22
      48 1 23 1 b4_00ababb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od23_0 :
    b4_00ababb_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_1 :
    b4_00ababb_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_2 :
    b4_00ababb_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_3 :
    b4_00ababb_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_4 :
    b4_00ababb_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_5 :
    b4_00ababb_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_6 :
    b4_00ababb_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_7 :
    b4_00ababb_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_8 :
    b4_00ababb_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_9 :
    b4_00ababb_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_10 :
    b4_00ababb_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_11 :
    b4_00ababb_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_12 :
    b4_00ababb_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_13 :
    b4_00ababb_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_14 :
    b4_00ababb_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_15 :
    b4_00ababb_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_16 :
    b4_00ababb_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_17 :
    b4_00ababb_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_18 :
    b4_00ababb_odBoxOk 23
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_19 :
    b4_00ababb_odBoxOk 23
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_20 :
    b4_00ababb_odBoxOk 23
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_21 :
    b4_00ababb_odBoxOk 23
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_22 :
    b4_00ababb_odBoxOk 23
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od23_23 :
    b4_00ababb_odBoxOk 23
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 23
      48 1 24 1 b4_00ababb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od23_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od24_0 :
    b4_00ababb_odBoxOk 24
      ⟨50, 51, 2, 23, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_1 :
    b4_00ababb_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_2 :
    b4_00ababb_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_3 :
    b4_00ababb_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_4 :
    b4_00ababb_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_5 :
    b4_00ababb_odBoxOk 24
      ⟨55, 57, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_6 :
    b4_00ababb_odBoxOk 24
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_7 :
    b4_00ababb_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_8 :
    b4_00ababb_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_9 :
    b4_00ababb_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_10 :
    b4_00ababb_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_11 :
    b4_00ababb_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_12 :
    b4_00ababb_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_13 :
    b4_00ababb_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_14 :
    b4_00ababb_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_15 :
    b4_00ababb_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_16 :
    b4_00ababb_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_17 :
    b4_00ababb_odBoxOk 24
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_18 :
    b4_00ababb_odBoxOk 24
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_19 :
    b4_00ababb_odBoxOk 24
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_20 :
    b4_00ababb_odBoxOk 24
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_21 :
    b4_00ababb_odBoxOk 24
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_22 :
    b4_00ababb_odBoxOk 24
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_23 :
    b4_00ababb_odBoxOk 24
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od24_24 :
    b4_00ababb_odBoxOk 24
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 24
      48 1 25 1 b4_00ababb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od24_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od25_0 :
    b4_00ababb_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_1 :
    b4_00ababb_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_2 :
    b4_00ababb_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_3 :
    b4_00ababb_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_4 :
    b4_00ababb_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_5 :
    b4_00ababb_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_6 :
    b4_00ababb_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_7 :
    b4_00ababb_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_8 :
    b4_00ababb_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_9 :
    b4_00ababb_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_10 :
    b4_00ababb_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_11 :
    b4_00ababb_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_12 :
    b4_00ababb_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_13 :
    b4_00ababb_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_14 :
    b4_00ababb_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_15 :
    b4_00ababb_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_16 :
    b4_00ababb_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_17 :
    b4_00ababb_odBoxOk 25
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_18 :
    b4_00ababb_odBoxOk 25
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_19 :
    b4_00ababb_odBoxOk 25
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_20 :
    b4_00ababb_odBoxOk 25
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od25_21 :
    b4_00ababb_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 25
      48 1 26 1 b4_00ababb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od25_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od26_0 :
    b4_00ababb_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_1 :
    b4_00ababb_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_2 :
    b4_00ababb_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_3 :
    b4_00ababb_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_4 :
    b4_00ababb_odBoxOk 26
      ⟨29, 30, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_5 :
    b4_00ababb_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_6 :
    b4_00ababb_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_7 :
    b4_00ababb_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_8 :
    b4_00ababb_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_9 :
    b4_00ababb_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_10 :
    b4_00ababb_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_11 :
    b4_00ababb_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_12 :
    b4_00ababb_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_13 :
    b4_00ababb_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_14 :
    b4_00ababb_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_15 :
    b4_00ababb_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_16 :
    b4_00ababb_odBoxOk 26
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_17 :
    b4_00ababb_odBoxOk 26
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_18 :
    b4_00ababb_odBoxOk 26
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_19 :
    b4_00ababb_odBoxOk 26
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_20 :
    b4_00ababb_odBoxOk 26
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od26_21 :
    b4_00ababb_odBoxOk 26
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 26
      48 1 27 1 b4_00ababb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od26_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od27_0 :
    b4_00ababb_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_1 :
    b4_00ababb_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_2 :
    b4_00ababb_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_3 :
    b4_00ababb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_4 :
    b4_00ababb_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_5 :
    b4_00ababb_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_6 :
    b4_00ababb_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_7 :
    b4_00ababb_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_8 :
    b4_00ababb_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_9 :
    b4_00ababb_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_10 :
    b4_00ababb_odBoxOk 27
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_11 :
    b4_00ababb_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_12 :
    b4_00ababb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_13 :
    b4_00ababb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_14 :
    b4_00ababb_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_15 :
    b4_00ababb_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_16 :
    b4_00ababb_odBoxOk 27
      ⟨155, 163, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_17 :
    b4_00ababb_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_18 :
    b4_00ababb_odBoxOk 27
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_19 :
    b4_00ababb_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od27_20 :
    b4_00ababb_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 27
      48 1 28 1 b4_00ababb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od28_0 :
    b4_00ababb_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_1 :
    b4_00ababb_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_2 :
    b4_00ababb_odBoxOk 28
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_3 :
    b4_00ababb_odBoxOk 28
      ⟨61, 63, 2, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_4 :
    b4_00ababb_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_5 :
    b4_00ababb_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_6 :
    b4_00ababb_odBoxOk 28
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_7 :
    b4_00ababb_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_8 :
    b4_00ababb_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_9 :
    b4_00ababb_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_10 :
    b4_00ababb_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_11 :
    b4_00ababb_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_12 :
    b4_00ababb_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_13 :
    b4_00ababb_odBoxOk 28
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_14 :
    b4_00ababb_odBoxOk 28
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_15 :
    b4_00ababb_odBoxOk 28
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_16 :
    b4_00ababb_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_17 :
    b4_00ababb_odBoxOk 28
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od28_18 :
    b4_00ababb_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 28
      48 1 29 1 b4_00ababb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od28_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od29_0 :
    b4_00ababb_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_1 :
    b4_00ababb_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_2 :
    b4_00ababb_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_3 :
    b4_00ababb_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_4 :
    b4_00ababb_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_5 :
    b4_00ababb_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_6 :
    b4_00ababb_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_7 :
    b4_00ababb_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_8 :
    b4_00ababb_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_9 :
    b4_00ababb_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_10 :
    b4_00ababb_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_11 :
    b4_00ababb_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_12 :
    b4_00ababb_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_13 :
    b4_00ababb_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_14 :
    b4_00ababb_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_15 :
    b4_00ababb_odBoxOk 29
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_16 :
    b4_00ababb_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_17 :
    b4_00ababb_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od29_18 :
    b4_00ababb_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 29
      48 1 30 1 b4_00ababb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od29_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od30_0 :
    b4_00ababb_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_1 :
    b4_00ababb_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_2 :
    b4_00ababb_odBoxOk 30
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_3 :
    b4_00ababb_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_4 :
    b4_00ababb_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_5 :
    b4_00ababb_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_6 :
    b4_00ababb_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_7 :
    b4_00ababb_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_8 :
    b4_00ababb_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_9 :
    b4_00ababb_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_10 :
    b4_00ababb_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_11 :
    b4_00ababb_odBoxOk 30
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_12 :
    b4_00ababb_odBoxOk 30
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_13 :
    b4_00ababb_odBoxOk 30
      ⟨85, 89, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_14 :
    b4_00ababb_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od30_15 :
    b4_00ababb_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 30
      48 1 31 1 b4_00ababb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od30_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od31_0 :
    b4_00ababb_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_1 :
    b4_00ababb_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_2 :
    b4_00ababb_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_3 :
    b4_00ababb_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_4 :
    b4_00ababb_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_5 :
    b4_00ababb_odBoxOk 31
      ⟨137, 141, 4, 14, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_6 :
    b4_00ababb_odBoxOk 31
      ⟨141, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_7 :
    b4_00ababb_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_8 :
    b4_00ababb_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_9 :
    b4_00ababb_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_10 :
    b4_00ababb_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_11 :
    b4_00ababb_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_12 :
    b4_00ababb_odBoxOk 31
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_13 :
    b4_00ababb_odBoxOk 31
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_14 :
    b4_00ababb_odBoxOk 31
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od31_15 :
    b4_00ababb_odBoxOk 31
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 31
      48 1 32 1 b4_00ababb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od31_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od32_0 :
    b4_00ababb_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_1 :
    b4_00ababb_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_2 :
    b4_00ababb_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_3 :
    b4_00ababb_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_4 :
    b4_00ababb_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_5 :
    b4_00ababb_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_6 :
    b4_00ababb_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_7 :
    b4_00ababb_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_8 :
    b4_00ababb_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_9 :
    b4_00ababb_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_10 :
    b4_00ababb_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_11 :
    b4_00ababb_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_12 :
    b4_00ababb_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od32_13 :
    b4_00ababb_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 32
      48 1 33 1 b4_00ababb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od33_0 :
    b4_00ababb_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_1 :
    b4_00ababb_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_2 :
    b4_00ababb_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_3 :
    b4_00ababb_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_4 :
    b4_00ababb_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_5 :
    b4_00ababb_odBoxOk 33
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_6 :
    b4_00ababb_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_7 :
    b4_00ababb_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_8 :
    b4_00ababb_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_9 :
    b4_00ababb_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_10 :
    b4_00ababb_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_11 :
    b4_00ababb_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_12 :
    b4_00ababb_odBoxOk 33
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od33_13 :
    b4_00ababb_odBoxOk 33
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 33
      48 1 34 1 b4_00ababb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od33_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od34_0 :
    b4_00ababb_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_1 :
    b4_00ababb_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_2 :
    b4_00ababb_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_3 :
    b4_00ababb_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_4 :
    b4_00ababb_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_5 :
    b4_00ababb_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_6 :
    b4_00ababb_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_7 :
    b4_00ababb_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_8 :
    b4_00ababb_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_9 :
    b4_00ababb_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_10 :
    b4_00ababb_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od34_11 :
    b4_00ababb_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 34
      48 1 35 1 b4_00ababb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od35_0 :
    b4_00ababb_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_1 :
    b4_00ababb_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_2 :
    b4_00ababb_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_3 :
    b4_00ababb_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_4 :
    b4_00ababb_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_5 :
    b4_00ababb_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_6 :
    b4_00ababb_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_7 :
    b4_00ababb_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_8 :
    b4_00ababb_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_9 :
    b4_00ababb_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_10 :
    b4_00ababb_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_11 :
    b4_00ababb_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_12 :
    b4_00ababb_odBoxOk 35
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od35_13 :
    b4_00ababb_odBoxOk 35
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 35
      48 1 36 1 b4_00ababb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od36_0 :
    b4_00ababb_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_1 :
    b4_00ababb_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_2 :
    b4_00ababb_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_3 :
    b4_00ababb_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_4 :
    b4_00ababb_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_5 :
    b4_00ababb_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_6 :
    b4_00ababb_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_7 :
    b4_00ababb_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_8 :
    b4_00ababb_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od36_9 :
    b4_00ababb_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 36
      48 1 37 1 b4_00ababb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od36_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od37_0 :
    b4_00ababb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_1 :
    b4_00ababb_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_2 :
    b4_00ababb_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_3 :
    b4_00ababb_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_4 :
    b4_00ababb_odBoxOk 37
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_5 :
    b4_00ababb_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_6 :
    b4_00ababb_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_7 :
    b4_00ababb_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_8 :
    b4_00ababb_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_9 :
    b4_00ababb_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od37_10 :
    b4_00ababb_odBoxOk 37
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 37
      48 1 38 1 b4_00ababb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od38_0 :
    b4_00ababb_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_1 :
    b4_00ababb_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_2 :
    b4_00ababb_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_3 :
    b4_00ababb_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_4 :
    b4_00ababb_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_5 :
    b4_00ababb_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_6 :
    b4_00ababb_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od38_7 :
    b4_00ababb_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 38
      48 1 39 1 b4_00ababb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od38_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od39_0 :
    b4_00ababb_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_1 :
    b4_00ababb_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_2 :
    b4_00ababb_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_3 :
    b4_00ababb_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_4 :
    b4_00ababb_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_5 :
    b4_00ababb_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_6 :
    b4_00ababb_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_7 :
    b4_00ababb_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od39_8 :
    b4_00ababb_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 39
      48 1 40 1 b4_00ababb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
