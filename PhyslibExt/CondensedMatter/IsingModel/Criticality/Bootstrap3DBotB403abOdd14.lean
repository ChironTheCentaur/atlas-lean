/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB403abCore

/-!
# Mixed Odd Chunk 14 for `[0.5177,0.5184]x[1.335,1.3375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..27]` for `b4_03ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_03ab_od20_0 :
    b4_03ab_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_1 :
    b4_03ab_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_2 :
    b4_03ab_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_3 :
    b4_03ab_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_4 :
    b4_03ab_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_5 :
    b4_03ab_odBoxOk 20
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_6 :
    b4_03ab_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_7 :
    b4_03ab_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_8 :
    b4_03ab_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_9 :
    b4_03ab_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_10 :
    b4_03ab_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_11 :
    b4_03ab_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_12 :
    b4_03ab_odBoxOk 20
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_13 :
    b4_03ab_odBoxOk 20
      ⟨109, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_14 :
    b4_03ab_odBoxOk 20
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_15 :
    b4_03ab_odBoxOk 20
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_16 :
    b4_03ab_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_17 :
    b4_03ab_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_18 :
    b4_03ab_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_19 :
    b4_03ab_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_20 :
    b4_03ab_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_21 :
    b4_03ab_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_22 :
    b4_03ab_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_23 :
    b4_03ab_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_24 :
    b4_03ab_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_25 :
    b4_03ab_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_26 :
    b4_03ab_odBoxOk 20
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_27 :
    b4_03ab_odBoxOk 20
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_28 :
    b4_03ab_odBoxOk 20
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_29 :
    b4_03ab_odBoxOk 20
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_30 :
    b4_03ab_odBoxOk 20
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_31 :
    b4_03ab_odBoxOk 20
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od20_32 :
    b4_03ab_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 20
      48 1 21 1 b4_03ab_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od20_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od21_0 :
    b4_03ab_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_1 :
    b4_03ab_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_2 :
    b4_03ab_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_3 :
    b4_03ab_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_4 :
    b4_03ab_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_5 :
    b4_03ab_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_6 :
    b4_03ab_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_7 :
    b4_03ab_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_8 :
    b4_03ab_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_9 :
    b4_03ab_odBoxOk 21
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_10 :
    b4_03ab_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_11 :
    b4_03ab_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_12 :
    b4_03ab_odBoxOk 21
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_13 :
    b4_03ab_odBoxOk 21
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_14 :
    b4_03ab_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_15 :
    b4_03ab_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_16 :
    b4_03ab_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_17 :
    b4_03ab_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_18 :
    b4_03ab_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_19 :
    b4_03ab_odBoxOk 21
      ⟨139, 147, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_20 :
    b4_03ab_odBoxOk 21
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_21 :
    b4_03ab_odBoxOk 21
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_22 :
    b4_03ab_odBoxOk 21
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_23 :
    b4_03ab_odBoxOk 21
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od21_24 :
    b4_03ab_odBoxOk 21
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 21
      48 1 22 1 b4_03ab_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od21_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od22_0 :
    b4_03ab_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_1 :
    b4_03ab_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_2 :
    b4_03ab_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_3 :
    b4_03ab_odBoxOk 22
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_4 :
    b4_03ab_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_5 :
    b4_03ab_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_6 :
    b4_03ab_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_7 :
    b4_03ab_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_8 :
    b4_03ab_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_9 :
    b4_03ab_odBoxOk 22
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_10 :
    b4_03ab_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_11 :
    b4_03ab_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_12 :
    b4_03ab_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_13 :
    b4_03ab_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_14 :
    b4_03ab_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_15 :
    b4_03ab_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_16 :
    b4_03ab_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_17 :
    b4_03ab_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_18 :
    b4_03ab_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_19 :
    b4_03ab_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_20 :
    b4_03ab_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_21 :
    b4_03ab_odBoxOk 22
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_22 :
    b4_03ab_odBoxOk 22
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_23 :
    b4_03ab_odBoxOk 22
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_24 :
    b4_03ab_odBoxOk 22
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_25 :
    b4_03ab_odBoxOk 22
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_26 :
    b4_03ab_odBoxOk 22
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_27 :
    b4_03ab_odBoxOk 22
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od22_28 :
    b4_03ab_odBoxOk 22
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 22
      48 1 23 1 b4_03ab_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od23_0 :
    b4_03ab_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_1 :
    b4_03ab_odBoxOk 23
      ⟨98, 99, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_2 :
    b4_03ab_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_3 :
    b4_03ab_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_4 :
    b4_03ab_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_5 :
    b4_03ab_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_6 :
    b4_03ab_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_7 :
    b4_03ab_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_8 :
    b4_03ab_odBoxOk 23
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_9 :
    b4_03ab_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_10 :
    b4_03ab_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_11 :
    b4_03ab_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_12 :
    b4_03ab_odBoxOk 23
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_13 :
    b4_03ab_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_14 :
    b4_03ab_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_15 :
    b4_03ab_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_16 :
    b4_03ab_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_17 :
    b4_03ab_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_18 :
    b4_03ab_odBoxOk 23
      ⟨145, 153, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_19 :
    b4_03ab_odBoxOk 23
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_20 :
    b4_03ab_odBoxOk 23
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_21 :
    b4_03ab_odBoxOk 23
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_22 :
    b4_03ab_odBoxOk 23
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od23_23 :
    b4_03ab_odBoxOk 23
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 23
      48 1 24 1 b4_03ab_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od23_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od24_0 :
    b4_03ab_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_1 :
    b4_03ab_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_2 :
    b4_03ab_odBoxOk 24
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_3 :
    b4_03ab_odBoxOk 24
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_4 :
    b4_03ab_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_5 :
    b4_03ab_odBoxOk 24
      ⟨55, 57, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_6 :
    b4_03ab_odBoxOk 24
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_7 :
    b4_03ab_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_8 :
    b4_03ab_odBoxOk 24
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_9 :
    b4_03ab_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_10 :
    b4_03ab_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_11 :
    b4_03ab_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_12 :
    b4_03ab_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_13 :
    b4_03ab_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_14 :
    b4_03ab_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_15 :
    b4_03ab_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_16 :
    b4_03ab_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_17 :
    b4_03ab_odBoxOk 24
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_18 :
    b4_03ab_odBoxOk 24
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_19 :
    b4_03ab_odBoxOk 24
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_20 :
    b4_03ab_odBoxOk 24
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_21 :
    b4_03ab_odBoxOk 24
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_22 :
    b4_03ab_odBoxOk 24
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_23 :
    b4_03ab_odBoxOk 24
      ⟨91, 95, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od24_24 :
    b4_03ab_odBoxOk 24
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 24
      48 1 25 1 b4_03ab_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od24_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od25_0 :
    b4_03ab_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_1 :
    b4_03ab_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_2 :
    b4_03ab_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_3 :
    b4_03ab_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_4 :
    b4_03ab_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_5 :
    b4_03ab_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_6 :
    b4_03ab_odBoxOk 25
      ⟨115, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_7 :
    b4_03ab_odBoxOk 25
      ⟨117, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_8 :
    b4_03ab_odBoxOk 25
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_9 :
    b4_03ab_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_10 :
    b4_03ab_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_11 :
    b4_03ab_odBoxOk 25
      ⟨127, 131, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_12 :
    b4_03ab_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_13 :
    b4_03ab_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_14 :
    b4_03ab_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_15 :
    b4_03ab_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_16 :
    b4_03ab_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_17 :
    b4_03ab_odBoxOk 25
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_18 :
    b4_03ab_odBoxOk 25
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_19 :
    b4_03ab_odBoxOk 25
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_20 :
    b4_03ab_odBoxOk 25
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od25_21 :
    b4_03ab_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 25
      48 1 26 1 b4_03ab_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od25_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od26_0 :
    b4_03ab_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_1 :
    b4_03ab_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_2 :
    b4_03ab_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_3 :
    b4_03ab_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_4 :
    b4_03ab_odBoxOk 26
      ⟨29, 30, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_5 :
    b4_03ab_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_6 :
    b4_03ab_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_7 :
    b4_03ab_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_8 :
    b4_03ab_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_9 :
    b4_03ab_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_10 :
    b4_03ab_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_11 :
    b4_03ab_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_12 :
    b4_03ab_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_13 :
    b4_03ab_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_14 :
    b4_03ab_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_15 :
    b4_03ab_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_16 :
    b4_03ab_odBoxOk 26
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_17 :
    b4_03ab_odBoxOk 26
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_18 :
    b4_03ab_odBoxOk 26
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_19 :
    b4_03ab_odBoxOk 26
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_20 :
    b4_03ab_odBoxOk 26
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od26_21 :
    b4_03ab_odBoxOk 26
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 26
      48 1 27 1 b4_03ab_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od26_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_03ab_od27_0 :
    b4_03ab_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_1 :
    b4_03ab_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_2 :
    b4_03ab_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_3 :
    b4_03ab_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_4 :
    b4_03ab_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_5 :
    b4_03ab_odBoxOk 27
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_6 :
    b4_03ab_odBoxOk 27
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_7 :
    b4_03ab_odBoxOk 27
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_8 :
    b4_03ab_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_9 :
    b4_03ab_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_10 :
    b4_03ab_odBoxOk 27
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_11 :
    b4_03ab_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_12 :
    b4_03ab_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_13 :
    b4_03ab_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_14 :
    b4_03ab_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_15 :
    b4_03ab_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_16 :
    b4_03ab_odBoxOk 27
      ⟨155, 163, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_17 :
    b4_03ab_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_18 :
    b4_03ab_odBoxOk 27
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_19 :
    b4_03ab_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_03ab_od27_20 :
    b4_03ab_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_03ab_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_03ab_pPos b4_03ab_pNeg b4_03ab_pPosCol b4_03ab_pNegCol
      5177 5184 13350 13375 10000 27
      48 1 28 1 b4_03ab_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_03ab_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
