/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaaCore

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5177]x[1.2585,1.25925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..17]` for `b3a_09bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbaa_od10_0 :
    b3a_09bbaa_odBoxOk 10
      ⟨44, 45, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_1 :
    b3a_09bbaa_odBoxOk 10
      ⟨45, 46, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_2 :
    b3a_09bbaa_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_3 :
    b3a_09bbaa_odBoxOk 10
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_4 :
    b3a_09bbaa_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_5 :
    b3a_09bbaa_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_6 :
    b3a_09bbaa_odBoxOk 10
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_7 :
    b3a_09bbaa_odBoxOk 10
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_8 :
    b3a_09bbaa_odBoxOk 10
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_9 :
    b3a_09bbaa_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_10 :
    b3a_09bbaa_odBoxOk 10
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_11 :
    b3a_09bbaa_odBoxOk 10
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_12 :
    b3a_09bbaa_odBoxOk 10
      ⟨111, 115, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_13 :
    b3a_09bbaa_odBoxOk 10
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_14 :
    b3a_09bbaa_odBoxOk 10
      ⟨119, 123, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_15 :
    b3a_09bbaa_odBoxOk 10
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_16 :
    b3a_09bbaa_odBoxOk 10
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_17 :
    b3a_09bbaa_odBoxOk 10
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_18 :
    b3a_09bbaa_odBoxOk 10
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_19 :
    b3a_09bbaa_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_20 :
    b3a_09bbaa_odBoxOk 10
      ⟨143, 151, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_21 :
    b3a_09bbaa_odBoxOk 10
      ⟨151, 159, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_22 :
    b3a_09bbaa_odBoxOk 10
      ⟨159, 167, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_23 :
    b3a_09bbaa_odBoxOk 10
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_24 :
    b3a_09bbaa_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_25 :
    b3a_09bbaa_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_26 :
    b3a_09bbaa_odBoxOk 10
      ⟨191, 199, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_27 :
    b3a_09bbaa_odBoxOk 10
      ⟨199, 207, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_28 :
    b3a_09bbaa_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_29 :
    b3a_09bbaa_odBoxOk 10
      ⟨215, 231, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_30 :
    b3a_09bbaa_odBoxOk 10
      ⟨231, 247, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_31 :
    b3a_09bbaa_odBoxOk 10
      ⟨247, 263, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_32 :
    b3a_09bbaa_odBoxOk 10
      ⟨263, 279, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_33 :
    b3a_09bbaa_odBoxOk 10
      ⟨279, 295, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_34 :
    b3a_09bbaa_odBoxOk 10
      ⟨295, 311, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_35 :
    b3a_09bbaa_odBoxOk 10
      ⟨311, 327, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_36 :
    b3a_09bbaa_odBoxOk 10
      ⟨327, 343, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_37 :
    b3a_09bbaa_odBoxOk 10
      ⟨343, 375, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od10_38 :
    b3a_09bbaa_odBoxOk 10
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 10
      48 1 11 1 b3a_09bbaa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od10_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od11_0 :
    b3a_09bbaa_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_1 :
    b3a_09bbaa_odBoxOk 11
      ⟨49, 50, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_2 :
    b3a_09bbaa_odBoxOk 11
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_3 :
    b3a_09bbaa_odBoxOk 11
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_4 :
    b3a_09bbaa_odBoxOk 11
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_5 :
    b3a_09bbaa_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_6 :
    b3a_09bbaa_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_7 :
    b3a_09bbaa_odBoxOk 11
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_8 :
    b3a_09bbaa_odBoxOk 11
      ⟨28, 29, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_9 :
    b3a_09bbaa_odBoxOk 11
      ⟨29, 30, 2, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_10 :
    b3a_09bbaa_odBoxOk 11
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_11 :
    b3a_09bbaa_odBoxOk 11
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_12 :
    b3a_09bbaa_odBoxOk 11
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_13 :
    b3a_09bbaa_odBoxOk 11
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_14 :
    b3a_09bbaa_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_15 :
    b3a_09bbaa_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_16 :
    b3a_09bbaa_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_17 :
    b3a_09bbaa_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_18 :
    b3a_09bbaa_odBoxOk 11
      ⟨38, 39, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_19 :
    b3a_09bbaa_odBoxOk 11
      ⟨39, 41, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_20 :
    b3a_09bbaa_odBoxOk 11
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_21 :
    b3a_09bbaa_odBoxOk 11
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_22 :
    b3a_09bbaa_odBoxOk 11
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_23 :
    b3a_09bbaa_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_24 :
    b3a_09bbaa_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_25 :
    b3a_09bbaa_odBoxOk 11
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_26 :
    b3a_09bbaa_odBoxOk 11
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_27 :
    b3a_09bbaa_odBoxOk 11
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_28 :
    b3a_09bbaa_odBoxOk 11
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_29 :
    b3a_09bbaa_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_30 :
    b3a_09bbaa_odBoxOk 11
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_31 :
    b3a_09bbaa_odBoxOk 11
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_32 :
    b3a_09bbaa_odBoxOk 11
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_33 :
    b3a_09bbaa_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_34 :
    b3a_09bbaa_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_35 :
    b3a_09bbaa_odBoxOk 11
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_36 :
    b3a_09bbaa_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_37 :
    b3a_09bbaa_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od11_38 :
    b3a_09bbaa_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 11
      48 1 12 1 b3a_09bbaa_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od11_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od12_0 :
    b3a_09bbaa_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_1 :
    b3a_09bbaa_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_2 :
    b3a_09bbaa_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_3 :
    b3a_09bbaa_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_4 :
    b3a_09bbaa_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_5 :
    b3a_09bbaa_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_6 :
    b3a_09bbaa_odBoxOk 12
      ⟨29, 30, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_7 :
    b3a_09bbaa_odBoxOk 12
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_8 :
    b3a_09bbaa_odBoxOk 12
      ⟨31, 32, 2, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_9 :
    b3a_09bbaa_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_10 :
    b3a_09bbaa_odBoxOk 12
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_11 :
    b3a_09bbaa_odBoxOk 12
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_12 :
    b3a_09bbaa_odBoxOk 12
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_13 :
    b3a_09bbaa_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_14 :
    b3a_09bbaa_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_15 :
    b3a_09bbaa_odBoxOk 12
      ⟨19, 20, 1, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_16 :
    b3a_09bbaa_odBoxOk 12
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_17 :
    b3a_09bbaa_odBoxOk 12
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_18 :
    b3a_09bbaa_odBoxOk 12
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_19 :
    b3a_09bbaa_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_20 :
    b3a_09bbaa_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_21 :
    b3a_09bbaa_odBoxOk 12
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_22 :
    b3a_09bbaa_odBoxOk 12
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_23 :
    b3a_09bbaa_odBoxOk 12
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_24 :
    b3a_09bbaa_odBoxOk 12
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_25 :
    b3a_09bbaa_odBoxOk 12
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_26 :
    b3a_09bbaa_odBoxOk 12
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_27 :
    b3a_09bbaa_odBoxOk 12
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_28 :
    b3a_09bbaa_odBoxOk 12
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_29 :
    b3a_09bbaa_odBoxOk 12
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_30 :
    b3a_09bbaa_odBoxOk 12
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_31 :
    b3a_09bbaa_odBoxOk 12
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od12_32 :
    b3a_09bbaa_odBoxOk 12
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 12
      48 1 13 1 b3a_09bbaa_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od12_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od13_0 :
    b3a_09bbaa_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_1 :
    b3a_09bbaa_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_2 :
    b3a_09bbaa_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_3 :
    b3a_09bbaa_odBoxOk 13
      ⟨59, 61, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_4 :
    b3a_09bbaa_odBoxOk 13
      ⟨61, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_5 :
    b3a_09bbaa_odBoxOk 13
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_6 :
    b3a_09bbaa_odBoxOk 13
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_7 :
    b3a_09bbaa_odBoxOk 13
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_8 :
    b3a_09bbaa_odBoxOk 13
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_9 :
    b3a_09bbaa_odBoxOk 13
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_10 :
    b3a_09bbaa_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_11 :
    b3a_09bbaa_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_12 :
    b3a_09bbaa_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_13 :
    b3a_09bbaa_odBoxOk 13
      ⟨79, 83, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_14 :
    b3a_09bbaa_odBoxOk 13
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_15 :
    b3a_09bbaa_odBoxOk 13
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_16 :
    b3a_09bbaa_odBoxOk 13
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_17 :
    b3a_09bbaa_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_18 :
    b3a_09bbaa_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_19 :
    b3a_09bbaa_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_20 :
    b3a_09bbaa_odBoxOk 13
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_21 :
    b3a_09bbaa_odBoxOk 13
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_22 :
    b3a_09bbaa_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_23 :
    b3a_09bbaa_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_24 :
    b3a_09bbaa_odBoxOk 13
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_25 :
    b3a_09bbaa_odBoxOk 13
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_26 :
    b3a_09bbaa_odBoxOk 13
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_27 :
    b3a_09bbaa_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_28 :
    b3a_09bbaa_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_29 :
    b3a_09bbaa_odBoxOk 13
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_30 :
    b3a_09bbaa_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od13_31 :
    b3a_09bbaa_odBoxOk 13
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 13
      48 1 14 1 b3a_09bbaa_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od13_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od14_0 :
    b3a_09bbaa_odBoxOk 14
      ⟨30, 31, 2, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_1 :
    b3a_09bbaa_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_2 :
    b3a_09bbaa_odBoxOk 14
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_3 :
    b3a_09bbaa_odBoxOk 14
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_4 :
    b3a_09bbaa_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_5 :
    b3a_09bbaa_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_6 :
    b3a_09bbaa_odBoxOk 14
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_7 :
    b3a_09bbaa_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_8 :
    b3a_09bbaa_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_9 :
    b3a_09bbaa_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_10 :
    b3a_09bbaa_odBoxOk 14
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_11 :
    b3a_09bbaa_odBoxOk 14
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_12 :
    b3a_09bbaa_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_13 :
    b3a_09bbaa_odBoxOk 14
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_14 :
    b3a_09bbaa_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_15 :
    b3a_09bbaa_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_16 :
    b3a_09bbaa_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_17 :
    b3a_09bbaa_odBoxOk 14
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_18 :
    b3a_09bbaa_odBoxOk 14
      ⟨111, 119, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_19 :
    b3a_09bbaa_odBoxOk 14
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_20 :
    b3a_09bbaa_odBoxOk 14
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_21 :
    b3a_09bbaa_odBoxOk 14
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_22 :
    b3a_09bbaa_odBoxOk 14
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_23 :
    b3a_09bbaa_odBoxOk 14
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_24 :
    b3a_09bbaa_odBoxOk 14
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_25 :
    b3a_09bbaa_odBoxOk 14
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_26 :
    b3a_09bbaa_odBoxOk 14
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od14_27 :
    b3a_09bbaa_odBoxOk 14
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 14
      48 1 15 1 b3a_09bbaa_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od14_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od15_0 :
    b3a_09bbaa_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_1 :
    b3a_09bbaa_odBoxOk 15
      ⟨33, 34, 2, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_2 :
    b3a_09bbaa_odBoxOk 15
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_3 :
    b3a_09bbaa_odBoxOk 15
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_4 :
    b3a_09bbaa_odBoxOk 15
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_5 :
    b3a_09bbaa_odBoxOk 15
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_6 :
    b3a_09bbaa_odBoxOk 15
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_7 :
    b3a_09bbaa_odBoxOk 15
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_8 :
    b3a_09bbaa_odBoxOk 15
      ⟨20, 21, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_9 :
    b3a_09bbaa_odBoxOk 15
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_10 :
    b3a_09bbaa_odBoxOk 15
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_11 :
    b3a_09bbaa_odBoxOk 15
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_12 :
    b3a_09bbaa_odBoxOk 15
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_13 :
    b3a_09bbaa_odBoxOk 15
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_14 :
    b3a_09bbaa_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_15 :
    b3a_09bbaa_odBoxOk 15
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_16 :
    b3a_09bbaa_odBoxOk 15
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_17 :
    b3a_09bbaa_odBoxOk 15
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_18 :
    b3a_09bbaa_odBoxOk 15
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_19 :
    b3a_09bbaa_odBoxOk 15
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_20 :
    b3a_09bbaa_odBoxOk 15
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_21 :
    b3a_09bbaa_odBoxOk 15
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_22 :
    b3a_09bbaa_odBoxOk 15
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_23 :
    b3a_09bbaa_odBoxOk 15
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_24 :
    b3a_09bbaa_odBoxOk 15
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_25 :
    b3a_09bbaa_odBoxOk 15
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od15_26 :
    b3a_09bbaa_odBoxOk 15
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 15
      48 1 16 1 b3a_09bbaa_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od15_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od16_0 :
    b3a_09bbaa_odBoxOk 16
      ⟨34, 35, 2, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_1 :
    b3a_09bbaa_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_2 :
    b3a_09bbaa_odBoxOk 16
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_3 :
    b3a_09bbaa_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_4 :
    b3a_09bbaa_odBoxOk 16
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_5 :
    b3a_09bbaa_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_6 :
    b3a_09bbaa_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_7 :
    b3a_09bbaa_odBoxOk 16
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_8 :
    b3a_09bbaa_odBoxOk 16
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_9 :
    b3a_09bbaa_odBoxOk 16
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_10 :
    b3a_09bbaa_odBoxOk 16
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_11 :
    b3a_09bbaa_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_12 :
    b3a_09bbaa_odBoxOk 16
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_13 :
    b3a_09bbaa_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_14 :
    b3a_09bbaa_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_15 :
    b3a_09bbaa_odBoxOk 16
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_16 :
    b3a_09bbaa_odBoxOk 16
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_17 :
    b3a_09bbaa_odBoxOk 16
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_18 :
    b3a_09bbaa_odBoxOk 16
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_19 :
    b3a_09bbaa_odBoxOk 16
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_20 :
    b3a_09bbaa_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_21 :
    b3a_09bbaa_odBoxOk 16
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_22 :
    b3a_09bbaa_odBoxOk 16
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_23 :
    b3a_09bbaa_odBoxOk 16
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od16_24 :
    b3a_09bbaa_odBoxOk 16
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 16
      48 1 17 1 b3a_09bbaa_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od16_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od17_0 :
    b3a_09bbaa_odBoxOk 17
      ⟨36, 37, 2, 30, 6, 3, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_1 :
    b3a_09bbaa_odBoxOk 17
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_2 :
    b3a_09bbaa_odBoxOk 17
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_3 :
    b3a_09bbaa_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_4 :
    b3a_09bbaa_odBoxOk 17
      ⟨20, 21, 1, 28, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_5 :
    b3a_09bbaa_odBoxOk 17
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_6 :
    b3a_09bbaa_odBoxOk 17
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_7 :
    b3a_09bbaa_odBoxOk 17
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_8 :
    b3a_09bbaa_odBoxOk 17
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_9 :
    b3a_09bbaa_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_10 :
    b3a_09bbaa_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_11 :
    b3a_09bbaa_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_12 :
    b3a_09bbaa_odBoxOk 17
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_13 :
    b3a_09bbaa_odBoxOk 17
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_14 :
    b3a_09bbaa_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_15 :
    b3a_09bbaa_odBoxOk 17
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_16 :
    b3a_09bbaa_odBoxOk 17
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_17 :
    b3a_09bbaa_odBoxOk 17
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_18 :
    b3a_09bbaa_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_19 :
    b3a_09bbaa_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_20 :
    b3a_09bbaa_odBoxOk 17
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_21 :
    b3a_09bbaa_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od17_22 :
    b3a_09bbaa_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 17
      48 1 18 1 b3a_09bbaa_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od17_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
