/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..13]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od9_0 :
    b3a_09bbabb_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_1 :
    b3a_09bbabb_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_2 :
    b3a_09bbabb_odBoxOk 9
      ⟨82, 83, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_3 :
    b3a_09bbabb_odBoxOk 9
      ⟨83, 84, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_4 :
    b3a_09bbabb_odBoxOk 9
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_5 :
    b3a_09bbabb_odBoxOk 9
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_6 :
    b3a_09bbabb_odBoxOk 9
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_7 :
    b3a_09bbabb_odBoxOk 9
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_8 :
    b3a_09bbabb_odBoxOk 9
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_9 :
    b3a_09bbabb_odBoxOk 9
      ⟨89, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_10 :
    b3a_09bbabb_odBoxOk 9
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_11 :
    b3a_09bbabb_odBoxOk 9
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_12 :
    b3a_09bbabb_odBoxOk 9
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_13 :
    b3a_09bbabb_odBoxOk 9
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_14 :
    b3a_09bbabb_odBoxOk 9
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_15 :
    b3a_09bbabb_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_16 :
    b3a_09bbabb_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_17 :
    b3a_09bbabb_odBoxOk 9
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_18 :
    b3a_09bbabb_odBoxOk 9
      ⟨107, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_19 :
    b3a_09bbabb_odBoxOk 9
      ⟨109, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_20 :
    b3a_09bbabb_odBoxOk 9
      ⟨113, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_21 :
    b3a_09bbabb_odBoxOk 9
      ⟨117, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_22 :
    b3a_09bbabb_odBoxOk 9
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_23 :
    b3a_09bbabb_odBoxOk 9
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_24 :
    b3a_09bbabb_odBoxOk 9
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_25 :
    b3a_09bbabb_odBoxOk 9
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_26 :
    b3a_09bbabb_odBoxOk 9
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_27 :
    b3a_09bbabb_odBoxOk 9
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_28 :
    b3a_09bbabb_odBoxOk 9
      ⟨145, 149, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_29 :
    b3a_09bbabb_odBoxOk 9
      ⟨149, 153, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_30 :
    b3a_09bbabb_odBoxOk 9
      ⟨153, 161, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_31 :
    b3a_09bbabb_odBoxOk 9
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_32 :
    b3a_09bbabb_odBoxOk 9
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_33 :
    b3a_09bbabb_odBoxOk 9
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_34 :
    b3a_09bbabb_odBoxOk 9
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_35 :
    b3a_09bbabb_odBoxOk 9
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_36 :
    b3a_09bbabb_odBoxOk 9
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_37 :
    b3a_09bbabb_odBoxOk 9
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_38 :
    b3a_09bbabb_odBoxOk 9
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_39 :
    b3a_09bbabb_odBoxOk 9
      ⟨225, 233, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_40 :
    b3a_09bbabb_odBoxOk 9
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_41 :
    b3a_09bbabb_odBoxOk 9
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_42 :
    b3a_09bbabb_odBoxOk 9
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_43 :
    b3a_09bbabb_odBoxOk 9
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_44 :
    b3a_09bbabb_odBoxOk 9
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_45 :
    b3a_09bbabb_odBoxOk 9
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_46 :
    b3a_09bbabb_odBoxOk 9
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_47 :
    b3a_09bbabb_odBoxOk 9
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_48 :
    b3a_09bbabb_odBoxOk 9
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od9_49 :
    b3a_09bbabb_odBoxOk 9
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 9
      48 1 10 1 b3a_09bbabb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od9_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od10_0 :
    b3a_09bbabb_odBoxOk 10
      ⟨44, 45, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_1 :
    b3a_09bbabb_odBoxOk 10
      ⟨45, 46, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_2 :
    b3a_09bbabb_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_3 :
    b3a_09bbabb_odBoxOk 10
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_4 :
    b3a_09bbabb_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_5 :
    b3a_09bbabb_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_6 :
    b3a_09bbabb_odBoxOk 10
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_7 :
    b3a_09bbabb_odBoxOk 10
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_8 :
    b3a_09bbabb_odBoxOk 10
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_9 :
    b3a_09bbabb_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_10 :
    b3a_09bbabb_odBoxOk 10
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_11 :
    b3a_09bbabb_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_12 :
    b3a_09bbabb_odBoxOk 10
      ⟨111, 115, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_13 :
    b3a_09bbabb_odBoxOk 10
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_14 :
    b3a_09bbabb_odBoxOk 10
      ⟨119, 123, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_15 :
    b3a_09bbabb_odBoxOk 10
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_16 :
    b3a_09bbabb_odBoxOk 10
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_17 :
    b3a_09bbabb_odBoxOk 10
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_18 :
    b3a_09bbabb_odBoxOk 10
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_19 :
    b3a_09bbabb_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_20 :
    b3a_09bbabb_odBoxOk 10
      ⟨143, 151, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_21 :
    b3a_09bbabb_odBoxOk 10
      ⟨151, 159, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_22 :
    b3a_09bbabb_odBoxOk 10
      ⟨159, 167, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_23 :
    b3a_09bbabb_odBoxOk 10
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_24 :
    b3a_09bbabb_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_25 :
    b3a_09bbabb_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_26 :
    b3a_09bbabb_odBoxOk 10
      ⟨191, 199, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_27 :
    b3a_09bbabb_odBoxOk 10
      ⟨199, 207, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_28 :
    b3a_09bbabb_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_29 :
    b3a_09bbabb_odBoxOk 10
      ⟨215, 231, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_30 :
    b3a_09bbabb_odBoxOk 10
      ⟨231, 247, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_31 :
    b3a_09bbabb_odBoxOk 10
      ⟨247, 263, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_32 :
    b3a_09bbabb_odBoxOk 10
      ⟨263, 279, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_33 :
    b3a_09bbabb_odBoxOk 10
      ⟨279, 295, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_34 :
    b3a_09bbabb_odBoxOk 10
      ⟨295, 311, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_35 :
    b3a_09bbabb_odBoxOk 10
      ⟨311, 327, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_36 :
    b3a_09bbabb_odBoxOk 10
      ⟨327, 343, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_37 :
    b3a_09bbabb_odBoxOk 10
      ⟨343, 375, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od10_38 :
    b3a_09bbabb_odBoxOk 10
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 10
      48 1 11 1 b3a_09bbabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od10_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od11_0 :
    b3a_09bbabb_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_1 :
    b3a_09bbabb_odBoxOk 11
      ⟨49, 50, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_2 :
    b3a_09bbabb_odBoxOk 11
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_3 :
    b3a_09bbabb_odBoxOk 11
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_4 :
    b3a_09bbabb_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_5 :
    b3a_09bbabb_odBoxOk 11
      ⟨53, 54, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_6 :
    b3a_09bbabb_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_7 :
    b3a_09bbabb_odBoxOk 11
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_8 :
    b3a_09bbabb_odBoxOk 11
      ⟨28, 29, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_9 :
    b3a_09bbabb_odBoxOk 11
      ⟨29, 30, 2, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_10 :
    b3a_09bbabb_odBoxOk 11
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_11 :
    b3a_09bbabb_odBoxOk 11
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_12 :
    b3a_09bbabb_odBoxOk 11
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_13 :
    b3a_09bbabb_odBoxOk 11
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_14 :
    b3a_09bbabb_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_15 :
    b3a_09bbabb_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_16 :
    b3a_09bbabb_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_17 :
    b3a_09bbabb_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_18 :
    b3a_09bbabb_odBoxOk 11
      ⟨38, 39, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_19 :
    b3a_09bbabb_odBoxOk 11
      ⟨39, 41, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_20 :
    b3a_09bbabb_odBoxOk 11
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_21 :
    b3a_09bbabb_odBoxOk 11
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_22 :
    b3a_09bbabb_odBoxOk 11
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_23 :
    b3a_09bbabb_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_24 :
    b3a_09bbabb_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_25 :
    b3a_09bbabb_odBoxOk 11
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_26 :
    b3a_09bbabb_odBoxOk 11
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_27 :
    b3a_09bbabb_odBoxOk 11
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_28 :
    b3a_09bbabb_odBoxOk 11
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_29 :
    b3a_09bbabb_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_30 :
    b3a_09bbabb_odBoxOk 11
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_31 :
    b3a_09bbabb_odBoxOk 11
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_32 :
    b3a_09bbabb_odBoxOk 11
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_33 :
    b3a_09bbabb_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_34 :
    b3a_09bbabb_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_35 :
    b3a_09bbabb_odBoxOk 11
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_36 :
    b3a_09bbabb_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_37 :
    b3a_09bbabb_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od11_38 :
    b3a_09bbabb_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 11
      48 1 12 1 b3a_09bbabb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od11_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od12_0 :
    b3a_09bbabb_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_1 :
    b3a_09bbabb_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_2 :
    b3a_09bbabb_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_3 :
    b3a_09bbabb_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_4 :
    b3a_09bbabb_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_5 :
    b3a_09bbabb_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_6 :
    b3a_09bbabb_odBoxOk 12
      ⟨29, 30, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_7 :
    b3a_09bbabb_odBoxOk 12
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_8 :
    b3a_09bbabb_odBoxOk 12
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_9 :
    b3a_09bbabb_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_10 :
    b3a_09bbabb_odBoxOk 12
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_11 :
    b3a_09bbabb_odBoxOk 12
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_12 :
    b3a_09bbabb_odBoxOk 12
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_13 :
    b3a_09bbabb_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_14 :
    b3a_09bbabb_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_15 :
    b3a_09bbabb_odBoxOk 12
      ⟨19, 20, 1, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_16 :
    b3a_09bbabb_odBoxOk 12
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_17 :
    b3a_09bbabb_odBoxOk 12
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_18 :
    b3a_09bbabb_odBoxOk 12
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_19 :
    b3a_09bbabb_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_20 :
    b3a_09bbabb_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_21 :
    b3a_09bbabb_odBoxOk 12
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_22 :
    b3a_09bbabb_odBoxOk 12
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_23 :
    b3a_09bbabb_odBoxOk 12
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_24 :
    b3a_09bbabb_odBoxOk 12
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_25 :
    b3a_09bbabb_odBoxOk 12
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_26 :
    b3a_09bbabb_odBoxOk 12
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_27 :
    b3a_09bbabb_odBoxOk 12
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_28 :
    b3a_09bbabb_odBoxOk 12
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_29 :
    b3a_09bbabb_odBoxOk 12
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_30 :
    b3a_09bbabb_odBoxOk 12
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_31 :
    b3a_09bbabb_odBoxOk 12
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od12_32 :
    b3a_09bbabb_odBoxOk 12
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 12
      48 1 13 1 b3a_09bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od12_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od13_0 :
    b3a_09bbabb_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_1 :
    b3a_09bbabb_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_2 :
    b3a_09bbabb_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_3 :
    b3a_09bbabb_odBoxOk 13
      ⟨59, 61, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_4 :
    b3a_09bbabb_odBoxOk 13
      ⟨61, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_5 :
    b3a_09bbabb_odBoxOk 13
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_6 :
    b3a_09bbabb_odBoxOk 13
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_7 :
    b3a_09bbabb_odBoxOk 13
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_8 :
    b3a_09bbabb_odBoxOk 13
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_9 :
    b3a_09bbabb_odBoxOk 13
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_10 :
    b3a_09bbabb_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_11 :
    b3a_09bbabb_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_12 :
    b3a_09bbabb_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_13 :
    b3a_09bbabb_odBoxOk 13
      ⟨79, 83, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_14 :
    b3a_09bbabb_odBoxOk 13
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_15 :
    b3a_09bbabb_odBoxOk 13
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_16 :
    b3a_09bbabb_odBoxOk 13
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_17 :
    b3a_09bbabb_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_18 :
    b3a_09bbabb_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_19 :
    b3a_09bbabb_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_20 :
    b3a_09bbabb_odBoxOk 13
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_21 :
    b3a_09bbabb_odBoxOk 13
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_22 :
    b3a_09bbabb_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_23 :
    b3a_09bbabb_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_24 :
    b3a_09bbabb_odBoxOk 13
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_25 :
    b3a_09bbabb_odBoxOk 13
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_26 :
    b3a_09bbabb_odBoxOk 13
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_27 :
    b3a_09bbabb_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_28 :
    b3a_09bbabb_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_29 :
    b3a_09bbabb_odBoxOk 13
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_30 :
    b3a_09bbabb_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od13_31 :
    b3a_09bbabb_odBoxOk 13
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 13
      48 1 14 1 b3a_09bbabb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od13_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
