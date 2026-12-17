/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaaCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.5177]x[1.2585,1.25925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..9]` for `b3a_09bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbaa_od8_0 :
    b3a_09bbaa_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_1 :
    b3a_09bbaa_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_2 :
    b3a_09bbaa_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_3 :
    b3a_09bbaa_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_4 :
    b3a_09bbaa_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_5 :
    b3a_09bbaa_odBoxOk 8
      ⟨153, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_6 :
    b3a_09bbaa_odBoxOk 8
      ⟨155, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_7 :
    b3a_09bbaa_odBoxOk 8
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_8 :
    b3a_09bbaa_odBoxOk 8
      ⟨159, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_9 :
    b3a_09bbaa_odBoxOk 8
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_10 :
    b3a_09bbaa_odBoxOk 8
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_11 :
    b3a_09bbaa_odBoxOk 8
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_12 :
    b3a_09bbaa_odBoxOk 8
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_13 :
    b3a_09bbaa_odBoxOk 8
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_14 :
    b3a_09bbaa_odBoxOk 8
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_15 :
    b3a_09bbaa_odBoxOk 8
      ⟨173, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_16 :
    b3a_09bbaa_odBoxOk 8
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_17 :
    b3a_09bbaa_odBoxOk 8
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_18 :
    b3a_09bbaa_odBoxOk 8
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_19 :
    b3a_09bbaa_odBoxOk 8
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_20 :
    b3a_09bbaa_odBoxOk 8
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_21 :
    b3a_09bbaa_odBoxOk 8
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_22 :
    b3a_09bbaa_odBoxOk 8
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_23 :
    b3a_09bbaa_odBoxOk 8
      ⟨205, 213, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_24 :
    b3a_09bbaa_odBoxOk 8
      ⟨213, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_25 :
    b3a_09bbaa_odBoxOk 8
      ⟨221, 229, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_26 :
    b3a_09bbaa_odBoxOk 8
      ⟨229, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_27 :
    b3a_09bbaa_odBoxOk 8
      ⟨237, 245, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_28 :
    b3a_09bbaa_odBoxOk 8
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_29 :
    b3a_09bbaa_odBoxOk 8
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_30 :
    b3a_09bbaa_odBoxOk 8
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_31 :
    b3a_09bbaa_odBoxOk 8
      ⟨269, 277, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_32 :
    b3a_09bbaa_odBoxOk 8
      ⟨277, 293, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_33 :
    b3a_09bbaa_odBoxOk 8
      ⟨293, 309, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_34 :
    b3a_09bbaa_odBoxOk 8
      ⟨309, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_35 :
    b3a_09bbaa_odBoxOk 8
      ⟨325, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_36 :
    b3a_09bbaa_odBoxOk 8
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_37 :
    b3a_09bbaa_odBoxOk 8
      ⟨357, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_38 :
    b3a_09bbaa_odBoxOk 8
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_39 :
    b3a_09bbaa_odBoxOk 8
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_40 :
    b3a_09bbaa_odBoxOk 8
      ⟨405, 437, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_41 :
    b3a_09bbaa_odBoxOk 8
      ⟨437, 469, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_42 :
    b3a_09bbaa_odBoxOk 8
      ⟨469, 501, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_43 :
    b3a_09bbaa_odBoxOk 8
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_44 :
    b3a_09bbaa_odBoxOk 8
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_45 :
    b3a_09bbaa_odBoxOk 8
      ⟨565, 597, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_46 :
    b3a_09bbaa_odBoxOk 8
      ⟨597, 629, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_47 :
    b3a_09bbaa_odBoxOk 8
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_48 :
    b3a_09bbaa_odBoxOk 8
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_49 :
    b3a_09bbaa_odBoxOk 8
      ⟨693, 757, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od8_50 :
    b3a_09bbaa_odBoxOk 8
      ⟨757, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 8
      48 1 9 1 b3a_09bbaa_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od8_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbaa_od9_0 :
    b3a_09bbaa_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_1 :
    b3a_09bbaa_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_2 :
    b3a_09bbaa_odBoxOk 9
      ⟨82, 83, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_3 :
    b3a_09bbaa_odBoxOk 9
      ⟨83, 84, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_4 :
    b3a_09bbaa_odBoxOk 9
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_5 :
    b3a_09bbaa_odBoxOk 9
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_6 :
    b3a_09bbaa_odBoxOk 9
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_7 :
    b3a_09bbaa_odBoxOk 9
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_8 :
    b3a_09bbaa_odBoxOk 9
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_9 :
    b3a_09bbaa_odBoxOk 9
      ⟨89, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_10 :
    b3a_09bbaa_odBoxOk 9
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_11 :
    b3a_09bbaa_odBoxOk 9
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_12 :
    b3a_09bbaa_odBoxOk 9
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_13 :
    b3a_09bbaa_odBoxOk 9
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_14 :
    b3a_09bbaa_odBoxOk 9
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_15 :
    b3a_09bbaa_odBoxOk 9
      ⟨101, 103, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_16 :
    b3a_09bbaa_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_17 :
    b3a_09bbaa_odBoxOk 9
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_18 :
    b3a_09bbaa_odBoxOk 9
      ⟨107, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_19 :
    b3a_09bbaa_odBoxOk 9
      ⟨109, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_20 :
    b3a_09bbaa_odBoxOk 9
      ⟨113, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_21 :
    b3a_09bbaa_odBoxOk 9
      ⟨117, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_22 :
    b3a_09bbaa_odBoxOk 9
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_23 :
    b3a_09bbaa_odBoxOk 9
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_24 :
    b3a_09bbaa_odBoxOk 9
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_25 :
    b3a_09bbaa_odBoxOk 9
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_26 :
    b3a_09bbaa_odBoxOk 9
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_27 :
    b3a_09bbaa_odBoxOk 9
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_28 :
    b3a_09bbaa_odBoxOk 9
      ⟨145, 149, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_29 :
    b3a_09bbaa_odBoxOk 9
      ⟨149, 153, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_30 :
    b3a_09bbaa_odBoxOk 9
      ⟨153, 161, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_31 :
    b3a_09bbaa_odBoxOk 9
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_32 :
    b3a_09bbaa_odBoxOk 9
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_33 :
    b3a_09bbaa_odBoxOk 9
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_34 :
    b3a_09bbaa_odBoxOk 9
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_35 :
    b3a_09bbaa_odBoxOk 9
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_36 :
    b3a_09bbaa_odBoxOk 9
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_37 :
    b3a_09bbaa_odBoxOk 9
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_38 :
    b3a_09bbaa_odBoxOk 9
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_39 :
    b3a_09bbaa_odBoxOk 9
      ⟨225, 233, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_40 :
    b3a_09bbaa_odBoxOk 9
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_41 :
    b3a_09bbaa_odBoxOk 9
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_42 :
    b3a_09bbaa_odBoxOk 9
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_43 :
    b3a_09bbaa_odBoxOk 9
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_44 :
    b3a_09bbaa_odBoxOk 9
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_45 :
    b3a_09bbaa_odBoxOk 9
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_46 :
    b3a_09bbaa_odBoxOk 9
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_47 :
    b3a_09bbaa_odBoxOk 9
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_48 :
    b3a_09bbaa_odBoxOk 9
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaa_od9_49 :
    b3a_09bbaa_odBoxOk 9
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbaa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaa_pPos b3a_09bbaa_pNeg b3a_09bbaa_pPosCol b3a_09bbaa_pNegCol
      10340 10354 25170 25185 20000 9
      48 1 10 1 b3a_09bbaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaa_od9_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
