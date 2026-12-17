/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aabbCore

/-!
# Mixed Odd Chunk 9 for `[0.517744,0.517787]x[1.3997,1.3998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b6r5b_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5b_01aabb_od9_0 :
    b6r5b_01aabb_odBoxOk 9
      ⟨80, 81, 8, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_1 :
    b6r5b_01aabb_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_2 :
    b6r5b_01aabb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_3 :
    b6r5b_01aabb_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_4 :
    b6r5b_01aabb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_5 :
    b6r5b_01aabb_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_6 :
    b6r5b_01aabb_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_7 :
    b6r5b_01aabb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_8 :
    b6r5b_01aabb_odBoxOk 9
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_9 :
    b6r5b_01aabb_odBoxOk 9
      ⟨339, 340, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_10 :
    b6r5b_01aabb_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_11 :
    b6r5b_01aabb_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_12 :
    b6r5b_01aabb_odBoxOk 9
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_13 :
    b6r5b_01aabb_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_14 :
    b6r5b_01aabb_odBoxOk 9
      ⟨172, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_15 :
    b6r5b_01aabb_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_16 :
    b6r5b_01aabb_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_17 :
    b6r5b_01aabb_odBoxOk 9
      ⟨175, 177, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_18 :
    b6r5b_01aabb_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_19 :
    b6r5b_01aabb_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_20 :
    b6r5b_01aabb_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_21 :
    b6r5b_01aabb_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_22 :
    b6r5b_01aabb_odBoxOk 9
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_23 :
    b6r5b_01aabb_odBoxOk 9
      ⟨189, 193, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_24 :
    b6r5b_01aabb_odBoxOk 9
      ⟨193, 197, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_25 :
    b6r5b_01aabb_odBoxOk 9
      ⟨197, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_26 :
    b6r5b_01aabb_odBoxOk 9
      ⟨201, 205, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_27 :
    b6r5b_01aabb_odBoxOk 9
      ⟨205, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_28 :
    b6r5b_01aabb_odBoxOk 9
      ⟨209, 213, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_29 :
    b6r5b_01aabb_odBoxOk 9
      ⟨213, 221, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_30 :
    b6r5b_01aabb_odBoxOk 9
      ⟨221, 229, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_31 :
    b6r5b_01aabb_odBoxOk 9
      ⟨229, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_32 :
    b6r5b_01aabb_odBoxOk 9
      ⟨237, 245, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_33 :
    b6r5b_01aabb_odBoxOk 9
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_34 :
    b6r5b_01aabb_odBoxOk 9
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_35 :
    b6r5b_01aabb_odBoxOk 9
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_36 :
    b6r5b_01aabb_odBoxOk 9
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_37 :
    b6r5b_01aabb_odBoxOk 9
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_38 :
    b6r5b_01aabb_odBoxOk 9
      ⟨285, 293, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_39 :
    b6r5b_01aabb_odBoxOk 9
      ⟨293, 301, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_40 :
    b6r5b_01aabb_odBoxOk 9
      ⟨301, 309, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_41 :
    b6r5b_01aabb_odBoxOk 9
      ⟨309, 317, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_42 :
    b6r5b_01aabb_odBoxOk 9
      ⟨317, 333, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_43 :
    b6r5b_01aabb_odBoxOk 9
      ⟨333, 349, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_44 :
    b6r5b_01aabb_odBoxOk 9
      ⟨349, 365, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_45 :
    b6r5b_01aabb_odBoxOk 9
      ⟨365, 381, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_46 :
    b6r5b_01aabb_odBoxOk 9
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_47 :
    b6r5b_01aabb_odBoxOk 9
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_48 :
    b6r5b_01aabb_odBoxOk 9
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_49 :
    b6r5b_01aabb_odBoxOk 9
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_50 :
    b6r5b_01aabb_odBoxOk 9
      ⟨445, 461, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_51 :
    b6r5b_01aabb_odBoxOk 9
      ⟨461, 477, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_52 :
    b6r5b_01aabb_odBoxOk 9
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_53 :
    b6r5b_01aabb_odBoxOk 9
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_54 :
    b6r5b_01aabb_odBoxOk 9
      ⟨509, 525, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_55 :
    b6r5b_01aabb_odBoxOk 9
      ⟨525, 557, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_56 :
    b6r5b_01aabb_odBoxOk 9
      ⟨557, 589, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_57 :
    b6r5b_01aabb_odBoxOk 9
      ⟨589, 621, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_58 :
    b6r5b_01aabb_odBoxOk 9
      ⟨621, 653, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_59 :
    b6r5b_01aabb_odBoxOk 9
      ⟨653, 685, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_60 :
    b6r5b_01aabb_odBoxOk 9
      ⟨685, 717, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od9_61 :
    b6r5b_01aabb_odBoxOk 9
      ⟨717, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b6r5b_01aabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 9
      48 1 10 1 b6r5b_01aabb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od9_61 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5b_01aabb_od10_0 :
    b6r5b_01aabb_odBoxOk 10
      ⟨44, 45, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_1 :
    b6r5b_01aabb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_2 :
    b6r5b_01aabb_odBoxOk 10
      ⟨91, 92, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_3 :
    b6r5b_01aabb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_4 :
    b6r5b_01aabb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_5 :
    b6r5b_01aabb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_6 :
    b6r5b_01aabb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_7 :
    b6r5b_01aabb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_8 :
    b6r5b_01aabb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_9 :
    b6r5b_01aabb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_10 :
    b6r5b_01aabb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_11 :
    b6r5b_01aabb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_12 :
    b6r5b_01aabb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_13 :
    b6r5b_01aabb_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_14 :
    b6r5b_01aabb_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_15 :
    b6r5b_01aabb_odBoxOk 10
      ⟨104, 105, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_16 :
    b6r5b_01aabb_odBoxOk 10
      ⟨105, 107, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_17 :
    b6r5b_01aabb_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_18 :
    b6r5b_01aabb_odBoxOk 10
      ⟨109, 111, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_19 :
    b6r5b_01aabb_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_20 :
    b6r5b_01aabb_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_21 :
    b6r5b_01aabb_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_22 :
    b6r5b_01aabb_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_23 :
    b6r5b_01aabb_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_24 :
    b6r5b_01aabb_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_25 :
    b6r5b_01aabb_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_26 :
    b6r5b_01aabb_odBoxOk 10
      ⟨125, 129, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_27 :
    b6r5b_01aabb_odBoxOk 10
      ⟨129, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_28 :
    b6r5b_01aabb_odBoxOk 10
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_29 :
    b6r5b_01aabb_odBoxOk 10
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_30 :
    b6r5b_01aabb_odBoxOk 10
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_31 :
    b6r5b_01aabb_odBoxOk 10
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_32 :
    b6r5b_01aabb_odBoxOk 10
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_33 :
    b6r5b_01aabb_odBoxOk 10
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_34 :
    b6r5b_01aabb_odBoxOk 10
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_35 :
    b6r5b_01aabb_odBoxOk 10
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_36 :
    b6r5b_01aabb_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_37 :
    b6r5b_01aabb_odBoxOk 10
      ⟨169, 177, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_38 :
    b6r5b_01aabb_odBoxOk 10
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_39 :
    b6r5b_01aabb_odBoxOk 10
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_40 :
    b6r5b_01aabb_odBoxOk 10
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_41 :
    b6r5b_01aabb_odBoxOk 10
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_42 :
    b6r5b_01aabb_odBoxOk 10
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_43 :
    b6r5b_01aabb_odBoxOk 10
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_44 :
    b6r5b_01aabb_odBoxOk 10
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_45 :
    b6r5b_01aabb_odBoxOk 10
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_46 :
    b6r5b_01aabb_odBoxOk 10
      ⟨241, 249, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_47 :
    b6r5b_01aabb_odBoxOk 10
      ⟨249, 257, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_48 :
    b6r5b_01aabb_odBoxOk 10
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_49 :
    b6r5b_01aabb_odBoxOk 10
      ⟨265, 281, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_50 :
    b6r5b_01aabb_odBoxOk 10
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_51 :
    b6r5b_01aabb_odBoxOk 10
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_52 :
    b6r5b_01aabb_odBoxOk 10
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_53 :
    b6r5b_01aabb_odBoxOk 10
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_54 :
    b6r5b_01aabb_odBoxOk 10
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od10_55 :
    b6r5b_01aabb_odBoxOk 10
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r5b_01aabb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 10
      48 1 11 1 b6r5b_01aabb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od10_55 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
