/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A00aCore

/-!
# Mixed Odd Chunk 9 for `[0.512,0.5135]x[1.2,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m7a_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_00a_od9_0 :
    m7a_00a_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_1 :
    m7a_00a_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_2 :
    m7a_00a_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_3 :
    m7a_00a_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_4 :
    m7a_00a_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_5 :
    m7a_00a_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_6 :
    m7a_00a_odBoxOk 9
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_7 :
    m7a_00a_odBoxOk 9
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_8 :
    m7a_00a_odBoxOk 9
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_9 :
    m7a_00a_odBoxOk 9
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_10 :
    m7a_00a_odBoxOk 9
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_11 :
    m7a_00a_odBoxOk 9
      ⟨173, 175, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_12 :
    m7a_00a_odBoxOk 9
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_13 :
    m7a_00a_odBoxOk 9
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_14 :
    m7a_00a_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_15 :
    m7a_00a_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_16 :
    m7a_00a_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_17 :
    m7a_00a_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_18 :
    m7a_00a_odBoxOk 9
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_19 :
    m7a_00a_odBoxOk 9
      ⟨189, 193, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_20 :
    m7a_00a_odBoxOk 9
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_21 :
    m7a_00a_odBoxOk 9
      ⟨197, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_22 :
    m7a_00a_odBoxOk 9
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_23 :
    m7a_00a_odBoxOk 9
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_24 :
    m7a_00a_odBoxOk 9
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_25 :
    m7a_00a_odBoxOk 9
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_26 :
    m7a_00a_odBoxOk 9
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_27 :
    m7a_00a_odBoxOk 9
      ⟨221, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_28 :
    m7a_00a_odBoxOk 9
      ⟨225, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_29 :
    m7a_00a_odBoxOk 9
      ⟨229, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_30 :
    m7a_00a_odBoxOk 9
      ⟨237, 245, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_31 :
    m7a_00a_odBoxOk 9
      ⟨245, 253, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_32 :
    m7a_00a_odBoxOk 9
      ⟨253, 261, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_33 :
    m7a_00a_odBoxOk 9
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_34 :
    m7a_00a_odBoxOk 9
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_35 :
    m7a_00a_odBoxOk 9
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_36 :
    m7a_00a_odBoxOk 9
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_37 :
    m7a_00a_odBoxOk 9
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_38 :
    m7a_00a_odBoxOk 9
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_39 :
    m7a_00a_odBoxOk 9
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_40 :
    m7a_00a_odBoxOk 9
      ⟨317, 333, 16, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_41 :
    m7a_00a_odBoxOk 9
      ⟨333, 349, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_42 :
    m7a_00a_odBoxOk 9
      ⟨349, 365, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_43 :
    m7a_00a_odBoxOk 9
      ⟨365, 381, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_44 :
    m7a_00a_odBoxOk 9
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_45 :
    m7a_00a_odBoxOk 9
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_46 :
    m7a_00a_odBoxOk 9
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_47 :
    m7a_00a_odBoxOk 9
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_48 :
    m7a_00a_odBoxOk 9
      ⟨445, 461, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_49 :
    m7a_00a_odBoxOk 9
      ⟨461, 477, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_50 :
    m7a_00a_odBoxOk 9
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_51 :
    m7a_00a_odBoxOk 9
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_52 :
    m7a_00a_odBoxOk 9
      ⟨509, 541, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_53 :
    m7a_00a_odBoxOk 9
      ⟨541, 573, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_54 :
    m7a_00a_odBoxOk 9
      ⟨573, 605, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_55 :
    m7a_00a_odBoxOk 9
      ⟨605, 637, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_56 :
    m7a_00a_odBoxOk 9
      ⟨637, 669, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_57 :
    m7a_00a_odBoxOk 9
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_58 :
    m7a_00a_odBoxOk 9
      ⟨701, 733, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od9_59 :
    m7a_00a_odBoxOk 9
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_00a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_00a_pPos m7a_00a_pNeg m7a_00a_pPosCol m7a_00a_pNegCol
      1024 1027 2400 2405 2000 9
      48 1 10 1 m7a_00a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od9_59 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_00a_od10_0 :
    m7a_00a_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_1 :
    m7a_00a_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_2 :
    m7a_00a_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_3 :
    m7a_00a_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_4 :
    m7a_00a_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_5 :
    m7a_00a_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_6 :
    m7a_00a_odBoxOk 10
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_7 :
    m7a_00a_odBoxOk 10
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_8 :
    m7a_00a_odBoxOk 10
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_9 :
    m7a_00a_odBoxOk 10
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_10 :
    m7a_00a_odBoxOk 10
      ⟨49, 50, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_11 :
    m7a_00a_odBoxOk 10
      ⟨50, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_12 :
    m7a_00a_odBoxOk 10
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_13 :
    m7a_00a_odBoxOk 10
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_14 :
    m7a_00a_odBoxOk 10
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_15 :
    m7a_00a_odBoxOk 10
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_16 :
    m7a_00a_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_17 :
    m7a_00a_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_18 :
    m7a_00a_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_19 :
    m7a_00a_odBoxOk 10
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_20 :
    m7a_00a_odBoxOk 10
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_21 :
    m7a_00a_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_22 :
    m7a_00a_odBoxOk 10
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_23 :
    m7a_00a_odBoxOk 10
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_24 :
    m7a_00a_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_25 :
    m7a_00a_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_26 :
    m7a_00a_odBoxOk 10
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_27 :
    m7a_00a_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_28 :
    m7a_00a_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_29 :
    m7a_00a_odBoxOk 10
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_30 :
    m7a_00a_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_31 :
    m7a_00a_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_32 :
    m7a_00a_odBoxOk 10
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_33 :
    m7a_00a_odBoxOk 10
      ⟨85, 89, 4, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_34 :
    m7a_00a_odBoxOk 10
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_35 :
    m7a_00a_odBoxOk 10
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_36 :
    m7a_00a_odBoxOk 10
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_37 :
    m7a_00a_odBoxOk 10
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_38 :
    m7a_00a_odBoxOk 10
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_39 :
    m7a_00a_odBoxOk 10
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_40 :
    m7a_00a_odBoxOk 10
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_41 :
    m7a_00a_odBoxOk 10
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_42 :
    m7a_00a_odBoxOk 10
      ⟨121, 129, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_43 :
    m7a_00a_odBoxOk 10
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_44 :
    m7a_00a_odBoxOk 10
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_45 :
    m7a_00a_odBoxOk 10
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_46 :
    m7a_00a_odBoxOk 10
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_47 :
    m7a_00a_odBoxOk 10
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_48 :
    m7a_00a_odBoxOk 10
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_49 :
    m7a_00a_odBoxOk 10
      ⟨354, 369, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od10_50 :
    m7a_00a_odBoxOk 10
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_00a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_00a_pPos m7a_00a_pNeg m7a_00a_pPosCol m7a_00a_pNegCol
      1024 1027 2400 2405 2000 10
      48 1 11 1 m7a_00a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_00a_od10_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
