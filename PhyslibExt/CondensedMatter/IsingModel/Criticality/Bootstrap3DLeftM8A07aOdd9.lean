/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A07aCore

/-!
# Mixed Odd Chunk 9 for `[0.515,0.516]x[1.235,1.2375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m8a_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_07a_od9_0 :
    m8a_07a_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_1 :
    m8a_07a_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_2 :
    m8a_07a_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_3 :
    m8a_07a_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_4 :
    m8a_07a_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_5 :
    m8a_07a_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_6 :
    m8a_07a_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_7 :
    m8a_07a_odBoxOk 9
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_8 :
    m8a_07a_odBoxOk 9
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_9 :
    m8a_07a_odBoxOk 9
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_10 :
    m8a_07a_odBoxOk 9
      ⟨171, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_11 :
    m8a_07a_odBoxOk 9
      ⟨173, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_12 :
    m8a_07a_odBoxOk 9
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_13 :
    m8a_07a_odBoxOk 9
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_14 :
    m8a_07a_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_15 :
    m8a_07a_odBoxOk 9
      ⟨181, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_16 :
    m8a_07a_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_17 :
    m8a_07a_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_18 :
    m8a_07a_odBoxOk 9
      ⟨187, 189, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_19 :
    m8a_07a_odBoxOk 9
      ⟨189, 193, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_20 :
    m8a_07a_odBoxOk 9
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_21 :
    m8a_07a_odBoxOk 9
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_22 :
    m8a_07a_odBoxOk 9
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_23 :
    m8a_07a_odBoxOk 9
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_24 :
    m8a_07a_odBoxOk 9
      ⟨209, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_25 :
    m8a_07a_odBoxOk 9
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_26 :
    m8a_07a_odBoxOk 9
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_27 :
    m8a_07a_odBoxOk 9
      ⟨221, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_28 :
    m8a_07a_odBoxOk 9
      ⟨225, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_29 :
    m8a_07a_odBoxOk 9
      ⟨229, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_30 :
    m8a_07a_odBoxOk 9
      ⟨233, 237, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_31 :
    m8a_07a_odBoxOk 9
      ⟨237, 245, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_32 :
    m8a_07a_odBoxOk 9
      ⟨245, 253, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_33 :
    m8a_07a_odBoxOk 9
      ⟨253, 261, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_34 :
    m8a_07a_odBoxOk 9
      ⟨261, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_35 :
    m8a_07a_odBoxOk 9
      ⟨269, 277, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_36 :
    m8a_07a_odBoxOk 9
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_37 :
    m8a_07a_odBoxOk 9
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_38 :
    m8a_07a_odBoxOk 9
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_39 :
    m8a_07a_odBoxOk 9
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_40 :
    m8a_07a_odBoxOk 9
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_41 :
    m8a_07a_odBoxOk 9
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_42 :
    m8a_07a_odBoxOk 9
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_43 :
    m8a_07a_odBoxOk 9
      ⟨333, 341, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_44 :
    m8a_07a_odBoxOk 9
      ⟨341, 349, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_45 :
    m8a_07a_odBoxOk 9
      ⟨349, 365, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_46 :
    m8a_07a_odBoxOk 9
      ⟨365, 381, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_47 :
    m8a_07a_odBoxOk 9
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_48 :
    m8a_07a_odBoxOk 9
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_49 :
    m8a_07a_odBoxOk 9
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_50 :
    m8a_07a_odBoxOk 9
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_51 :
    m8a_07a_odBoxOk 9
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_52 :
    m8a_07a_odBoxOk 9
      ⟨461, 477, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_53 :
    m8a_07a_odBoxOk 9
      ⟨477, 493, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_54 :
    m8a_07a_odBoxOk 9
      ⟨493, 509, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_55 :
    m8a_07a_odBoxOk 9
      ⟨509, 525, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_56 :
    m8a_07a_odBoxOk 9
      ⟨525, 541, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_57 :
    m8a_07a_odBoxOk 9
      ⟨541, 557, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_58 :
    m8a_07a_odBoxOk 9
      ⟨557, 573, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_59 :
    m8a_07a_odBoxOk 9
      ⟨573, 605, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_60 :
    m8a_07a_odBoxOk 9
      ⟨605, 637, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_61 :
    m8a_07a_odBoxOk 9
      ⟨637, 669, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_62 :
    m8a_07a_odBoxOk 9
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_63 :
    m8a_07a_odBoxOk 9
      ⟨701, 733, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od9_64 :
    m8a_07a_odBoxOk 9
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8a_07a_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_07a_pPos m8a_07a_pNeg m8a_07a_pPosCol m8a_07a_pNegCol
      1030 1032 2470 2475 2000 9
      48 1 10 1 m8a_07a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8a_07a_od10_0 :
    m8a_07a_odBoxOk 10
      ⟨44, 45, 4, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_1 :
    m8a_07a_odBoxOk 10
      ⟨45, 46, 4, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_2 :
    m8a_07a_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_3 :
    m8a_07a_odBoxOk 10
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_4 :
    m8a_07a_odBoxOk 10
      ⟨47, 48, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_5 :
    m8a_07a_odBoxOk 10
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_6 :
    m8a_07a_odBoxOk 10
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_7 :
    m8a_07a_odBoxOk 10
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_8 :
    m8a_07a_odBoxOk 10
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_9 :
    m8a_07a_odBoxOk 10
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_10 :
    m8a_07a_odBoxOk 10
      ⟨53, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_11 :
    m8a_07a_odBoxOk 10
      ⟨55, 57, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_12 :
    m8a_07a_odBoxOk 10
      ⟨57, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_13 :
    m8a_07a_odBoxOk 10
      ⟨59, 61, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_14 :
    m8a_07a_odBoxOk 10
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_15 :
    m8a_07a_odBoxOk 10
      ⟨63, 65, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_16 :
    m8a_07a_odBoxOk 10
      ⟨65, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_17 :
    m8a_07a_odBoxOk 10
      ⟨69, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_18 :
    m8a_07a_odBoxOk 10
      ⟨73, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_19 :
    m8a_07a_odBoxOk 10
      ⟨77, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_20 :
    m8a_07a_odBoxOk 10
      ⟨81, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_21 :
    m8a_07a_odBoxOk 10
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_22 :
    m8a_07a_odBoxOk 10
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_23 :
    m8a_07a_odBoxOk 10
      ⟨93, 101, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_24 :
    m8a_07a_odBoxOk 10
      ⟨101, 109, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_25 :
    m8a_07a_odBoxOk 10
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_26 :
    m8a_07a_odBoxOk 10
      ⟨117, 125, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_27 :
    m8a_07a_odBoxOk 10
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_28 :
    m8a_07a_odBoxOk 10
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_29 :
    m8a_07a_odBoxOk 10
      ⟨141, 149, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_30 :
    m8a_07a_odBoxOk 10
      ⟨149, 165, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_31 :
    m8a_07a_odBoxOk 10
      ⟨165, 181, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_07a_od10_32 :
    m8a_07a_odBoxOk 10
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8a_07a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_07a_pPos m8a_07a_pNeg m8a_07a_pPosCol m8a_07a_pNegCol
      1030 1032 2470 2475 2000 10
      48 1 11 1 m8a_07a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_07a_od10_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
