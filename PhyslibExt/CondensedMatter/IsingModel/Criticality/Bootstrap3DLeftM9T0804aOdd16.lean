/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804aCore

/-!
# Mixed Odd Chunk 16 for `[0.516,0.5165]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [32..41]` for `m9t08_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04a_od32_0 :
    m9t08_04a_odBoxOk 32
      ⟨66, 67, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_1 :
    m9t08_04a_odBoxOk 32
      ⟨134, 135, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_2 :
    m9t08_04a_odBoxOk 32
      ⟨135, 137, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_3 :
    m9t08_04a_odBoxOk 32
      ⟨137, 139, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_4 :
    m9t08_04a_odBoxOk 32
      ⟨139, 141, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_5 :
    m9t08_04a_odBoxOk 32
      ⟨141, 143, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_6 :
    m9t08_04a_odBoxOk 32
      ⟨143, 145, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_7 :
    m9t08_04a_odBoxOk 32
      ⟨145, 147, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_8 :
    m9t08_04a_odBoxOk 32
      ⟨147, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_9 :
    m9t08_04a_odBoxOk 32
      ⟨149, 151, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_10 :
    m9t08_04a_odBoxOk 32
      ⟨151, 155, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_11 :
    m9t08_04a_odBoxOk 32
      ⟨155, 159, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_12 :
    m9t08_04a_odBoxOk 32
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_13 :
    m9t08_04a_odBoxOk 32
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_14 :
    m9t08_04a_odBoxOk 32
      ⟨167, 171, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_15 :
    m9t08_04a_odBoxOk 32
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_16 :
    m9t08_04a_odBoxOk 32
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_17 :
    m9t08_04a_odBoxOk 32
      ⟨179, 183, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_18 :
    m9t08_04a_odBoxOk 32
      ⟨183, 187, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_19 :
    m9t08_04a_odBoxOk 32
      ⟨187, 191, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_20 :
    m9t08_04a_odBoxOk 32
      ⟨191, 199, 4, 13, 13, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_21 :
    m9t08_04a_odBoxOk 32
      ⟨199, 207, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_22 :
    m9t08_04a_odBoxOk 32
      ⟨207, 215, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_23 :
    m9t08_04a_odBoxOk 32
      ⟨215, 223, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_24 :
    m9t08_04a_odBoxOk 32
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od32_25 :
    m9t08_04a_odBoxOk 32
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 32
      60 1 33 1 m9t08_04a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od32_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od33_0 :
    m9t08_04a_odBoxOk 33
      ⟨68, 69, 2, 26, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_1 :
    m9t08_04a_odBoxOk 33
      ⟨138, 139, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_2 :
    m9t08_04a_odBoxOk 33
      ⟨139, 141, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_3 :
    m9t08_04a_odBoxOk 33
      ⟨141, 143, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_4 :
    m9t08_04a_odBoxOk 33
      ⟨143, 145, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_5 :
    m9t08_04a_odBoxOk 33
      ⟨145, 147, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_6 :
    m9t08_04a_odBoxOk 33
      ⟨147, 151, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_7 :
    m9t08_04a_odBoxOk 33
      ⟨151, 155, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_8 :
    m9t08_04a_odBoxOk 33
      ⟨155, 159, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_9 :
    m9t08_04a_odBoxOk 33
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_10 :
    m9t08_04a_odBoxOk 33
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_11 :
    m9t08_04a_odBoxOk 33
      ⟨167, 171, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_12 :
    m9t08_04a_odBoxOk 33
      ⟨171, 175, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_13 :
    m9t08_04a_odBoxOk 33
      ⟨175, 179, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_14 :
    m9t08_04a_odBoxOk 33
      ⟨179, 183, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_15 :
    m9t08_04a_odBoxOk 33
      ⟨183, 187, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_16 :
    m9t08_04a_odBoxOk 33
      ⟨187, 195, 4, 14, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_17 :
    m9t08_04a_odBoxOk 33
      ⟨195, 203, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_18 :
    m9t08_04a_odBoxOk 33
      ⟨203, 211, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_19 :
    m9t08_04a_odBoxOk 33
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_20 :
    m9t08_04a_odBoxOk 33
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_21 :
    m9t08_04a_odBoxOk 33
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od33_22 :
    m9t08_04a_odBoxOk 33
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 33
      60 1 34 1 m9t08_04a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od33_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od34_0 :
    m9t08_04a_odBoxOk 34
      ⟨70, 71, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_1 :
    m9t08_04a_odBoxOk 34
      ⟨142, 143, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_2 :
    m9t08_04a_odBoxOk 34
      ⟨143, 145, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_3 :
    m9t08_04a_odBoxOk 34
      ⟨145, 147, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_4 :
    m9t08_04a_odBoxOk 34
      ⟨147, 149, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_5 :
    m9t08_04a_odBoxOk 34
      ⟨149, 151, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_6 :
    m9t08_04a_odBoxOk 34
      ⟨151, 153, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_7 :
    m9t08_04a_odBoxOk 34
      ⟨153, 155, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_8 :
    m9t08_04a_odBoxOk 34
      ⟨155, 157, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_9 :
    m9t08_04a_odBoxOk 34
      ⟨157, 161, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_10 :
    m9t08_04a_odBoxOk 34
      ⟨161, 165, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_11 :
    m9t08_04a_odBoxOk 34
      ⟨165, 169, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_12 :
    m9t08_04a_odBoxOk 34
      ⟨169, 173, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_13 :
    m9t08_04a_odBoxOk 34
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_14 :
    m9t08_04a_odBoxOk 34
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_15 :
    m9t08_04a_odBoxOk 34
      ⟨181, 185, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_16 :
    m9t08_04a_odBoxOk 34
      ⟨185, 189, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_17 :
    m9t08_04a_odBoxOk 34
      ⟨189, 193, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_18 :
    m9t08_04a_odBoxOk 34
      ⟨193, 197, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_19 :
    m9t08_04a_odBoxOk 34
      ⟨197, 205, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_20 :
    m9t08_04a_odBoxOk 34
      ⟨205, 213, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_21 :
    m9t08_04a_odBoxOk 34
      ⟨213, 221, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_22 :
    m9t08_04a_odBoxOk 34
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_23 :
    m9t08_04a_odBoxOk 34
      ⟨458, 469, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od34_24 :
    m9t08_04a_odBoxOk 34
      ⟨469, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 34
      60 1 35 1 m9t08_04a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od34_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od35_0 :
    m9t08_04a_odBoxOk 35
      ⟨72, 73, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_1 :
    m9t08_04a_odBoxOk 35
      ⟨146, 147, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_2 :
    m9t08_04a_odBoxOk 35
      ⟨147, 149, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_3 :
    m9t08_04a_odBoxOk 35
      ⟨149, 151, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_4 :
    m9t08_04a_odBoxOk 35
      ⟨151, 153, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_5 :
    m9t08_04a_odBoxOk 35
      ⟨153, 157, 4, 22, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_6 :
    m9t08_04a_odBoxOk 35
      ⟨157, 161, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_7 :
    m9t08_04a_odBoxOk 35
      ⟨161, 165, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_8 :
    m9t08_04a_odBoxOk 35
      ⟨165, 169, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_9 :
    m9t08_04a_odBoxOk 35
      ⟨169, 173, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_10 :
    m9t08_04a_odBoxOk 35
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_11 :
    m9t08_04a_odBoxOk 35
      ⟨177, 181, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_12 :
    m9t08_04a_odBoxOk 35
      ⟨181, 185, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_13 :
    m9t08_04a_odBoxOk 35
      ⟨185, 189, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_14 :
    m9t08_04a_odBoxOk 35
      ⟨189, 193, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_15 :
    m9t08_04a_odBoxOk 35
      ⟨193, 201, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_16 :
    m9t08_04a_odBoxOk 35
      ⟨201, 209, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_17 :
    m9t08_04a_odBoxOk 35
      ⟨209, 217, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_18 :
    m9t08_04a_odBoxOk 35
      ⟨217, 225, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_19 :
    m9t08_04a_odBoxOk 35
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od35_20 :
    m9t08_04a_odBoxOk 35
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 35
      60 1 36 1 m9t08_04a_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od35_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od36_0 :
    m9t08_04a_odBoxOk 36
      ⟨74, 75, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_1 :
    m9t08_04a_odBoxOk 36
      ⟨150, 151, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_2 :
    m9t08_04a_odBoxOk 36
      ⟨151, 153, 4, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_3 :
    m9t08_04a_odBoxOk 36
      ⟨153, 155, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_4 :
    m9t08_04a_odBoxOk 36
      ⟨155, 157, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_5 :
    m9t08_04a_odBoxOk 36
      ⟨157, 159, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_6 :
    m9t08_04a_odBoxOk 36
      ⟨159, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_7 :
    m9t08_04a_odBoxOk 36
      ⟨161, 163, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_8 :
    m9t08_04a_odBoxOk 36
      ⟨163, 167, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_9 :
    m9t08_04a_odBoxOk 36
      ⟨167, 171, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_10 :
    m9t08_04a_odBoxOk 36
      ⟨171, 175, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_11 :
    m9t08_04a_odBoxOk 36
      ⟨175, 179, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_12 :
    m9t08_04a_odBoxOk 36
      ⟨179, 183, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_13 :
    m9t08_04a_odBoxOk 36
      ⟨183, 187, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_14 :
    m9t08_04a_odBoxOk 36
      ⟨187, 191, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_15 :
    m9t08_04a_odBoxOk 36
      ⟨191, 195, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_16 :
    m9t08_04a_odBoxOk 36
      ⟨195, 199, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_17 :
    m9t08_04a_odBoxOk 36
      ⟨199, 203, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_18 :
    m9t08_04a_odBoxOk 36
      ⟨203, 211, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_19 :
    m9t08_04a_odBoxOk 36
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_20 :
    m9t08_04a_odBoxOk 36
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_21 :
    m9t08_04a_odBoxOk 36
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od36_22 :
    m9t08_04a_odBoxOk 36
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 36
      60 1 37 1 m9t08_04a_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od36_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od37_0 :
    m9t08_04a_odBoxOk 37
      ⟨76, 77, 2, 22, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_1 :
    m9t08_04a_odBoxOk 37
      ⟨154, 155, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_2 :
    m9t08_04a_odBoxOk 37
      ⟨155, 157, 4, 22, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_3 :
    m9t08_04a_odBoxOk 37
      ⟨157, 159, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_4 :
    m9t08_04a_odBoxOk 37
      ⟨159, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_5 :
    m9t08_04a_odBoxOk 37
      ⟨161, 165, 4, 20, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_6 :
    m9t08_04a_odBoxOk 37
      ⟨165, 169, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_7 :
    m9t08_04a_odBoxOk 37
      ⟨169, 173, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_8 :
    m9t08_04a_odBoxOk 37
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_9 :
    m9t08_04a_odBoxOk 37
      ⟨177, 181, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_10 :
    m9t08_04a_odBoxOk 37
      ⟨181, 185, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_11 :
    m9t08_04a_odBoxOk 37
      ⟨185, 189, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_12 :
    m9t08_04a_odBoxOk 37
      ⟨189, 193, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_13 :
    m9t08_04a_odBoxOk 37
      ⟨193, 197, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_14 :
    m9t08_04a_odBoxOk 37
      ⟨197, 205, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_15 :
    m9t08_04a_odBoxOk 37
      ⟨205, 213, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_16 :
    m9t08_04a_odBoxOk 37
      ⟨213, 221, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_17 :
    m9t08_04a_odBoxOk 37
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_18 :
    m9t08_04a_odBoxOk 37
      ⟨458, 469, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od37_19 :
    m9t08_04a_odBoxOk 37
      ⟨469, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 37
      60 1 38 1 m9t08_04a_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od37_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od38_0 :
    m9t08_04a_odBoxOk 38
      ⟨78, 79, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_1 :
    m9t08_04a_odBoxOk 38
      ⟨79, 80, 2, 21, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_2 :
    m9t08_04a_odBoxOk 38
      ⟨80, 81, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_3 :
    m9t08_04a_odBoxOk 38
      ⟨81, 82, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_4 :
    m9t08_04a_odBoxOk 38
      ⟨82, 83, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_5 :
    m9t08_04a_odBoxOk 38
      ⟨83, 84, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_6 :
    m9t08_04a_odBoxOk 38
      ⟨84, 85, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_7 :
    m9t08_04a_odBoxOk 38
      ⟨85, 87, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_8 :
    m9t08_04a_odBoxOk 38
      ⟨87, 89, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_9 :
    m9t08_04a_odBoxOk 38
      ⟨89, 91, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_10 :
    m9t08_04a_odBoxOk 38
      ⟨91, 93, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_11 :
    m9t08_04a_odBoxOk 38
      ⟨93, 95, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_12 :
    m9t08_04a_odBoxOk 38
      ⟨95, 97, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_13 :
    m9t08_04a_odBoxOk 38
      ⟨97, 99, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_14 :
    m9t08_04a_odBoxOk 38
      ⟨99, 101, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_15 :
    m9t08_04a_odBoxOk 38
      ⟨101, 103, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_16 :
    m9t08_04a_odBoxOk 38
      ⟨103, 107, 2, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_17 :
    m9t08_04a_odBoxOk 38
      ⟨107, 111, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_18 :
    m9t08_04a_odBoxOk 38
      ⟨111, 115, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od38_19 :
    m9t08_04a_odBoxOk 38
      ⟨115, 120, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 38
      60 1 39 1 m9t08_04a_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od38_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od39_0 :
    m9t08_04a_odBoxOk 39
      ⟨80, 81, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_1 :
    m9t08_04a_odBoxOk 39
      ⟨162, 163, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_2 :
    m9t08_04a_odBoxOk 39
      ⟨163, 165, 4, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_3 :
    m9t08_04a_odBoxOk 39
      ⟨165, 167, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_4 :
    m9t08_04a_odBoxOk 39
      ⟨167, 171, 4, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_5 :
    m9t08_04a_odBoxOk 39
      ⟨171, 175, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_6 :
    m9t08_04a_odBoxOk 39
      ⟨175, 179, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_7 :
    m9t08_04a_odBoxOk 39
      ⟨179, 183, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_8 :
    m9t08_04a_odBoxOk 39
      ⟨183, 187, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_9 :
    m9t08_04a_odBoxOk 39
      ⟨187, 191, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_10 :
    m9t08_04a_odBoxOk 39
      ⟨191, 195, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_11 :
    m9t08_04a_odBoxOk 39
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_12 :
    m9t08_04a_odBoxOk 39
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_13 :
    m9t08_04a_odBoxOk 39
      ⟨203, 211, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_14 :
    m9t08_04a_odBoxOk 39
      ⟨211, 219, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_15 :
    m9t08_04a_odBoxOk 39
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_16 :
    m9t08_04a_odBoxOk 39
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od39_17 :
    m9t08_04a_odBoxOk 39
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 39
      60 1 40 1 m9t08_04a_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od39_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od40_0 :
    m9t08_04a_odBoxOk 40
      ⟨82, 83, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_1 :
    m9t08_04a_odBoxOk 40
      ⟨83, 84, 2, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_2 :
    m9t08_04a_odBoxOk 40
      ⟨84, 85, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_3 :
    m9t08_04a_odBoxOk 40
      ⟨85, 86, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_4 :
    m9t08_04a_odBoxOk 40
      ⟨86, 87, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_5 :
    m9t08_04a_odBoxOk 40
      ⟨87, 88, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_6 :
    m9t08_04a_odBoxOk 40
      ⟨44, 45, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_7 :
    m9t08_04a_odBoxOk 40
      ⟨45, 46, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_8 :
    m9t08_04a_odBoxOk 40
      ⟨46, 47, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_9 :
    m9t08_04a_odBoxOk 40
      ⟨47, 48, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_10 :
    m9t08_04a_odBoxOk 40
      ⟨48, 49, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_11 :
    m9t08_04a_odBoxOk 40
      ⟨49, 50, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_12 :
    m9t08_04a_odBoxOk 40
      ⟨50, 51, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_13 :
    m9t08_04a_odBoxOk 40
      ⟨51, 52, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_14 :
    m9t08_04a_odBoxOk 40
      ⟨52, 53, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_15 :
    m9t08_04a_odBoxOk 40
      ⟨53, 55, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_16 :
    m9t08_04a_odBoxOk 40
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_17 :
    m9t08_04a_odBoxOk 40
      ⟨114, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od40_18 :
    m9t08_04a_odBoxOk 40
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 40
      60 1 41 1 m9t08_04a_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od40_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04a_od41_0 :
    m9t08_04a_odBoxOk 41
      ⟨84, 85, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_1 :
    m9t08_04a_odBoxOk 41
      ⟨170, 171, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_2 :
    m9t08_04a_odBoxOk 41
      ⟨171, 173, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_3 :
    m9t08_04a_odBoxOk 41
      ⟨173, 175, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_4 :
    m9t08_04a_odBoxOk 41
      ⟨175, 179, 4, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_5 :
    m9t08_04a_odBoxOk 41
      ⟨179, 183, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_6 :
    m9t08_04a_odBoxOk 41
      ⟨183, 187, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_7 :
    m9t08_04a_odBoxOk 41
      ⟨187, 191, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_8 :
    m9t08_04a_odBoxOk 41
      ⟨191, 195, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_9 :
    m9t08_04a_odBoxOk 41
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_10 :
    m9t08_04a_odBoxOk 41
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_11 :
    m9t08_04a_odBoxOk 41
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_12 :
    m9t08_04a_odBoxOk 41
      ⟨207, 215, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_13 :
    m9t08_04a_odBoxOk 41
      ⟨215, 223, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_14 :
    m9t08_04a_odBoxOk 41
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04a_od41_15 :
    m9t08_04a_odBoxOk 41
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04a_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04a_pPos m9t08_04a_pNeg m9t08_04a_pPosCol m9t08_04a_pNegCol
      1032 1033 2796 2797 2000 41
      60 1 42 1 m9t08_04a_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04a_od41_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
