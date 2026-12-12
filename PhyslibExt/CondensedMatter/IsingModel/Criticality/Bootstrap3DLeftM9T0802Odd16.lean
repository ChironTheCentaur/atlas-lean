/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Core

/-!
# Mixed Odd Chunk 16 for `[0.515,0.516]x[1.399,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [27..32]` for `m9t08_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_02_od27_0 :
    m9t08_02_odBoxOk 27
      ⟨112, 113, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_1 :
    m9t08_02_odBoxOk 27
      ⟨113, 114, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_2 :
    m9t08_02_odBoxOk 27
      ⟨114, 115, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_3 :
    m9t08_02_odBoxOk 27
      ⟨115, 117, 4, 32, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_4 :
    m9t08_02_odBoxOk 27
      ⟨117, 119, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_5 :
    m9t08_02_odBoxOk 27
      ⟨119, 121, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_6 :
    m9t08_02_odBoxOk 27
      ⟨121, 123, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_7 :
    m9t08_02_odBoxOk 27
      ⟨123, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_8 :
    m9t08_02_odBoxOk 27
      ⟨125, 127, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_9 :
    m9t08_02_odBoxOk 27
      ⟨127, 131, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_10 :
    m9t08_02_odBoxOk 27
      ⟨131, 135, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_11 :
    m9t08_02_odBoxOk 27
      ⟨135, 139, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_12 :
    m9t08_02_odBoxOk 27
      ⟨139, 143, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_13 :
    m9t08_02_odBoxOk 27
      ⟨143, 147, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_14 :
    m9t08_02_odBoxOk 27
      ⟨147, 151, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_15 :
    m9t08_02_odBoxOk 27
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_16 :
    m9t08_02_odBoxOk 27
      ⟨155, 159, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_17 :
    m9t08_02_odBoxOk 27
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_18 :
    m9t08_02_odBoxOk 27
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_19 :
    m9t08_02_odBoxOk 27
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_20 :
    m9t08_02_odBoxOk 27
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_21 :
    m9t08_02_odBoxOk 27
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_22 :
    m9t08_02_odBoxOk 27
      ⟨179, 187, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_23 :
    m9t08_02_odBoxOk 27
      ⟨187, 195, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_24 :
    m9t08_02_odBoxOk 27
      ⟨195, 203, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_25 :
    m9t08_02_odBoxOk 27
      ⟨203, 211, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_26 :
    m9t08_02_odBoxOk 27
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_27 :
    m9t08_02_odBoxOk 27
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_28 :
    m9t08_02_odBoxOk 27
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od27_29 :
    m9t08_02_odBoxOk 27
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_02_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_pPos m9t08_02_pNeg m9t08_02_pPosCol m9t08_02_pNegCol
      1030 1032 2798 2799 2000 27
      60 1 28 1 m9t08_02_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od27_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_02_od28_0 :
    m9t08_02_odBoxOk 28
      ⟨58, 59, 2, 31, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_1 :
    m9t08_02_odBoxOk 28
      ⟨118, 119, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_2 :
    m9t08_02_odBoxOk 28
      ⟨119, 121, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_3 :
    m9t08_02_odBoxOk 28
      ⟨121, 123, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_4 :
    m9t08_02_odBoxOk 28
      ⟨123, 125, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_5 :
    m9t08_02_odBoxOk 28
      ⟨125, 127, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_6 :
    m9t08_02_odBoxOk 28
      ⟨127, 129, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_7 :
    m9t08_02_odBoxOk 28
      ⟨129, 131, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_8 :
    m9t08_02_odBoxOk 28
      ⟨131, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_9 :
    m9t08_02_odBoxOk 28
      ⟨133, 135, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_10 :
    m9t08_02_odBoxOk 28
      ⟨135, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_11 :
    m9t08_02_odBoxOk 28
      ⟨137, 139, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_12 :
    m9t08_02_odBoxOk 28
      ⟨139, 143, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_13 :
    m9t08_02_odBoxOk 28
      ⟨143, 147, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_14 :
    m9t08_02_odBoxOk 28
      ⟨147, 151, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_15 :
    m9t08_02_odBoxOk 28
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_16 :
    m9t08_02_odBoxOk 28
      ⟨155, 159, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_17 :
    m9t08_02_odBoxOk 28
      ⟨159, 163, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_18 :
    m9t08_02_odBoxOk 28
      ⟨163, 167, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_19 :
    m9t08_02_odBoxOk 28
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_20 :
    m9t08_02_odBoxOk 28
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_21 :
    m9t08_02_odBoxOk 28
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_22 :
    m9t08_02_odBoxOk 28
      ⟨179, 183, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_23 :
    m9t08_02_odBoxOk 28
      ⟨183, 191, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_24 :
    m9t08_02_odBoxOk 28
      ⟨191, 199, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_25 :
    m9t08_02_odBoxOk 28
      ⟨199, 207, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_26 :
    m9t08_02_odBoxOk 28
      ⟨207, 215, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_27 :
    m9t08_02_odBoxOk 28
      ⟨215, 223, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_28 :
    m9t08_02_odBoxOk 28
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od28_29 :
    m9t08_02_odBoxOk 28
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_02_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_pPos m9t08_02_pNeg m9t08_02_pPosCol m9t08_02_pNegCol
      1030 1032 2798 2799 2000 28
      60 1 29 1 m9t08_02_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od28_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_02_od29_0 :
    m9t08_02_odBoxOk 29
      ⟨60, 61, 2, 30, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_1 :
    m9t08_02_odBoxOk 29
      ⟨122, 123, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_2 :
    m9t08_02_odBoxOk 29
      ⟨123, 125, 4, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_3 :
    m9t08_02_odBoxOk 29
      ⟨125, 127, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_4 :
    m9t08_02_odBoxOk 29
      ⟨127, 129, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_5 :
    m9t08_02_odBoxOk 29
      ⟨129, 131, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_6 :
    m9t08_02_odBoxOk 29
      ⟨131, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_7 :
    m9t08_02_odBoxOk 29
      ⟨133, 137, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_8 :
    m9t08_02_odBoxOk 29
      ⟨137, 141, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_9 :
    m9t08_02_odBoxOk 29
      ⟨141, 145, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_10 :
    m9t08_02_odBoxOk 29
      ⟨145, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_11 :
    m9t08_02_odBoxOk 29
      ⟨149, 153, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_12 :
    m9t08_02_odBoxOk 29
      ⟨153, 157, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_13 :
    m9t08_02_odBoxOk 29
      ⟨157, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_14 :
    m9t08_02_odBoxOk 29
      ⟨161, 165, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_15 :
    m9t08_02_odBoxOk 29
      ⟨165, 169, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_16 :
    m9t08_02_odBoxOk 29
      ⟨169, 173, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_17 :
    m9t08_02_odBoxOk 29
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_18 :
    m9t08_02_odBoxOk 29
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_19 :
    m9t08_02_odBoxOk 29
      ⟨181, 189, 4, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_20 :
    m9t08_02_odBoxOk 29
      ⟨189, 197, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_21 :
    m9t08_02_odBoxOk 29
      ⟨197, 205, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_22 :
    m9t08_02_odBoxOk 29
      ⟨205, 213, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_23 :
    m9t08_02_odBoxOk 29
      ⟨213, 221, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_24 :
    m9t08_02_odBoxOk 29
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_25 :
    m9t08_02_odBoxOk 29
      ⟨458, 469, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od29_26 :
    m9t08_02_odBoxOk 29
      ⟨469, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_02_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_pPos m9t08_02_pNeg m9t08_02_pPosCol m9t08_02_pNegCol
      1030 1032 2798 2799 2000 29
      60 1 30 1 m9t08_02_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od29_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_02_od30_0 :
    m9t08_02_odBoxOk 30
      ⟨62, 63, 2, 29, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_1 :
    m9t08_02_odBoxOk 30
      ⟨126, 127, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_2 :
    m9t08_02_odBoxOk 30
      ⟨127, 129, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_3 :
    m9t08_02_odBoxOk 30
      ⟨129, 131, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_4 :
    m9t08_02_odBoxOk 30
      ⟨131, 133, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_5 :
    m9t08_02_odBoxOk 30
      ⟨133, 135, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_6 :
    m9t08_02_odBoxOk 30
      ⟨135, 137, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_7 :
    m9t08_02_odBoxOk 30
      ⟨137, 139, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_8 :
    m9t08_02_odBoxOk 30
      ⟨139, 141, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_9 :
    m9t08_02_odBoxOk 30
      ⟨141, 143, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_10 :
    m9t08_02_odBoxOk 30
      ⟨143, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_11 :
    m9t08_02_odBoxOk 30
      ⟨145, 149, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_12 :
    m9t08_02_odBoxOk 30
      ⟨149, 153, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_13 :
    m9t08_02_odBoxOk 30
      ⟨153, 157, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_14 :
    m9t08_02_odBoxOk 30
      ⟨157, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_15 :
    m9t08_02_odBoxOk 30
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_16 :
    m9t08_02_odBoxOk 30
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_17 :
    m9t08_02_odBoxOk 30
      ⟨169, 173, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_18 :
    m9t08_02_odBoxOk 30
      ⟨173, 177, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_19 :
    m9t08_02_odBoxOk 30
      ⟨177, 181, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_20 :
    m9t08_02_odBoxOk 30
      ⟨181, 185, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_21 :
    m9t08_02_odBoxOk 30
      ⟨185, 189, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_22 :
    m9t08_02_odBoxOk 30
      ⟨189, 197, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_23 :
    m9t08_02_odBoxOk 30
      ⟨197, 205, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_24 :
    m9t08_02_odBoxOk 30
      ⟨205, 213, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_25 :
    m9t08_02_odBoxOk 30
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_26 :
    m9t08_02_odBoxOk 30
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od30_27 :
    m9t08_02_odBoxOk 30
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_02_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_pPos m9t08_02_pNeg m9t08_02_pPosCol m9t08_02_pNegCol
      1030 1032 2798 2799 2000 30
      60 1 31 1 m9t08_02_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od30_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_02_od31_0 :
    m9t08_02_odBoxOk 31
      ⟨64, 65, 2, 28, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_1 :
    m9t08_02_odBoxOk 31
      ⟨130, 131, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_2 :
    m9t08_02_odBoxOk 31
      ⟨131, 133, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_3 :
    m9t08_02_odBoxOk 31
      ⟨133, 135, 4, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_4 :
    m9t08_02_odBoxOk 31
      ⟨135, 137, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_5 :
    m9t08_02_odBoxOk 31
      ⟨137, 139, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_6 :
    m9t08_02_odBoxOk 31
      ⟨139, 143, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_7 :
    m9t08_02_odBoxOk 31
      ⟨143, 147, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_8 :
    m9t08_02_odBoxOk 31
      ⟨147, 151, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_9 :
    m9t08_02_odBoxOk 31
      ⟨151, 155, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_10 :
    m9t08_02_odBoxOk 31
      ⟨155, 159, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_11 :
    m9t08_02_odBoxOk 31
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_12 :
    m9t08_02_odBoxOk 31
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_13 :
    m9t08_02_odBoxOk 31
      ⟨167, 171, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_14 :
    m9t08_02_odBoxOk 31
      ⟨171, 175, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_15 :
    m9t08_02_odBoxOk 31
      ⟨175, 179, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_16 :
    m9t08_02_odBoxOk 31
      ⟨179, 183, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_17 :
    m9t08_02_odBoxOk 31
      ⟨183, 191, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_18 :
    m9t08_02_odBoxOk 31
      ⟨191, 199, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_19 :
    m9t08_02_odBoxOk 31
      ⟨199, 207, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_20 :
    m9t08_02_odBoxOk 31
      ⟨207, 215, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_21 :
    m9t08_02_odBoxOk 31
      ⟨215, 223, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_22 :
    m9t08_02_odBoxOk 31
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od31_23 :
    m9t08_02_odBoxOk 31
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_02_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_pPos m9t08_02_pNeg m9t08_02_pPosCol m9t08_02_pNegCol
      1030 1032 2798 2799 2000 31
      60 1 32 1 m9t08_02_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od31_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_02_od32_0 :
    m9t08_02_odBoxOk 32
      ⟨66, 67, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_1 :
    m9t08_02_odBoxOk 32
      ⟨134, 135, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_2 :
    m9t08_02_odBoxOk 32
      ⟨135, 137, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_3 :
    m9t08_02_odBoxOk 32
      ⟨137, 139, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_4 :
    m9t08_02_odBoxOk 32
      ⟨139, 141, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_5 :
    m9t08_02_odBoxOk 32
      ⟨141, 143, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_6 :
    m9t08_02_odBoxOk 32
      ⟨143, 145, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_7 :
    m9t08_02_odBoxOk 32
      ⟨145, 147, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_8 :
    m9t08_02_odBoxOk 32
      ⟨147, 149, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_9 :
    m9t08_02_odBoxOk 32
      ⟨149, 151, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_10 :
    m9t08_02_odBoxOk 32
      ⟨151, 155, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_11 :
    m9t08_02_odBoxOk 32
      ⟨155, 159, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_12 :
    m9t08_02_odBoxOk 32
      ⟨159, 163, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_13 :
    m9t08_02_odBoxOk 32
      ⟨163, 167, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_14 :
    m9t08_02_odBoxOk 32
      ⟨167, 171, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_15 :
    m9t08_02_odBoxOk 32
      ⟨171, 175, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_16 :
    m9t08_02_odBoxOk 32
      ⟨175, 179, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_17 :
    m9t08_02_odBoxOk 32
      ⟨179, 183, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_18 :
    m9t08_02_odBoxOk 32
      ⟨183, 187, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_19 :
    m9t08_02_odBoxOk 32
      ⟨187, 191, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_20 :
    m9t08_02_odBoxOk 32
      ⟨191, 199, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_21 :
    m9t08_02_odBoxOk 32
      ⟨199, 207, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_22 :
    m9t08_02_odBoxOk 32
      ⟨207, 215, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_23 :
    m9t08_02_odBoxOk 32
      ⟨215, 223, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_24 :
    m9t08_02_odBoxOk 32
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_02_od32_25 :
    m9t08_02_odBoxOk 32
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_02_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_pPos m9t08_02_pNeg m9t08_02_pPosCol m9t08_02_pNegCol
      1030 1032 2798 2799 2000 32
      60 1 33 1 m9t08_02_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_02_od32_25 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
