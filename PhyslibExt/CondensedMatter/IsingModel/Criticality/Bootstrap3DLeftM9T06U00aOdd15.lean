/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U00aCore

/-!
# Mixed Odd Chunk 15 for `[0.515,0.5155]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [26..35]` for `m9t06u_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_00a_od26_0 :
    m9t06u_00a_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_1 :
    m9t06u_00a_odBoxOk 26
      ⟨109, 110, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_2 :
    m9t06u_00a_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_3 :
    m9t06u_00a_odBoxOk 26
      ⟨111, 113, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_4 :
    m9t06u_00a_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_5 :
    m9t06u_00a_odBoxOk 26
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_6 :
    m9t06u_00a_odBoxOk 26
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_7 :
    m9t06u_00a_odBoxOk 26
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_8 :
    m9t06u_00a_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_9 :
    m9t06u_00a_odBoxOk 26
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_10 :
    m9t06u_00a_odBoxOk 26
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_11 :
    m9t06u_00a_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_12 :
    m9t06u_00a_odBoxOk 26
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_13 :
    m9t06u_00a_odBoxOk 26
      ⟨131, 135, 4, 16, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_14 :
    m9t06u_00a_odBoxOk 26
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_15 :
    m9t06u_00a_odBoxOk 26
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_16 :
    m9t06u_00a_odBoxOk 26
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_17 :
    m9t06u_00a_odBoxOk 26
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_18 :
    m9t06u_00a_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_19 :
    m9t06u_00a_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_20 :
    m9t06u_00a_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_21 :
    m9t06u_00a_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_22 :
    m9t06u_00a_odBoxOk 26
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_23 :
    m9t06u_00a_odBoxOk 26
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_24 :
    m9t06u_00a_odBoxOk 26
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_25 :
    m9t06u_00a_odBoxOk 26
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od26_26 :
    m9t06u_00a_odBoxOk 26
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 26
      48 1 27 1 m9t06u_00a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od26_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od27_0 :
    m9t06u_00a_odBoxOk 27
      ⟨112, 113, 4, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_1 :
    m9t06u_00a_odBoxOk 27
      ⟨113, 115, 4, 20, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_2 :
    m9t06u_00a_odBoxOk 27
      ⟨115, 117, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_3 :
    m9t06u_00a_odBoxOk 27
      ⟨117, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_4 :
    m9t06u_00a_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_5 :
    m9t06u_00a_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_6 :
    m9t06u_00a_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_7 :
    m9t06u_00a_odBoxOk 27
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_8 :
    m9t06u_00a_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_9 :
    m9t06u_00a_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_10 :
    m9t06u_00a_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_11 :
    m9t06u_00a_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_12 :
    m9t06u_00a_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_13 :
    m9t06u_00a_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_14 :
    m9t06u_00a_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_15 :
    m9t06u_00a_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_16 :
    m9t06u_00a_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_17 :
    m9t06u_00a_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_18 :
    m9t06u_00a_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_19 :
    m9t06u_00a_odBoxOk 27
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_20 :
    m9t06u_00a_odBoxOk 27
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od27_21 :
    m9t06u_00a_odBoxOk 27
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 27
      48 1 28 1 m9t06u_00a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od27_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od28_0 :
    m9t06u_00a_odBoxOk 28
      ⟨58, 59, 2, 19, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_1 :
    m9t06u_00a_odBoxOk 28
      ⟨118, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_2 :
    m9t06u_00a_odBoxOk 28
      ⟨119, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_3 :
    m9t06u_00a_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_4 :
    m9t06u_00a_odBoxOk 28
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_5 :
    m9t06u_00a_odBoxOk 28
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_6 :
    m9t06u_00a_odBoxOk 28
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_7 :
    m9t06u_00a_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_8 :
    m9t06u_00a_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_9 :
    m9t06u_00a_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_10 :
    m9t06u_00a_odBoxOk 28
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_11 :
    m9t06u_00a_odBoxOk 28
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_12 :
    m9t06u_00a_odBoxOk 28
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_13 :
    m9t06u_00a_odBoxOk 28
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_14 :
    m9t06u_00a_odBoxOk 28
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_15 :
    m9t06u_00a_odBoxOk 28
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_16 :
    m9t06u_00a_odBoxOk 28
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_17 :
    m9t06u_00a_odBoxOk 28
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_18 :
    m9t06u_00a_odBoxOk 28
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_19 :
    m9t06u_00a_odBoxOk 28
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_20 :
    m9t06u_00a_odBoxOk 28
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_21 :
    m9t06u_00a_odBoxOk 28
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_22 :
    m9t06u_00a_odBoxOk 28
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od28_23 :
    m9t06u_00a_odBoxOk 28
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 28
      48 1 29 1 m9t06u_00a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od28_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od29_0 :
    m9t06u_00a_odBoxOk 29
      ⟨60, 61, 2, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_1 :
    m9t06u_00a_odBoxOk 29
      ⟨122, 123, 4, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_2 :
    m9t06u_00a_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_3 :
    m9t06u_00a_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_4 :
    m9t06u_00a_odBoxOk 29
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_5 :
    m9t06u_00a_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_6 :
    m9t06u_00a_odBoxOk 29
      ⟨131, 135, 4, 16, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_7 :
    m9t06u_00a_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_8 :
    m9t06u_00a_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_9 :
    m9t06u_00a_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_10 :
    m9t06u_00a_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_11 :
    m9t06u_00a_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_12 :
    m9t06u_00a_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_13 :
    m9t06u_00a_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_14 :
    m9t06u_00a_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_15 :
    m9t06u_00a_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_16 :
    m9t06u_00a_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_17 :
    m9t06u_00a_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_18 :
    m9t06u_00a_odBoxOk 29
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od29_19 :
    m9t06u_00a_odBoxOk 29
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 29
      48 1 30 1 m9t06u_00a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od29_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od30_0 :
    m9t06u_00a_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_1 :
    m9t06u_00a_odBoxOk 30
      ⟨126, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_2 :
    m9t06u_00a_odBoxOk 30
      ⟨127, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_3 :
    m9t06u_00a_odBoxOk 30
      ⟨129, 131, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_4 :
    m9t06u_00a_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_5 :
    m9t06u_00a_odBoxOk 30
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_6 :
    m9t06u_00a_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_7 :
    m9t06u_00a_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_8 :
    m9t06u_00a_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_9 :
    m9t06u_00a_odBoxOk 30
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_10 :
    m9t06u_00a_odBoxOk 30
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_11 :
    m9t06u_00a_odBoxOk 30
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_12 :
    m9t06u_00a_odBoxOk 30
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_13 :
    m9t06u_00a_odBoxOk 30
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_14 :
    m9t06u_00a_odBoxOk 30
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_15 :
    m9t06u_00a_odBoxOk 30
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_16 :
    m9t06u_00a_odBoxOk 30
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_17 :
    m9t06u_00a_odBoxOk 30
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_18 :
    m9t06u_00a_odBoxOk 30
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_19 :
    m9t06u_00a_odBoxOk 30
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_20 :
    m9t06u_00a_odBoxOk 30
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od30_21 :
    m9t06u_00a_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 30
      48 1 31 1 m9t06u_00a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od30_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od31_0 :
    m9t06u_00a_odBoxOk 31
      ⟨64, 65, 2, 16, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_1 :
    m9t06u_00a_odBoxOk 31
      ⟨130, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_2 :
    m9t06u_00a_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_3 :
    m9t06u_00a_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_4 :
    m9t06u_00a_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_5 :
    m9t06u_00a_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_6 :
    m9t06u_00a_odBoxOk 31
      ⟨139, 143, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_7 :
    m9t06u_00a_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_8 :
    m9t06u_00a_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_9 :
    m9t06u_00a_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_10 :
    m9t06u_00a_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_11 :
    m9t06u_00a_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_12 :
    m9t06u_00a_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_13 :
    m9t06u_00a_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_14 :
    m9t06u_00a_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_15 :
    m9t06u_00a_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_16 :
    m9t06u_00a_odBoxOk 31
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od31_17 :
    m9t06u_00a_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 31
      48 1 32 1 m9t06u_00a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od31_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od32_0 :
    m9t06u_00a_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_1 :
    m9t06u_00a_odBoxOk 32
      ⟨134, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_2 :
    m9t06u_00a_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_3 :
    m9t06u_00a_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_4 :
    m9t06u_00a_odBoxOk 32
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_5 :
    m9t06u_00a_odBoxOk 32
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_6 :
    m9t06u_00a_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_7 :
    m9t06u_00a_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_8 :
    m9t06u_00a_odBoxOk 32
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_9 :
    m9t06u_00a_odBoxOk 32
      ⟨149, 153, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_10 :
    m9t06u_00a_odBoxOk 32
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_11 :
    m9t06u_00a_odBoxOk 32
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_12 :
    m9t06u_00a_odBoxOk 32
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_13 :
    m9t06u_00a_odBoxOk 32
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_14 :
    m9t06u_00a_odBoxOk 32
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_15 :
    m9t06u_00a_odBoxOk 32
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_16 :
    m9t06u_00a_odBoxOk 32
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_17 :
    m9t06u_00a_odBoxOk 32
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od32_18 :
    m9t06u_00a_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 32
      48 1 33 1 m9t06u_00a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od32_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od33_0 :
    m9t06u_00a_odBoxOk 33
      ⟨68, 69, 2, 14, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_1 :
    m9t06u_00a_odBoxOk 33
      ⟨138, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_2 :
    m9t06u_00a_odBoxOk 33
      ⟨139, 141, 4, 14, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_3 :
    m9t06u_00a_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_4 :
    m9t06u_00a_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_5 :
    m9t06u_00a_odBoxOk 33
      ⟨145, 149, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_6 :
    m9t06u_00a_odBoxOk 33
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_7 :
    m9t06u_00a_odBoxOk 33
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_8 :
    m9t06u_00a_odBoxOk 33
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_9 :
    m9t06u_00a_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_10 :
    m9t06u_00a_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_11 :
    m9t06u_00a_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_12 :
    m9t06u_00a_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_13 :
    m9t06u_00a_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_14 :
    m9t06u_00a_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od33_15 :
    m9t06u_00a_odBoxOk 33
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 33
      48 1 34 1 m9t06u_00a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od34_0 :
    m9t06u_00a_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_1 :
    m9t06u_00a_odBoxOk 34
      ⟨142, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_2 :
    m9t06u_00a_odBoxOk 34
      ⟨143, 145, 4, 13, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_3 :
    m9t06u_00a_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_4 :
    m9t06u_00a_odBoxOk 34
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_5 :
    m9t06u_00a_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_6 :
    m9t06u_00a_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_7 :
    m9t06u_00a_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_8 :
    m9t06u_00a_odBoxOk 34
      ⟨155, 159, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_9 :
    m9t06u_00a_odBoxOk 34
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_10 :
    m9t06u_00a_odBoxOk 34
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_11 :
    m9t06u_00a_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_12 :
    m9t06u_00a_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_13 :
    m9t06u_00a_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_14 :
    m9t06u_00a_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_15 :
    m9t06u_00a_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od34_16 :
    m9t06u_00a_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 34
      48 1 35 1 m9t06u_00a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od34_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_00a_od35_0 :
    m9t06u_00a_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_1 :
    m9t06u_00a_odBoxOk 35
      ⟨146, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_2 :
    m9t06u_00a_odBoxOk 35
      ⟨147, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_3 :
    m9t06u_00a_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_4 :
    m9t06u_00a_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_5 :
    m9t06u_00a_odBoxOk 35
      ⟨153, 157, 4, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_6 :
    m9t06u_00a_odBoxOk 35
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_7 :
    m9t06u_00a_odBoxOk 35
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_8 :
    m9t06u_00a_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_9 :
    m9t06u_00a_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_10 :
    m9t06u_00a_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_11 :
    m9t06u_00a_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_12 :
    m9t06u_00a_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_00a_od35_13 :
    m9t06u_00a_odBoxOk 35
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_00a_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00a_pPos m9t06u_00a_pNeg m9t06u_00a_pPosCol m9t06u_00a_pNegCol
      1030 1031 2792 2793 2000 35
      48 1 36 1 m9t06u_00a_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_00a_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
