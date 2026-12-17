/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c0Core

/-!
# Mixed Odd Continuum Chunk 1 for `[0.51575, 0.516375] x [1.19765625, 1.2000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..21]` for `lm6HiB13c0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13c0_od7_0 :
    lm6HiB13c0_odBoxOk 7 ⟨32, 33, 4, 32, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_1 :
    lm6HiB13c0_odBoxOk 7 ⟨33, 34, 4, 32, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_2 :
    lm6HiB13c0_odBoxOk 7 ⟨68, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_3 :
    lm6HiB13c0_odBoxOk 7 ⟨69, 70, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_4 :
    lm6HiB13c0_odBoxOk 7 ⟨70, 71, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_5 :
    lm6HiB13c0_odBoxOk 7 ⟨71, 73, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_6 :
    lm6HiB13c0_odBoxOk 7 ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_7 :
    lm6HiB13c0_odBoxOk 7 ⟨75, 77, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_8 :
    lm6HiB13c0_odBoxOk 7 ⟨77, 81, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_9 :
    lm6HiB13c0_odBoxOk 7 ⟨81, 85, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_10 :
    lm6HiB13c0_odBoxOk 7 ⟨85, 89, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_11 :
    lm6HiB13c0_odBoxOk 7 ⟨89, 97, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_12 :
    lm6HiB13c0_odBoxOk 7 ⟨97, 105, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_13 :
    lm6HiB13c0_odBoxOk 7 ⟨105, 113, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_14 :
    lm6HiB13c0_odBoxOk 7 ⟨113, 121, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_15 :
    lm6HiB13c0_odBoxOk 7 ⟨121, 137, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_16 :
    lm6HiB13c0_odBoxOk 7 ⟨137, 153, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_17 :
    lm6HiB13c0_odBoxOk 7 ⟨153, 169, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_18 :
    lm6HiB13c0_odBoxOk 7 ⟨169, 185, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_19 :
    lm6HiB13c0_odBoxOk 7 ⟨185, 201, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_20 :
    lm6HiB13c0_odBoxOk 7 ⟨201, 233, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_21 :
    lm6HiB13c0_odBoxOk 7 ⟨233, 265, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_22 :
    lm6HiB13c0_odBoxOk 7 ⟨265, 297, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od7_23 :
    lm6HiB13c0_odBoxOk 7 ⟨297, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 7
      40 1 8 1 lm6HiB13c0_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od7_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od8_0 :
    lm6HiB13c0_odBoxOk 8 ⟨36, 37, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_1 :
    lm6HiB13c0_odBoxOk 8 ⟨37, 39, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_2 :
    lm6HiB13c0_odBoxOk 8 ⟨39, 41, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_3 :
    lm6HiB13c0_odBoxOk 8 ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_4 :
    lm6HiB13c0_odBoxOk 8 ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_5 :
    lm6HiB13c0_odBoxOk 8 ⟨45, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_6 :
    lm6HiB13c0_odBoxOk 8 ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_7 :
    lm6HiB13c0_odBoxOk 8 ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_8 :
    lm6HiB13c0_odBoxOk 8 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_9 :
    lm6HiB13c0_odBoxOk 8 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_10 :
    lm6HiB13c0_odBoxOk 8 ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_11 :
    lm6HiB13c0_odBoxOk 8 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_12 :
    lm6HiB13c0_odBoxOk 8 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_13 :
    lm6HiB13c0_odBoxOk 8 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_14 :
    lm6HiB13c0_odBoxOk 8 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_15 :
    lm6HiB13c0_odBoxOk 8 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_16 :
    lm6HiB13c0_odBoxOk 8 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od8_17 :
    lm6HiB13c0_odBoxOk 8 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 8
      40 1 9 1 lm6HiB13c0_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od8_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od9_0 :
    lm6HiB13c0_odBoxOk 9 ⟨40, 41, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_1 :
    lm6HiB13c0_odBoxOk 9 ⟨41, 42, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_2 :
    lm6HiB13c0_odBoxOk 9 ⟨84, 85, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_3 :
    lm6HiB13c0_odBoxOk 9 ⟨85, 87, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_4 :
    lm6HiB13c0_odBoxOk 9 ⟨87, 89, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_5 :
    lm6HiB13c0_odBoxOk 9 ⟨89, 91, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_6 :
    lm6HiB13c0_odBoxOk 9 ⟨91, 93, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_7 :
    lm6HiB13c0_odBoxOk 9 ⟨93, 97, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_8 :
    lm6HiB13c0_odBoxOk 9 ⟨97, 101, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_9 :
    lm6HiB13c0_odBoxOk 9 ⟨101, 105, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_10 :
    lm6HiB13c0_odBoxOk 9 ⟨105, 113, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_11 :
    lm6HiB13c0_odBoxOk 9 ⟨113, 121, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_12 :
    lm6HiB13c0_odBoxOk 9 ⟨121, 129, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_13 :
    lm6HiB13c0_odBoxOk 9 ⟨129, 145, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_14 :
    lm6HiB13c0_odBoxOk 9 ⟨145, 161, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_15 :
    lm6HiB13c0_odBoxOk 9 ⟨161, 177, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_16 :
    lm6HiB13c0_odBoxOk 9 ⟨177, 193, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_17 :
    lm6HiB13c0_odBoxOk 9 ⟨193, 209, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_18 :
    lm6HiB13c0_odBoxOk 9 ⟨209, 241, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_19 :
    lm6HiB13c0_odBoxOk 9 ⟨241, 273, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_20 :
    lm6HiB13c0_odBoxOk 9 ⟨273, 305, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od9_21 :
    lm6HiB13c0_odBoxOk 9 ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 9
      40 1 10 1 lm6HiB13c0_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od9_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od10_0 :
    lm6HiB13c0_odBoxOk 10 ⟨44, 45, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_1 :
    lm6HiB13c0_odBoxOk 10 ⟨45, 47, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_2 :
    lm6HiB13c0_odBoxOk 10 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_3 :
    lm6HiB13c0_odBoxOk 10 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_4 :
    lm6HiB13c0_odBoxOk 10 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_5 :
    lm6HiB13c0_odBoxOk 10 ⟨53, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_6 :
    lm6HiB13c0_odBoxOk 10 ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_7 :
    lm6HiB13c0_odBoxOk 10 ⟨61, 65, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_8 :
    lm6HiB13c0_odBoxOk 10 ⟨65, 73, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_9 :
    lm6HiB13c0_odBoxOk 10 ⟨73, 81, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_10 :
    lm6HiB13c0_odBoxOk 10 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_11 :
    lm6HiB13c0_odBoxOk 10 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_12 :
    lm6HiB13c0_odBoxOk 10 ⟨97, 105, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_13 :
    lm6HiB13c0_odBoxOk 10 ⟨105, 121, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_14 :
    lm6HiB13c0_odBoxOk 10 ⟨121, 137, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_15 :
    lm6HiB13c0_odBoxOk 10 ⟨137, 153, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od10_16 :
    lm6HiB13c0_odBoxOk 10 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 10
      40 1 11 1 lm6HiB13c0_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od10_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od11_0 :
    lm6HiB13c0_odBoxOk 11 ⟨48, 49, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_1 :
    lm6HiB13c0_odBoxOk 11 ⟨49, 50, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_2 :
    lm6HiB13c0_odBoxOk 11 ⟨50, 51, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_3 :
    lm6HiB13c0_odBoxOk 11 ⟨51, 52, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_4 :
    lm6HiB13c0_odBoxOk 11 ⟨52, 53, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_5 :
    lm6HiB13c0_odBoxOk 11 ⟨53, 54, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_6 :
    lm6HiB13c0_odBoxOk 11 ⟨27, 28, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_7 :
    lm6HiB13c0_odBoxOk 11 ⟨28, 29, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_8 :
    lm6HiB13c0_odBoxOk 11 ⟨29, 30, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_9 :
    lm6HiB13c0_odBoxOk 11 ⟨15, 16, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_10 :
    lm6HiB13c0_odBoxOk 11 ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_11 :
    lm6HiB13c0_odBoxOk 11 ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_12 :
    lm6HiB13c0_odBoxOk 11 ⟨18, 20, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_13 :
    lm6HiB13c0_odBoxOk 11 ⟨20, 22, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_14 :
    lm6HiB13c0_odBoxOk 11 ⟨22, 24, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_15 :
    lm6HiB13c0_odBoxOk 11 ⟨24, 26, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_16 :
    lm6HiB13c0_odBoxOk 11 ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_17 :
    lm6HiB13c0_odBoxOk 11 ⟨28, 32, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_18 :
    lm6HiB13c0_odBoxOk 11 ⟨32, 36, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od11_19 :
    lm6HiB13c0_odBoxOk 11 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 11
      40 1 12 1 lm6HiB13c0_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od11_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od12_0 :
    lm6HiB13c0_odBoxOk 12 ⟨26, 27, 2, 27, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_1 :
    lm6HiB13c0_odBoxOk 12 ⟨54, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_2 :
    lm6HiB13c0_odBoxOk 12 ⟨55, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_3 :
    lm6HiB13c0_odBoxOk 12 ⟨57, 59, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_4 :
    lm6HiB13c0_odBoxOk 12 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_5 :
    lm6HiB13c0_odBoxOk 12 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_6 :
    lm6HiB13c0_odBoxOk 12 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_7 :
    lm6HiB13c0_odBoxOk 12 ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_8 :
    lm6HiB13c0_odBoxOk 12 ⟨75, 83, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_9 :
    lm6HiB13c0_odBoxOk 12 ⟨83, 91, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_10 :
    lm6HiB13c0_odBoxOk 12 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_11 :
    lm6HiB13c0_odBoxOk 12 ⟨99, 107, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_12 :
    lm6HiB13c0_odBoxOk 12 ⟨107, 123, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_13 :
    lm6HiB13c0_odBoxOk 12 ⟨123, 139, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_14 :
    lm6HiB13c0_odBoxOk 12 ⟨139, 155, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od12_15 :
    lm6HiB13c0_odBoxOk 12 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 12
      40 1 13 1 lm6HiB13c0_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od12_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od13_0 :
    lm6HiB13c0_odBoxOk 13 ⟨56, 57, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_1 :
    lm6HiB13c0_odBoxOk 13 ⟨57, 59, 4, 26, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_2 :
    lm6HiB13c0_odBoxOk 13 ⟨59, 60, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_3 :
    lm6HiB13c0_odBoxOk 13 ⟨60, 61, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_4 :
    lm6HiB13c0_odBoxOk 13 ⟨61, 63, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_5 :
    lm6HiB13c0_odBoxOk 13 ⟨63, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_6 :
    lm6HiB13c0_odBoxOk 13 ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_7 :
    lm6HiB13c0_odBoxOk 13 ⟨67, 71, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_8 :
    lm6HiB13c0_odBoxOk 13 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_9 :
    lm6HiB13c0_odBoxOk 13 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_10 :
    lm6HiB13c0_odBoxOk 13 ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_11 :
    lm6HiB13c0_odBoxOk 13 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_12 :
    lm6HiB13c0_odBoxOk 13 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_13 :
    lm6HiB13c0_odBoxOk 13 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_14 :
    lm6HiB13c0_odBoxOk 13 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_15 :
    lm6HiB13c0_odBoxOk 13 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_16 :
    lm6HiB13c0_odBoxOk 13 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od13_17 :
    lm6HiB13c0_odBoxOk 13 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 13
      40 1 14 1 lm6HiB13c0_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od14_0 :
    lm6HiB13c0_odBoxOk 14 ⟨30, 31, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_1 :
    lm6HiB13c0_odBoxOk 14 ⟨62, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_2 :
    lm6HiB13c0_odBoxOk 14 ⟨63, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_3 :
    lm6HiB13c0_odBoxOk 14 ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_4 :
    lm6HiB13c0_odBoxOk 14 ⟨67, 71, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_5 :
    lm6HiB13c0_odBoxOk 14 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_6 :
    lm6HiB13c0_odBoxOk 14 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_7 :
    lm6HiB13c0_odBoxOk 14 ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_8 :
    lm6HiB13c0_odBoxOk 14 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_9 :
    lm6HiB13c0_odBoxOk 14 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_10 :
    lm6HiB13c0_odBoxOk 14 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_11 :
    lm6HiB13c0_odBoxOk 14 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_12 :
    lm6HiB13c0_odBoxOk 14 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_13 :
    lm6HiB13c0_odBoxOk 14 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od14_14 :
    lm6HiB13c0_odBoxOk 14 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 14
      40 1 15 1 lm6HiB13c0_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od14_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od15_0 :
    lm6HiB13c0_odBoxOk 15 ⟨32, 33, 2, 24, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_1 :
    lm6HiB13c0_odBoxOk 15 ⟨66, 67, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_2 :
    lm6HiB13c0_odBoxOk 15 ⟨67, 68, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_3 :
    lm6HiB13c0_odBoxOk 15 ⟨34, 35, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_4 :
    lm6HiB13c0_odBoxOk 15 ⟨35, 36, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_5 :
    lm6HiB13c0_odBoxOk 15 ⟨36, 37, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_6 :
    lm6HiB13c0_odBoxOk 15 ⟨37, 39, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_7 :
    lm6HiB13c0_odBoxOk 15 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_8 :
    lm6HiB13c0_odBoxOk 15 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_9 :
    lm6HiB13c0_odBoxOk 15 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_10 :
    lm6HiB13c0_odBoxOk 15 ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_11 :
    lm6HiB13c0_odBoxOk 15 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_12 :
    lm6HiB13c0_odBoxOk 15 ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_13 :
    lm6HiB13c0_odBoxOk 15 ⟨59, 67, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_14 :
    lm6HiB13c0_odBoxOk 15 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od15_15 :
    lm6HiB13c0_odBoxOk 15 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 15
      40 1 16 1 lm6HiB13c0_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od15_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od16_0 :
    lm6HiB13c0_odBoxOk 16 ⟨34, 35, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_1 :
    lm6HiB13c0_odBoxOk 16 ⟨70, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_2 :
    lm6HiB13c0_odBoxOk 16 ⟨71, 73, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_3 :
    lm6HiB13c0_odBoxOk 16 ⟨73, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_4 :
    lm6HiB13c0_odBoxOk 16 ⟨75, 79, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_5 :
    lm6HiB13c0_odBoxOk 16 ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_6 :
    lm6HiB13c0_odBoxOk 16 ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_7 :
    lm6HiB13c0_odBoxOk 16 ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_8 :
    lm6HiB13c0_odBoxOk 16 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_9 :
    lm6HiB13c0_odBoxOk 16 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_10 :
    lm6HiB13c0_odBoxOk 16 ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_11 :
    lm6HiB13c0_odBoxOk 16 ⟨119, 135, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_12 :
    lm6HiB13c0_odBoxOk 16 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od16_13 :
    lm6HiB13c0_odBoxOk 16 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 16
      40 1 17 1 lm6HiB13c0_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od17_0 :
    lm6HiB13c0_odBoxOk 17 ⟨36, 37, 2, 22, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_1 :
    lm6HiB13c0_odBoxOk 17 ⟨74, 75, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_2 :
    lm6HiB13c0_odBoxOk 17 ⟨75, 76, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_3 :
    lm6HiB13c0_odBoxOk 17 ⟨38, 39, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_4 :
    lm6HiB13c0_odBoxOk 17 ⟨39, 40, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_5 :
    lm6HiB13c0_odBoxOk 17 ⟨40, 41, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_6 :
    lm6HiB13c0_odBoxOk 17 ⟨41, 43, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_7 :
    lm6HiB13c0_odBoxOk 17 ⟨43, 45, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_8 :
    lm6HiB13c0_odBoxOk 17 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_9 :
    lm6HiB13c0_odBoxOk 17 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_10 :
    lm6HiB13c0_odBoxOk 17 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_11 :
    lm6HiB13c0_odBoxOk 17 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_12 :
    lm6HiB13c0_odBoxOk 17 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_13 :
    lm6HiB13c0_odBoxOk 17 ⟨63, 71, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_14 :
    lm6HiB13c0_odBoxOk 17 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od17_15 :
    lm6HiB13c0_odBoxOk 17 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 17
      40 1 18 1 lm6HiB13c0_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od17_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od18_0 :
    lm6HiB13c0_odBoxOk 18 ⟨38, 39, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_1 :
    lm6HiB13c0_odBoxOk 18 ⟨78, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_2 :
    lm6HiB13c0_odBoxOk 18 ⟨79, 81, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_3 :
    lm6HiB13c0_odBoxOk 18 ⟨81, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_4 :
    lm6HiB13c0_odBoxOk 18 ⟨83, 87, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_5 :
    lm6HiB13c0_odBoxOk 18 ⟨87, 91, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_6 :
    lm6HiB13c0_odBoxOk 18 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_7 :
    lm6HiB13c0_odBoxOk 18 ⟨95, 103, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_8 :
    lm6HiB13c0_odBoxOk 18 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_9 :
    lm6HiB13c0_odBoxOk 18 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_10 :
    lm6HiB13c0_odBoxOk 18 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_11 :
    lm6HiB13c0_odBoxOk 18 ⟨127, 143, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_12 :
    lm6HiB13c0_odBoxOk 18 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od18_13 :
    lm6HiB13c0_odBoxOk 18 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 18
      40 1 19 1 lm6HiB13c0_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od18_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od19_0 :
    lm6HiB13c0_odBoxOk 19 ⟨40, 41, 2, 20, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_1 :
    lm6HiB13c0_odBoxOk 19 ⟨82, 83, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_2 :
    lm6HiB13c0_odBoxOk 19 ⟨83, 84, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_3 :
    lm6HiB13c0_odBoxOk 19 ⟨42, 43, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_4 :
    lm6HiB13c0_odBoxOk 19 ⟨43, 44, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_5 :
    lm6HiB13c0_odBoxOk 19 ⟨44, 45, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_6 :
    lm6HiB13c0_odBoxOk 19 ⟨45, 47, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_7 :
    lm6HiB13c0_odBoxOk 19 ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_8 :
    lm6HiB13c0_odBoxOk 19 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_9 :
    lm6HiB13c0_odBoxOk 19 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_10 :
    lm6HiB13c0_odBoxOk 19 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_11 :
    lm6HiB13c0_odBoxOk 19 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_12 :
    lm6HiB13c0_odBoxOk 19 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_13 :
    lm6HiB13c0_odBoxOk 19 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od19_14 :
    lm6HiB13c0_odBoxOk 19 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 19
      40 1 20 1 lm6HiB13c0_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od19_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od20_0 :
    lm6HiB13c0_odBoxOk 20 ⟨42, 43, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_1 :
    lm6HiB13c0_odBoxOk 20 ⟨86, 87, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_2 :
    lm6HiB13c0_odBoxOk 20 ⟨87, 89, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_3 :
    lm6HiB13c0_odBoxOk 20 ⟨89, 91, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_4 :
    lm6HiB13c0_odBoxOk 20 ⟨91, 95, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_5 :
    lm6HiB13c0_odBoxOk 20 ⟨95, 99, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_6 :
    lm6HiB13c0_odBoxOk 20 ⟨99, 103, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_7 :
    lm6HiB13c0_odBoxOk 20 ⟨103, 111, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_8 :
    lm6HiB13c0_odBoxOk 20 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_9 :
    lm6HiB13c0_odBoxOk 20 ⟨119, 127, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_10 :
    lm6HiB13c0_odBoxOk 20 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_11 :
    lm6HiB13c0_odBoxOk 20 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od20_12 :
    lm6HiB13c0_odBoxOk 20 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 20
      40 1 21 1 lm6HiB13c0_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od20_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c0_od21_0 :
    lm6HiB13c0_odBoxOk 21 ⟨44, 45, 2, 18, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_1 :
    lm6HiB13c0_odBoxOk 21 ⟨90, 91, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_2 :
    lm6HiB13c0_odBoxOk 21 ⟨91, 93, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_3 :
    lm6HiB13c0_odBoxOk 21 ⟨93, 95, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_4 :
    lm6HiB13c0_odBoxOk 21 ⟨95, 97, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_5 :
    lm6HiB13c0_odBoxOk 21 ⟨97, 101, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_6 :
    lm6HiB13c0_odBoxOk 21 ⟨101, 105, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_7 :
    lm6HiB13c0_odBoxOk 21 ⟨105, 109, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_8 :
    lm6HiB13c0_odBoxOk 21 ⟨109, 117, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_9 :
    lm6HiB13c0_odBoxOk 21 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_10 :
    lm6HiB13c0_odBoxOk 21 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_11 :
    lm6HiB13c0_odBoxOk 21 ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_12 :
    lm6HiB13c0_odBoxOk 21 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c0_od21_13 :
    lm6HiB13c0_odBoxOk 21 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13c0_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c0_pPos lm6HiB13c0_pNeg
      lm6HiB13c0_pPosCol lm6HiB13c0_pNegCol 16504 16524 38325 38400 32000 21
      40 1 22 1 lm6HiB13c0_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c0_od21_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
