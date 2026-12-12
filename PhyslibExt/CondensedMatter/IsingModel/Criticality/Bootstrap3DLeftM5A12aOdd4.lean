/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A12aCore

/-!
# Mixed Odd Chunk 4 for `[0.5105,0.512]x[1.18,1.185]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..18]` for `m5a_12a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_12a_od7_0 :
    m5a_12a_odBoxOk 7
      ⟨32, 33, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_1 :
    m5a_12a_odBoxOk 7
      ⟨33, 34, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_2 :
    m5a_12a_odBoxOk 7
      ⟨68, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_3 :
    m5a_12a_odBoxOk 7
      ⟨69, 70, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_4 :
    m5a_12a_odBoxOk 7
      ⟨35, 36, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_5 :
    m5a_12a_odBoxOk 7
      ⟨36, 37, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_6 :
    m5a_12a_odBoxOk 7
      ⟨37, 38, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_7 :
    m5a_12a_odBoxOk 7
      ⟨19, 20, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_8 :
    m5a_12a_odBoxOk 7
      ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_9 :
    m5a_12a_odBoxOk 7
      ⟨21, 22, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_10 :
    m5a_12a_odBoxOk 7
      ⟨22, 23, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_11 :
    m5a_12a_odBoxOk 7
      ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_12 :
    m5a_12a_odBoxOk 7
      ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_13 :
    m5a_12a_odBoxOk 7
      ⟨25, 27, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_14 :
    m5a_12a_odBoxOk 7
      ⟨27, 29, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_15 :
    m5a_12a_odBoxOk 7
      ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_16 :
    m5a_12a_odBoxOk 7
      ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_17 :
    m5a_12a_odBoxOk 7
      ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_18 :
    m5a_12a_odBoxOk 7
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_19 :
    m5a_12a_odBoxOk 7
      ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_20 :
    m5a_12a_odBoxOk 7
      ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_21 :
    m5a_12a_odBoxOk 7
      ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_22 :
    m5a_12a_odBoxOk 7
      ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_23 :
    m5a_12a_odBoxOk 7
      ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_24 :
    m5a_12a_odBoxOk 7
      ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_25 :
    m5a_12a_odBoxOk 7
      ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_26 :
    m5a_12a_odBoxOk 7
      ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od7_27 :
    m5a_12a_odBoxOk 7
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 7
      40 1 8 1 m5a_12a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od8_0 :
    m5a_12a_odBoxOk 8
      ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_1 :
    m5a_12a_odBoxOk 8
      ⟨37, 38, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_2 :
    m5a_12a_odBoxOk 8
      ⟨76, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_3 :
    m5a_12a_odBoxOk 8
      ⟨77, 79, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_4 :
    m5a_12a_odBoxOk 8
      ⟨79, 81, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_5 :
    m5a_12a_odBoxOk 8
      ⟨81, 83, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_6 :
    m5a_12a_odBoxOk 8
      ⟨83, 85, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_7 :
    m5a_12a_odBoxOk 8
      ⟨85, 89, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_8 :
    m5a_12a_odBoxOk 8
      ⟨89, 93, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_9 :
    m5a_12a_odBoxOk 8
      ⟨93, 97, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_10 :
    m5a_12a_odBoxOk 8
      ⟨97, 101, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_11 :
    m5a_12a_odBoxOk 8
      ⟨101, 105, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_12 :
    m5a_12a_odBoxOk 8
      ⟨105, 109, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_13 :
    m5a_12a_odBoxOk 8
      ⟨109, 117, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_14 :
    m5a_12a_odBoxOk 8
      ⟨117, 125, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_15 :
    m5a_12a_odBoxOk 8
      ⟨125, 133, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_16 :
    m5a_12a_odBoxOk 8
      ⟨133, 141, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_17 :
    m5a_12a_odBoxOk 8
      ⟨141, 149, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_18 :
    m5a_12a_odBoxOk 8
      ⟨149, 157, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_19 :
    m5a_12a_odBoxOk 8
      ⟨157, 165, 8, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_20 :
    m5a_12a_odBoxOk 8
      ⟨165, 173, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_21 :
    m5a_12a_odBoxOk 8
      ⟨173, 189, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_22 :
    m5a_12a_odBoxOk 8
      ⟨189, 205, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_23 :
    m5a_12a_odBoxOk 8
      ⟨205, 221, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_24 :
    m5a_12a_odBoxOk 8
      ⟨221, 237, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_25 :
    m5a_12a_odBoxOk 8
      ⟨237, 253, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_26 :
    m5a_12a_odBoxOk 8
      ⟨253, 269, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_27 :
    m5a_12a_odBoxOk 8
      ⟨269, 285, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_28 :
    m5a_12a_odBoxOk 8
      ⟨285, 301, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od8_29 :
    m5a_12a_odBoxOk 8
      ⟨301, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 8
      40 1 9 1 m5a_12a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od8_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od9_0 :
    m5a_12a_odBoxOk 9
      ⟨40, 41, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_1 :
    m5a_12a_odBoxOk 9
      ⟨41, 42, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_2 :
    m5a_12a_odBoxOk 9
      ⟨42, 43, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_3 :
    m5a_12a_odBoxOk 9
      ⟨43, 44, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_4 :
    m5a_12a_odBoxOk 9
      ⟨22, 23, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_5 :
    m5a_12a_odBoxOk 9
      ⟨23, 24, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_6 :
    m5a_12a_odBoxOk 9
      ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_7 :
    m5a_12a_odBoxOk 9
      ⟨25, 26, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_8 :
    m5a_12a_odBoxOk 9
      ⟨13, 14, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_9 :
    m5a_12a_odBoxOk 9
      ⟨14, 15, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_10 :
    m5a_12a_odBoxOk 9
      ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_11 :
    m5a_12a_odBoxOk 9
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_12 :
    m5a_12a_odBoxOk 9
      ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_13 :
    m5a_12a_odBoxOk 9
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_14 :
    m5a_12a_odBoxOk 9
      ⟨19, 21, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_15 :
    m5a_12a_odBoxOk 9
      ⟨21, 23, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_16 :
    m5a_12a_odBoxOk 9
      ⟨23, 25, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_17 :
    m5a_12a_odBoxOk 9
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_18 :
    m5a_12a_odBoxOk 9
      ⟨27, 29, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_19 :
    m5a_12a_odBoxOk 9
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_20 :
    m5a_12a_odBoxOk 9
      ⟨31, 35, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_21 :
    m5a_12a_odBoxOk 9
      ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od9_22 :
    m5a_12a_odBoxOk 9
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 9
      40 1 10 1 m5a_12a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od10_0 :
    m5a_12a_odBoxOk 10
      ⟨44, 45, 4, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_1 :
    m5a_12a_odBoxOk 10
      ⟨45, 46, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_2 :
    m5a_12a_odBoxOk 10
      ⟨46, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_3 :
    m5a_12a_odBoxOk 10
      ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_4 :
    m5a_12a_odBoxOk 10
      ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_5 :
    m5a_12a_odBoxOk 10
      ⟨49, 50, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_6 :
    m5a_12a_odBoxOk 10
      ⟨25, 26, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_7 :
    m5a_12a_odBoxOk 10
      ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_8 :
    m5a_12a_odBoxOk 10
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_9 :
    m5a_12a_odBoxOk 10
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_10 :
    m5a_12a_odBoxOk 10
      ⟨29, 30, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_11 :
    m5a_12a_odBoxOk 10
      ⟨15, 16, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_12 :
    m5a_12a_odBoxOk 10
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_13 :
    m5a_12a_odBoxOk 10
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_14 :
    m5a_12a_odBoxOk 10
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_15 :
    m5a_12a_odBoxOk 10
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_16 :
    m5a_12a_odBoxOk 10
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_17 :
    m5a_12a_odBoxOk 10
      ⟨21, 22, 1, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_18 :
    m5a_12a_odBoxOk 10
      ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_19 :
    m5a_12a_odBoxOk 10
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_20 :
    m5a_12a_odBoxOk 10
      ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_21 :
    m5a_12a_odBoxOk 10
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_22 :
    m5a_12a_odBoxOk 10
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_23 :
    m5a_12a_odBoxOk 10
      ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_24 :
    m5a_12a_odBoxOk 10
      ⟨34, 36, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_25 :
    m5a_12a_odBoxOk 10
      ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od10_26 :
    m5a_12a_odBoxOk 10
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 10
      40 1 11 1 m5a_12a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od10_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od11_0 :
    m5a_12a_odBoxOk 11
      ⟨48, 49, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_1 :
    m5a_12a_odBoxOk 11
      ⟨49, 50, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_2 :
    m5a_12a_odBoxOk 11
      ⟨50, 51, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_3 :
    m5a_12a_odBoxOk 11
      ⟨51, 52, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_4 :
    m5a_12a_odBoxOk 11
      ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_5 :
    m5a_12a_odBoxOk 11
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_6 :
    m5a_12a_odBoxOk 11
      ⟨14, 15, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_7 :
    m5a_12a_odBoxOk 11
      ⟨15, 16, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_8 :
    m5a_12a_odBoxOk 11
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_9 :
    m5a_12a_odBoxOk 11
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_10 :
    m5a_12a_odBoxOk 11
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_11 :
    m5a_12a_odBoxOk 11
      ⟨19, 21, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_12 :
    m5a_12a_odBoxOk 11
      ⟨21, 23, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_13 :
    m5a_12a_odBoxOk 11
      ⟨23, 25, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_14 :
    m5a_12a_odBoxOk 11
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_15 :
    m5a_12a_odBoxOk 11
      ⟨27, 29, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_16 :
    m5a_12a_odBoxOk 11
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_17 :
    m5a_12a_odBoxOk 11
      ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_18 :
    m5a_12a_odBoxOk 11
      ⟨33, 37, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od11_19 :
    m5a_12a_odBoxOk 11
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 11
      40 1 12 1 m5a_12a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od11_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od12_0 :
    m5a_12a_odBoxOk 12
      ⟨26, 27, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_1 :
    m5a_12a_odBoxOk 12
      ⟨54, 55, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_2 :
    m5a_12a_odBoxOk 12
      ⟨55, 57, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_3 :
    m5a_12a_odBoxOk 12
      ⟨57, 59, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_4 :
    m5a_12a_odBoxOk 12
      ⟨59, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_5 :
    m5a_12a_odBoxOk 12
      ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_6 :
    m5a_12a_odBoxOk 12
      ⟨63, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_7 :
    m5a_12a_odBoxOk 12
      ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_8 :
    m5a_12a_odBoxOk 12
      ⟨67, 71, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_9 :
    m5a_12a_odBoxOk 12
      ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_10 :
    m5a_12a_odBoxOk 12
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_11 :
    m5a_12a_odBoxOk 12
      ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_12 :
    m5a_12a_odBoxOk 12
      ⟨83, 87, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_13 :
    m5a_12a_odBoxOk 12
      ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_14 :
    m5a_12a_odBoxOk 12
      ⟨91, 99, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_15 :
    m5a_12a_odBoxOk 12
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_16 :
    m5a_12a_odBoxOk 12
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_17 :
    m5a_12a_odBoxOk 12
      ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_18 :
    m5a_12a_odBoxOk 12
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_19 :
    m5a_12a_odBoxOk 12
      ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_20 :
    m5a_12a_odBoxOk 12
      ⟨139, 147, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od12_21 :
    m5a_12a_odBoxOk 12
      ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 12
      40 1 13 1 m5a_12a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od12_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od13_0 :
    m5a_12a_odBoxOk 13
      ⟨56, 57, 4, 26, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_1 :
    m5a_12a_odBoxOk 13
      ⟨57, 58, 4, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_2 :
    m5a_12a_odBoxOk 13
      ⟨58, 59, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_3 :
    m5a_12a_odBoxOk 13
      ⟨59, 61, 4, 26, 14, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_4 :
    m5a_12a_odBoxOk 13
      ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_5 :
    m5a_12a_odBoxOk 13
      ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_6 :
    m5a_12a_odBoxOk 13
      ⟨67, 71, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_7 :
    m5a_12a_odBoxOk 13
      ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_8 :
    m5a_12a_odBoxOk 13
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_9 :
    m5a_12a_odBoxOk 13
      ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_10 :
    m5a_12a_odBoxOk 13
      ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_11 :
    m5a_12a_odBoxOk 13
      ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_12 :
    m5a_12a_odBoxOk 13
      ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_13 :
    m5a_12a_odBoxOk 13
      ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_14 :
    m5a_12a_odBoxOk 13
      ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_15 :
    m5a_12a_odBoxOk 13
      ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_16 :
    m5a_12a_odBoxOk 13
      ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od13_17 :
    m5a_12a_odBoxOk 13
      ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 13
      40 1 14 1 m5a_12a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od14_0 :
    m5a_12a_odBoxOk 14
      ⟨30, 31, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_1 :
    m5a_12a_odBoxOk 14
      ⟨62, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_2 :
    m5a_12a_odBoxOk 14
      ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_3 :
    m5a_12a_odBoxOk 14
      ⟨65, 67, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_4 :
    m5a_12a_odBoxOk 14
      ⟨67, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_5 :
    m5a_12a_odBoxOk 14
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_6 :
    m5a_12a_odBoxOk 14
      ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_7 :
    m5a_12a_odBoxOk 14
      ⟨73, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_8 :
    m5a_12a_odBoxOk 14
      ⟨75, 79, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_9 :
    m5a_12a_odBoxOk 14
      ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_10 :
    m5a_12a_odBoxOk 14
      ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_11 :
    m5a_12a_odBoxOk 14
      ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_12 :
    m5a_12a_odBoxOk 14
      ⟨91, 95, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_13 :
    m5a_12a_odBoxOk 14
      ⟨95, 99, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_14 :
    m5a_12a_odBoxOk 14
      ⟨99, 107, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_15 :
    m5a_12a_odBoxOk 14
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_16 :
    m5a_12a_odBoxOk 14
      ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_17 :
    m5a_12a_odBoxOk 14
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_18 :
    m5a_12a_odBoxOk 14
      ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_19 :
    m5a_12a_odBoxOk 14
      ⟨139, 147, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od14_20 :
    m5a_12a_odBoxOk 14
      ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 14
      40 1 15 1 m5a_12a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od14_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od15_0 :
    m5a_12a_odBoxOk 15
      ⟨64, 65, 4, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_1 :
    m5a_12a_odBoxOk 15
      ⟨65, 67, 4, 24, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_2 :
    m5a_12a_odBoxOk 15
      ⟨67, 69, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_3 :
    m5a_12a_odBoxOk 15
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_4 :
    m5a_12a_odBoxOk 15
      ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_5 :
    m5a_12a_odBoxOk 15
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_6 :
    m5a_12a_odBoxOk 15
      ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_7 :
    m5a_12a_odBoxOk 15
      ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_8 :
    m5a_12a_odBoxOk 15
      ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_9 :
    m5a_12a_odBoxOk 15
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_10 :
    m5a_12a_odBoxOk 15
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_11 :
    m5a_12a_odBoxOk 15
      ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_12 :
    m5a_12a_odBoxOk 15
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_13 :
    m5a_12a_odBoxOk 15
      ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od15_14 :
    m5a_12a_odBoxOk 15
      ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 15
      40 1 16 1 m5a_12a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od16_0 :
    m5a_12a_odBoxOk 16
      ⟨34, 35, 2, 23, 5, 3, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_1 :
    m5a_12a_odBoxOk 16
      ⟨35, 36, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_2 :
    m5a_12a_odBoxOk 16
      ⟨36, 37, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_3 :
    m5a_12a_odBoxOk 16
      ⟨37, 38, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_4 :
    m5a_12a_odBoxOk 16
      ⟨38, 39, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_5 :
    m5a_12a_odBoxOk 16
      ⟨39, 40, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_6 :
    m5a_12a_odBoxOk 16
      ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_7 :
    m5a_12a_odBoxOk 16
      ⟨41, 43, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_8 :
    m5a_12a_odBoxOk 16
      ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_9 :
    m5a_12a_odBoxOk 16
      ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_10 :
    m5a_12a_odBoxOk 16
      ⟨47, 49, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_11 :
    m5a_12a_odBoxOk 16
      ⟨49, 51, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_12 :
    m5a_12a_odBoxOk 16
      ⟨51, 55, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_13 :
    m5a_12a_odBoxOk 16
      ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_14 :
    m5a_12a_odBoxOk 16
      ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_15 :
    m5a_12a_odBoxOk 16
      ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_16 :
    m5a_12a_odBoxOk 16
      ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_17 :
    m5a_12a_odBoxOk 16
      ⟨71, 75, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od16_18 :
    m5a_12a_odBoxOk 16
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 16
      40 1 17 1 m5a_12a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od16_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od17_0 :
    m5a_12a_odBoxOk 17
      ⟨72, 73, 4, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_1 :
    m5a_12a_odBoxOk 17
      ⟨73, 75, 4, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_2 :
    m5a_12a_odBoxOk 17
      ⟨75, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_3 :
    m5a_12a_odBoxOk 17
      ⟨77, 81, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_4 :
    m5a_12a_odBoxOk 17
      ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_5 :
    m5a_12a_odBoxOk 17
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_6 :
    m5a_12a_odBoxOk 17
      ⟨89, 97, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_7 :
    m5a_12a_odBoxOk 17
      ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_8 :
    m5a_12a_odBoxOk 17
      ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_9 :
    m5a_12a_odBoxOk 17
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_10 :
    m5a_12a_odBoxOk 17
      ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_11 :
    m5a_12a_odBoxOk 17
      ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_12 :
    m5a_12a_odBoxOk 17
      ⟨137, 153, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od17_13 :
    m5a_12a_odBoxOk 17
      ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 17
      40 1 18 1 m5a_12a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od18_0 :
    m5a_12a_odBoxOk 18
      ⟨38, 39, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_1 :
    m5a_12a_odBoxOk 18
      ⟨39, 40, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_2 :
    m5a_12a_odBoxOk 18
      ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_3 :
    m5a_12a_odBoxOk 18
      ⟨41, 42, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_4 :
    m5a_12a_odBoxOk 18
      ⟨42, 43, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_5 :
    m5a_12a_odBoxOk 18
      ⟨43, 44, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_6 :
    m5a_12a_odBoxOk 18
      ⟨22, 23, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_7 :
    m5a_12a_odBoxOk 18
      ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_8 :
    m5a_12a_odBoxOk 18
      ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_9 :
    m5a_12a_odBoxOk 18
      ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_10 :
    m5a_12a_odBoxOk 18
      ⟨26, 27, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_11 :
    m5a_12a_odBoxOk 18
      ⟨27, 29, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_12 :
    m5a_12a_odBoxOk 18
      ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_13 :
    m5a_12a_odBoxOk 18
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_14 :
    m5a_12a_odBoxOk 18
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_15 :
    m5a_12a_odBoxOk 18
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od18_16 :
    m5a_12a_odBoxOk 18
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 18
      40 1 19 1 m5a_12a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od18_16 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
