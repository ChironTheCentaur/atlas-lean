/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 11 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [54..60]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp54_0 :
    ltS32_boxOk 54 ⟨440, 441, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_1 :
    ltS32_boxOk 54 ⟨441, 443, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_2 :
    ltS32_boxOk 54 ⟨443, 445, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_3 :
    ltS32_boxOk 54 ⟨445, 447, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_4 :
    ltS32_boxOk 54 ⟨447, 449, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_5 :
    ltS32_boxOk 54 ⟨449, 451, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_6 :
    ltS32_boxOk 54 ⟨451, 453, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_7 :
    ltS32_boxOk 54 ⟨453, 455, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_8 :
    ltS32_boxOk 54 ⟨455, 459, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_9 :
    ltS32_boxOk 54 ⟨459, 463, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_10 :
    ltS32_boxOk 54 ⟨463, 467, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_11 :
    ltS32_boxOk 54 ⟨467, 471, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_12 :
    ltS32_boxOk 54 ⟨471, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_13 :
    ltS32_boxOk 54 ⟨475, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_14 :
    ltS32_boxOk 54 ⟨479, 483, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_15 :
    ltS32_boxOk 54 ⟨483, 487, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_16 :
    ltS32_boxOk 54 ⟨487, 491, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_17 :
    ltS32_boxOk 54 ⟨491, 495, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_18 :
    ltS32_boxOk 54 ⟨495, 499, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_19 :
    ltS32_boxOk 54 ⟨499, 503, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_20 :
    ltS32_boxOk 54 ⟨503, 507, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_21 :
    ltS32_boxOk 54 ⟨507, 511, 8, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_22 :
    ltS32_boxOk 54 ⟨511, 515, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_23 :
    ltS32_boxOk 54 ⟨515, 519, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_24 :
    ltS32_boxOk 54 ⟨519, 523, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_25 :
    ltS32_boxOk 54 ⟨523, 527, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_26 :
    ltS32_boxOk 54 ⟨527, 531, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_27 :
    ltS32_boxOk 54 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_28 :
    ltS32_boxOk 54 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_29 :
    ltS32_boxOk 54 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_30 :
    ltS32_boxOk 54 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_31 :
    ltS32_boxOk 54 ⟨547, 555, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_32 :
    ltS32_boxOk 54 ⟨555, 563, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_33 :
    ltS32_boxOk 54 ⟨1126, 1139, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp54_34 :
    ltS32_boxOk 54 ⟨1139, 1152, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      54 72 1 55 1 ltS32_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp54_34 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp56_0 :
    ltS32_boxOk 56 ⟨456, 457, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_1 :
    ltS32_boxOk 56 ⟨457, 459, 8, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_2 :
    ltS32_boxOk 56 ⟨459, 461, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_3 :
    ltS32_boxOk 56 ⟨461, 463, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_4 :
    ltS32_boxOk 56 ⟨463, 465, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_5 :
    ltS32_boxOk 56 ⟨465, 467, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_6 :
    ltS32_boxOk 56 ⟨467, 469, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_7 :
    ltS32_boxOk 56 ⟨469, 471, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_8 :
    ltS32_boxOk 56 ⟨471, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_9 :
    ltS32_boxOk 56 ⟨475, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_10 :
    ltS32_boxOk 56 ⟨479, 483, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_11 :
    ltS32_boxOk 56 ⟨483, 487, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_12 :
    ltS32_boxOk 56 ⟨487, 491, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_13 :
    ltS32_boxOk 56 ⟨491, 495, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_14 :
    ltS32_boxOk 56 ⟨495, 499, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_15 :
    ltS32_boxOk 56 ⟨499, 503, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_16 :
    ltS32_boxOk 56 ⟨503, 507, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_17 :
    ltS32_boxOk 56 ⟨507, 511, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_18 :
    ltS32_boxOk 56 ⟨511, 515, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_19 :
    ltS32_boxOk 56 ⟨515, 519, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_20 :
    ltS32_boxOk 56 ⟨519, 523, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_21 :
    ltS32_boxOk 56 ⟨523, 527, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_22 :
    ltS32_boxOk 56 ⟨527, 531, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_23 :
    ltS32_boxOk 56 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_24 :
    ltS32_boxOk 56 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_25 :
    ltS32_boxOk 56 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_26 :
    ltS32_boxOk 56 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_27 :
    ltS32_boxOk 56 ⟨547, 551, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_28 :
    ltS32_boxOk 56 ⟨551, 555, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_29 :
    ltS32_boxOk 56 ⟨555, 559, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_30 :
    ltS32_boxOk 56 ⟨559, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_31 :
    ltS32_boxOk 56 ⟨563, 567, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_32 :
    ltS32_boxOk 56 ⟨567, 575, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp56_33 :
    ltS32_boxOk 56 ⟨575, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      56 72 1 57 1 ltS32_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp56_33 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp58_0 :
    ltS32_boxOk 58 ⟨472, 473, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_1 :
    ltS32_boxOk 58 ⟨473, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_2 :
    ltS32_boxOk 58 ⟨475, 477, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_3 :
    ltS32_boxOk 58 ⟨477, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_4 :
    ltS32_boxOk 58 ⟨479, 481, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_5 :
    ltS32_boxOk 58 ⟨481, 483, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_6 :
    ltS32_boxOk 58 ⟨483, 485, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_7 :
    ltS32_boxOk 58 ⟨485, 487, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_8 :
    ltS32_boxOk 58 ⟨487, 491, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_9 :
    ltS32_boxOk 58 ⟨491, 495, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_10 :
    ltS32_boxOk 58 ⟨495, 499, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_11 :
    ltS32_boxOk 58 ⟨499, 503, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_12 :
    ltS32_boxOk 58 ⟨503, 507, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_13 :
    ltS32_boxOk 58 ⟨507, 511, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_14 :
    ltS32_boxOk 58 ⟨511, 515, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_15 :
    ltS32_boxOk 58 ⟨515, 519, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_16 :
    ltS32_boxOk 58 ⟨519, 523, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_17 :
    ltS32_boxOk 58 ⟨523, 527, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_18 :
    ltS32_boxOk 58 ⟨527, 531, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_19 :
    ltS32_boxOk 58 ⟨531, 535, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_20 :
    ltS32_boxOk 58 ⟨535, 539, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_21 :
    ltS32_boxOk 58 ⟨539, 543, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_22 :
    ltS32_boxOk 58 ⟨543, 547, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_23 :
    ltS32_boxOk 58 ⟨547, 551, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_24 :
    ltS32_boxOk 58 ⟨551, 555, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_25 :
    ltS32_boxOk 58 ⟨555, 559, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_26 :
    ltS32_boxOk 58 ⟨559, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_27 :
    ltS32_boxOk 58 ⟨563, 567, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_28 :
    ltS32_boxOk 58 ⟨567, 571, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp58_29 :
    ltS32_boxOk 58 ⟨571, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      58 72 1 59 1 ltS32_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp58_29 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp60_0 :
    ltS32_boxOk 60 ⟨488, 489, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_1 :
    ltS32_boxOk 60 ⟨489, 491, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_2 :
    ltS32_boxOk 60 ⟨491, 493, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_3 :
    ltS32_boxOk 60 ⟨493, 495, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_4 :
    ltS32_boxOk 60 ⟨495, 497, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_5 :
    ltS32_boxOk 60 ⟨497, 499, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_6 :
    ltS32_boxOk 60 ⟨499, 501, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_7 :
    ltS32_boxOk 60 ⟨501, 503, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_8 :
    ltS32_boxOk 60 ⟨503, 507, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_9 :
    ltS32_boxOk 60 ⟨507, 511, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_10 :
    ltS32_boxOk 60 ⟨511, 515, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_11 :
    ltS32_boxOk 60 ⟨515, 519, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_12 :
    ltS32_boxOk 60 ⟨519, 523, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_13 :
    ltS32_boxOk 60 ⟨523, 527, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_14 :
    ltS32_boxOk 60 ⟨527, 531, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_15 :
    ltS32_boxOk 60 ⟨531, 535, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_16 :
    ltS32_boxOk 60 ⟨535, 539, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_17 :
    ltS32_boxOk 60 ⟨539, 543, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_18 :
    ltS32_boxOk 60 ⟨543, 547, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_19 :
    ltS32_boxOk 60 ⟨547, 551, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_20 :
    ltS32_boxOk 60 ⟨551, 555, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_21 :
    ltS32_boxOk 60 ⟨555, 559, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_22 :
    ltS32_boxOk 60 ⟨559, 563, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_23 :
    ltS32_boxOk 60 ⟨563, 567, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_24 :
    ltS32_boxOk 60 ⟨567, 571, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp60_25 :
    ltS32_boxOk 60 ⟨571, 576, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS32_sp60_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      60 72 1 61 1 ltS32_sp60_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp60_25 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
