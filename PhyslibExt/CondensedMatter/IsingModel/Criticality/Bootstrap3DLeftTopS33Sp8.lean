/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 8 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [52..62]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp52_0 :
    ltS33_boxOk 52 ⟨424, 425, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_1 :
    ltS33_boxOk 52 ⟨425, 426, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_2 :
    ltS33_boxOk 52 ⟨213, 214, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_3 :
    ltS33_boxOk 52 ⟨214, 215, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_4 :
    ltS33_boxOk 52 ⟨215, 216, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_5 :
    ltS33_boxOk 52 ⟨216, 217, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_6 :
    ltS33_boxOk 52 ⟨217, 218, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_7 :
    ltS33_boxOk 52 ⟨218, 219, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_8 :
    ltS33_boxOk 52 ⟨219, 221, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_9 :
    ltS33_boxOk 52 ⟨221, 223, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_10 :
    ltS33_boxOk 52 ⟨223, 225, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_11 :
    ltS33_boxOk 52 ⟨225, 227, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_12 :
    ltS33_boxOk 52 ⟨227, 229, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_13 :
    ltS33_boxOk 52 ⟨229, 231, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_14 :
    ltS33_boxOk 52 ⟨231, 233, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_15 :
    ltS33_boxOk 52 ⟨233, 235, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_16 :
    ltS33_boxOk 52 ⟨235, 237, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_17 :
    ltS33_boxOk 52 ⟨237, 239, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_18 :
    ltS33_boxOk 52 ⟨239, 241, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_19 :
    ltS33_boxOk 52 ⟨241, 243, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_20 :
    ltS33_boxOk 52 ⟨243, 245, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_21 :
    ltS33_boxOk 52 ⟨245, 247, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_22 :
    ltS33_boxOk 52 ⟨247, 249, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_23 :
    ltS33_boxOk 52 ⟨249, 251, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_24 :
    ltS33_boxOk 52 ⟨251, 253, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_25 :
    ltS33_boxOk 52 ⟨253, 255, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_26 :
    ltS33_boxOk 52 ⟨255, 257, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_27 :
    ltS33_boxOk 52 ⟨257, 259, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_28 :
    ltS33_boxOk 52 ⟨259, 261, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_29 :
    ltS33_boxOk 52 ⟨261, 263, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_30 :
    ltS33_boxOk 52 ⟨263, 265, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_31 :
    ltS33_boxOk 52 ⟨265, 269, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_32 :
    ltS33_boxOk 52 ⟨269, 273, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_33 :
    ltS33_boxOk 52 ⟨273, 277, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_34 :
    ltS33_boxOk 52 ⟨277, 281, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_35 :
    ltS33_boxOk 52 ⟨562, 569, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp52_36 :
    ltS33_boxOk 52 ⟨569, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      52 72 1 53 1 ltS33_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp52_36 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp54_0 :
    ltS33_boxOk 54 ⟨440, 441, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_1 :
    ltS33_boxOk 54 ⟨441, 443, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_2 :
    ltS33_boxOk 54 ⟨443, 445, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_3 :
    ltS33_boxOk 54 ⟨445, 447, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_4 :
    ltS33_boxOk 54 ⟨447, 449, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_5 :
    ltS33_boxOk 54 ⟨449, 451, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_6 :
    ltS33_boxOk 54 ⟨451, 453, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_7 :
    ltS33_boxOk 54 ⟨453, 455, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_8 :
    ltS33_boxOk 54 ⟨455, 459, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_9 :
    ltS33_boxOk 54 ⟨459, 463, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_10 :
    ltS33_boxOk 54 ⟨463, 467, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_11 :
    ltS33_boxOk 54 ⟨467, 471, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_12 :
    ltS33_boxOk 54 ⟨471, 475, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_13 :
    ltS33_boxOk 54 ⟨475, 479, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_14 :
    ltS33_boxOk 54 ⟨479, 483, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_15 :
    ltS33_boxOk 54 ⟨483, 487, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_16 :
    ltS33_boxOk 54 ⟨487, 491, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_17 :
    ltS33_boxOk 54 ⟨491, 495, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_18 :
    ltS33_boxOk 54 ⟨495, 499, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_19 :
    ltS33_boxOk 54 ⟨499, 503, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_20 :
    ltS33_boxOk 54 ⟨503, 507, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_21 :
    ltS33_boxOk 54 ⟨507, 511, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_22 :
    ltS33_boxOk 54 ⟨511, 515, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_23 :
    ltS33_boxOk 54 ⟨515, 519, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_24 :
    ltS33_boxOk 54 ⟨519, 523, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_25 :
    ltS33_boxOk 54 ⟨523, 527, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_26 :
    ltS33_boxOk 54 ⟨527, 531, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_27 :
    ltS33_boxOk 54 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_28 :
    ltS33_boxOk 54 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_29 :
    ltS33_boxOk 54 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_30 :
    ltS33_boxOk 54 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_31 :
    ltS33_boxOk 54 ⟨547, 555, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_32 :
    ltS33_boxOk 54 ⟨555, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_33 :
    ltS33_boxOk 54 ⟨1126, 1139, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp54_34 :
    ltS33_boxOk 54 ⟨1139, 1152, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      54 72 1 55 1 ltS33_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp54_34 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp56_0 :
    ltS33_boxOk 56 ⟨456, 457, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_1 :
    ltS33_boxOk 56 ⟨457, 459, 8, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_2 :
    ltS33_boxOk 56 ⟨459, 461, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_3 :
    ltS33_boxOk 56 ⟨461, 463, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_4 :
    ltS33_boxOk 56 ⟨463, 465, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_5 :
    ltS33_boxOk 56 ⟨465, 467, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_6 :
    ltS33_boxOk 56 ⟨467, 469, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_7 :
    ltS33_boxOk 56 ⟨469, 471, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_8 :
    ltS33_boxOk 56 ⟨471, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_9 :
    ltS33_boxOk 56 ⟨475, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_10 :
    ltS33_boxOk 56 ⟨479, 483, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_11 :
    ltS33_boxOk 56 ⟨483, 487, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_12 :
    ltS33_boxOk 56 ⟨487, 491, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_13 :
    ltS33_boxOk 56 ⟨491, 495, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_14 :
    ltS33_boxOk 56 ⟨495, 499, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_15 :
    ltS33_boxOk 56 ⟨499, 503, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_16 :
    ltS33_boxOk 56 ⟨503, 507, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_17 :
    ltS33_boxOk 56 ⟨507, 511, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_18 :
    ltS33_boxOk 56 ⟨511, 515, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_19 :
    ltS33_boxOk 56 ⟨515, 519, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_20 :
    ltS33_boxOk 56 ⟨519, 523, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_21 :
    ltS33_boxOk 56 ⟨523, 527, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_22 :
    ltS33_boxOk 56 ⟨527, 531, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_23 :
    ltS33_boxOk 56 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_24 :
    ltS33_boxOk 56 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_25 :
    ltS33_boxOk 56 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_26 :
    ltS33_boxOk 56 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_27 :
    ltS33_boxOk 56 ⟨547, 551, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_28 :
    ltS33_boxOk 56 ⟨551, 555, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_29 :
    ltS33_boxOk 56 ⟨555, 559, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_30 :
    ltS33_boxOk 56 ⟨559, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_31 :
    ltS33_boxOk 56 ⟨563, 567, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_32 :
    ltS33_boxOk 56 ⟨567, 575, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp56_33 :
    ltS33_boxOk 56 ⟨575, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      56 72 1 57 1 ltS33_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp56_33 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp58_0 :
    ltS33_boxOk 58 ⟨472, 473, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_1 :
    ltS33_boxOk 58 ⟨473, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_2 :
    ltS33_boxOk 58 ⟨475, 477, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_3 :
    ltS33_boxOk 58 ⟨477, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_4 :
    ltS33_boxOk 58 ⟨479, 481, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_5 :
    ltS33_boxOk 58 ⟨481, 483, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_6 :
    ltS33_boxOk 58 ⟨483, 485, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_7 :
    ltS33_boxOk 58 ⟨485, 487, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_8 :
    ltS33_boxOk 58 ⟨487, 491, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_9 :
    ltS33_boxOk 58 ⟨491, 495, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_10 :
    ltS33_boxOk 58 ⟨495, 499, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_11 :
    ltS33_boxOk 58 ⟨499, 503, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_12 :
    ltS33_boxOk 58 ⟨503, 507, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_13 :
    ltS33_boxOk 58 ⟨507, 511, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_14 :
    ltS33_boxOk 58 ⟨511, 515, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_15 :
    ltS33_boxOk 58 ⟨515, 519, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_16 :
    ltS33_boxOk 58 ⟨519, 523, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_17 :
    ltS33_boxOk 58 ⟨523, 527, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_18 :
    ltS33_boxOk 58 ⟨527, 531, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_19 :
    ltS33_boxOk 58 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_20 :
    ltS33_boxOk 58 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_21 :
    ltS33_boxOk 58 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_22 :
    ltS33_boxOk 58 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_23 :
    ltS33_boxOk 58 ⟨547, 551, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_24 :
    ltS33_boxOk 58 ⟨551, 555, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_25 :
    ltS33_boxOk 58 ⟨555, 559, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_26 :
    ltS33_boxOk 58 ⟨559, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_27 :
    ltS33_boxOk 58 ⟨563, 567, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_28 :
    ltS33_boxOk 58 ⟨567, 571, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp58_29 :
    ltS33_boxOk 58 ⟨571, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      58 72 1 59 1 ltS33_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp58_29 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp60_0 :
    ltS33_boxOk 60 ⟨488, 489, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_1 :
    ltS33_boxOk 60 ⟨489, 491, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_2 :
    ltS33_boxOk 60 ⟨491, 493, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_3 :
    ltS33_boxOk 60 ⟨493, 495, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_4 :
    ltS33_boxOk 60 ⟨495, 497, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_5 :
    ltS33_boxOk 60 ⟨497, 499, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_6 :
    ltS33_boxOk 60 ⟨499, 501, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_7 :
    ltS33_boxOk 60 ⟨501, 503, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_8 :
    ltS33_boxOk 60 ⟨503, 507, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_9 :
    ltS33_boxOk 60 ⟨507, 511, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_10 :
    ltS33_boxOk 60 ⟨511, 515, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_11 :
    ltS33_boxOk 60 ⟨515, 519, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_12 :
    ltS33_boxOk 60 ⟨519, 523, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_13 :
    ltS33_boxOk 60 ⟨523, 527, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_14 :
    ltS33_boxOk 60 ⟨527, 531, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_15 :
    ltS33_boxOk 60 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_16 :
    ltS33_boxOk 60 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_17 :
    ltS33_boxOk 60 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_18 :
    ltS33_boxOk 60 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_19 :
    ltS33_boxOk 60 ⟨547, 551, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_20 :
    ltS33_boxOk 60 ⟨551, 555, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_21 :
    ltS33_boxOk 60 ⟨555, 559, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_22 :
    ltS33_boxOk 60 ⟨559, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_23 :
    ltS33_boxOk 60 ⟨563, 567, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_24 :
    ltS33_boxOk 60 ⟨567, 571, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp60_25 :
    ltS33_boxOk 60 ⟨571, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp60_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      60 72 1 61 1 ltS33_sp60_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp60_25 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp62_0 :
    ltS33_boxOk 62 ⟨504, 505, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_1 :
    ltS33_boxOk 62 ⟨505, 507, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_2 :
    ltS33_boxOk 62 ⟨507, 509, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_3 :
    ltS33_boxOk 62 ⟨509, 511, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_4 :
    ltS33_boxOk 62 ⟨511, 513, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_5 :
    ltS33_boxOk 62 ⟨513, 515, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_6 :
    ltS33_boxOk 62 ⟨515, 517, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_7 :
    ltS33_boxOk 62 ⟨517, 519, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_8 :
    ltS33_boxOk 62 ⟨519, 523, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_9 :
    ltS33_boxOk 62 ⟨523, 527, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_10 :
    ltS33_boxOk 62 ⟨527, 531, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_11 :
    ltS33_boxOk 62 ⟨531, 535, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_12 :
    ltS33_boxOk 62 ⟨535, 539, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_13 :
    ltS33_boxOk 62 ⟨539, 543, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_14 :
    ltS33_boxOk 62 ⟨543, 547, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_15 :
    ltS33_boxOk 62 ⟨547, 551, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_16 :
    ltS33_boxOk 62 ⟨551, 555, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_17 :
    ltS33_boxOk 62 ⟨555, 559, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_18 :
    ltS33_boxOk 62 ⟨559, 563, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_19 :
    ltS33_boxOk 62 ⟨563, 567, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_20 :
    ltS33_boxOk 62 ⟨567, 571, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp62_21 :
    ltS33_boxOk 62 ⟨571, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp62_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      62 72 1 63 1 ltS33_sp62_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp62_21 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
