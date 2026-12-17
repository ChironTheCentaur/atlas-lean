/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 11 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [52..56]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp52_0 :
    ltS30_boxOk 52 ⟨424, 425, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_1 :
    ltS30_boxOk 52 ⟨425, 426, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_2 :
    ltS30_boxOk 52 ⟨213, 214, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_3 :
    ltS30_boxOk 52 ⟨214, 215, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_4 :
    ltS30_boxOk 52 ⟨215, 216, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_5 :
    ltS30_boxOk 52 ⟨216, 217, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_6 :
    ltS30_boxOk 52 ⟨217, 218, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_7 :
    ltS30_boxOk 52 ⟨218, 219, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_8 :
    ltS30_boxOk 52 ⟨219, 221, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_9 :
    ltS30_boxOk 52 ⟨221, 223, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_10 :
    ltS30_boxOk 52 ⟨223, 225, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_11 :
    ltS30_boxOk 52 ⟨225, 227, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_12 :
    ltS30_boxOk 52 ⟨227, 229, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_13 :
    ltS30_boxOk 52 ⟨229, 231, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_14 :
    ltS30_boxOk 52 ⟨231, 233, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_15 :
    ltS30_boxOk 52 ⟨233, 235, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_16 :
    ltS30_boxOk 52 ⟨235, 237, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_17 :
    ltS30_boxOk 52 ⟨237, 239, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_18 :
    ltS30_boxOk 52 ⟨239, 241, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_19 :
    ltS30_boxOk 52 ⟨241, 243, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_20 :
    ltS30_boxOk 52 ⟨243, 245, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_21 :
    ltS30_boxOk 52 ⟨245, 247, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_22 :
    ltS30_boxOk 52 ⟨247, 249, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_23 :
    ltS30_boxOk 52 ⟨249, 251, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_24 :
    ltS30_boxOk 52 ⟨251, 253, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_25 :
    ltS30_boxOk 52 ⟨253, 255, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_26 :
    ltS30_boxOk 52 ⟨255, 257, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_27 :
    ltS30_boxOk 52 ⟨257, 259, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_28 :
    ltS30_boxOk 52 ⟨259, 261, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_29 :
    ltS30_boxOk 52 ⟨261, 263, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_30 :
    ltS30_boxOk 52 ⟨263, 265, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_31 :
    ltS30_boxOk 52 ⟨265, 269, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_32 :
    ltS30_boxOk 52 ⟨269, 273, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_33 :
    ltS30_boxOk 52 ⟨273, 277, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_34 :
    ltS30_boxOk 52 ⟨277, 281, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_35 :
    ltS30_boxOk 52 ⟨562, 569, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp52_36 :
    ltS30_boxOk 52 ⟨569, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      52 72 1 53 1 ltS30_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp52_36 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp54_0 :
    ltS30_boxOk 54 ⟨440, 441, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_1 :
    ltS30_boxOk 54 ⟨441, 443, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_2 :
    ltS30_boxOk 54 ⟨443, 445, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_3 :
    ltS30_boxOk 54 ⟨445, 447, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_4 :
    ltS30_boxOk 54 ⟨447, 449, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_5 :
    ltS30_boxOk 54 ⟨449, 451, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_6 :
    ltS30_boxOk 54 ⟨451, 453, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_7 :
    ltS30_boxOk 54 ⟨453, 455, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_8 :
    ltS30_boxOk 54 ⟨455, 459, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_9 :
    ltS30_boxOk 54 ⟨459, 463, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_10 :
    ltS30_boxOk 54 ⟨463, 467, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_11 :
    ltS30_boxOk 54 ⟨467, 471, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_12 :
    ltS30_boxOk 54 ⟨471, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_13 :
    ltS30_boxOk 54 ⟨475, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_14 :
    ltS30_boxOk 54 ⟨479, 483, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_15 :
    ltS30_boxOk 54 ⟨483, 487, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_16 :
    ltS30_boxOk 54 ⟨487, 491, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_17 :
    ltS30_boxOk 54 ⟨491, 495, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_18 :
    ltS30_boxOk 54 ⟨495, 499, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_19 :
    ltS30_boxOk 54 ⟨499, 503, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_20 :
    ltS30_boxOk 54 ⟨503, 507, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_21 :
    ltS30_boxOk 54 ⟨507, 511, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_22 :
    ltS30_boxOk 54 ⟨511, 515, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_23 :
    ltS30_boxOk 54 ⟨515, 519, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_24 :
    ltS30_boxOk 54 ⟨519, 523, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_25 :
    ltS30_boxOk 54 ⟨523, 527, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_26 :
    ltS30_boxOk 54 ⟨527, 531, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_27 :
    ltS30_boxOk 54 ⟨531, 535, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_28 :
    ltS30_boxOk 54 ⟨535, 539, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_29 :
    ltS30_boxOk 54 ⟨539, 543, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_30 :
    ltS30_boxOk 54 ⟨543, 547, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_31 :
    ltS30_boxOk 54 ⟨547, 555, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_32 :
    ltS30_boxOk 54 ⟨555, 563, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_33 :
    ltS30_boxOk 54 ⟨1126, 1139, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp54_34 :
    ltS30_boxOk 54 ⟨1139, 1152, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS30_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      54 72 1 55 1 ltS30_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp54_34 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp56_0 :
    ltS30_boxOk 56 ⟨456, 457, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_1 :
    ltS30_boxOk 56 ⟨457, 459, 8, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_2 :
    ltS30_boxOk 56 ⟨459, 461, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_3 :
    ltS30_boxOk 56 ⟨461, 463, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_4 :
    ltS30_boxOk 56 ⟨463, 465, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_5 :
    ltS30_boxOk 56 ⟨465, 467, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_6 :
    ltS30_boxOk 56 ⟨467, 469, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_7 :
    ltS30_boxOk 56 ⟨469, 471, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_8 :
    ltS30_boxOk 56 ⟨471, 475, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_9 :
    ltS30_boxOk 56 ⟨475, 479, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_10 :
    ltS30_boxOk 56 ⟨479, 483, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_11 :
    ltS30_boxOk 56 ⟨483, 487, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_12 :
    ltS30_boxOk 56 ⟨487, 491, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_13 :
    ltS30_boxOk 56 ⟨491, 495, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_14 :
    ltS30_boxOk 56 ⟨495, 499, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_15 :
    ltS30_boxOk 56 ⟨499, 503, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_16 :
    ltS30_boxOk 56 ⟨503, 507, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_17 :
    ltS30_boxOk 56 ⟨507, 511, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_18 :
    ltS30_boxOk 56 ⟨511, 515, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_19 :
    ltS30_boxOk 56 ⟨515, 519, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_20 :
    ltS30_boxOk 56 ⟨519, 523, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_21 :
    ltS30_boxOk 56 ⟨523, 527, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_22 :
    ltS30_boxOk 56 ⟨527, 531, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_23 :
    ltS30_boxOk 56 ⟨531, 535, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_24 :
    ltS30_boxOk 56 ⟨535, 539, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_25 :
    ltS30_boxOk 56 ⟨539, 543, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_26 :
    ltS30_boxOk 56 ⟨543, 547, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_27 :
    ltS30_boxOk 56 ⟨547, 551, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_28 :
    ltS30_boxOk 56 ⟨551, 555, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_29 :
    ltS30_boxOk 56 ⟨555, 559, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_30 :
    ltS30_boxOk 56 ⟨559, 563, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_31 :
    ltS30_boxOk 56 ⟨563, 567, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_32 :
    ltS30_boxOk 56 ⟨567, 575, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp56_33 :
    ltS30_boxOk 56 ⟨575, 576, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS30_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      56 72 1 57 1 ltS30_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp56_33 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
