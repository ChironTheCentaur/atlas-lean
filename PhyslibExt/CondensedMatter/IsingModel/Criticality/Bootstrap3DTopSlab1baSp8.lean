/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore

/-!
# Single-Correlator Spinning Continuum Chunk 8 for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..50]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp26_0 :
    top_1ba_boxOk 26 ⟨216, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_1 :
    top_1ba_boxOk 26 ⟨217, 219, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_2 :
    top_1ba_boxOk 26 ⟨219, 221, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_3 :
    top_1ba_boxOk 26 ⟨221, 223, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_4 :
    top_1ba_boxOk 26 ⟨223, 225, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_5 :
    top_1ba_boxOk 26 ⟨225, 227, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_6 :
    top_1ba_boxOk 26 ⟨227, 229, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_7 :
    top_1ba_boxOk 26 ⟨229, 231, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_8 :
    top_1ba_boxOk 26 ⟨231, 233, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_9 :
    top_1ba_boxOk 26 ⟨233, 235, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_10 :
    top_1ba_boxOk 26 ⟨235, 237, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_11 :
    top_1ba_boxOk 26 ⟨237, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_12 :
    top_1ba_boxOk 26 ⟨239, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_13 :
    top_1ba_boxOk 26 ⟨241, 243, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_14 :
    top_1ba_boxOk 26 ⟨243, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_15 :
    top_1ba_boxOk 26 ⟨245, 249, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_16 :
    top_1ba_boxOk 26 ⟨249, 253, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_17 :
    top_1ba_boxOk 26 ⟨253, 257, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_18 :
    top_1ba_boxOk 26 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_19 :
    top_1ba_boxOk 26 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_20 :
    top_1ba_boxOk 26 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_21 :
    top_1ba_boxOk 26 ⟨269, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_22 :
    top_1ba_boxOk 26 ⟨273, 277, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_23 :
    top_1ba_boxOk 26 ⟨277, 281, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_24 :
    top_1ba_boxOk 26 ⟨281, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_25 :
    top_1ba_boxOk 26 ⟨285, 289, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_26 :
    top_1ba_boxOk 26 ⟨289, 293, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_27 :
    top_1ba_boxOk 26 ⟨293, 301, 8, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_28 :
    top_1ba_boxOk 26 ⟨301, 309, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_29 :
    top_1ba_boxOk 26 ⟨309, 317, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_30 :
    top_1ba_boxOk 26 ⟨317, 325, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_31 :
    top_1ba_boxOk 26 ⟨325, 333, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_32 :
    top_1ba_boxOk 26 ⟨333, 341, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_33 :
    top_1ba_boxOk 26 ⟨341, 349, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_34 :
    top_1ba_boxOk 26 ⟨349, 357, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_35 :
    top_1ba_boxOk 26 ⟨357, 365, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_36 :
    top_1ba_boxOk 26 ⟨365, 373, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_37 :
    top_1ba_boxOk 26 ⟨373, 381, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_38 :
    top_1ba_boxOk 26 ⟨381, 397, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_39 :
    top_1ba_boxOk 26 ⟨397, 413, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_40 :
    top_1ba_boxOk 26 ⟨413, 429, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_41 :
    top_1ba_boxOk 26 ⟨429, 445, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_42 :
    top_1ba_boxOk 26 ⟨445, 461, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp26_43 :
    top_1ba_boxOk 26 ⟨461, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      26 60 1 27 1 top_1ba_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp26_43 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp28_0 :
    top_1ba_boxOk 28 ⟨116, 117, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_1 :
    top_1ba_boxOk 28 ⟨117, 118, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_2 :
    top_1ba_boxOk 28 ⟨118, 119, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_3 :
    top_1ba_boxOk 28 ⟨119, 120, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_4 :
    top_1ba_boxOk 28 ⟨120, 121, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_5 :
    top_1ba_boxOk 28 ⟨121, 122, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_6 :
    top_1ba_boxOk 28 ⟨122, 123, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_7 :
    top_1ba_boxOk 28 ⟨123, 124, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_8 :
    top_1ba_boxOk 28 ⟨124, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_9 :
    top_1ba_boxOk 28 ⟨125, 126, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_10 :
    top_1ba_boxOk 28 ⟨126, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_11 :
    top_1ba_boxOk 28 ⟨127, 128, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_12 :
    top_1ba_boxOk 28 ⟨64, 65, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_13 :
    top_1ba_boxOk 28 ⟨65, 66, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_14 :
    top_1ba_boxOk 28 ⟨66, 67, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_15 :
    top_1ba_boxOk 28 ⟨67, 68, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_16 :
    top_1ba_boxOk 28 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_17 :
    top_1ba_boxOk 28 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_18 :
    top_1ba_boxOk 28 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_19 :
    top_1ba_boxOk 28 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_20 :
    top_1ba_boxOk 28 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_21 :
    top_1ba_boxOk 28 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_22 :
    top_1ba_boxOk 28 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_23 :
    top_1ba_boxOk 28 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_24 :
    top_1ba_boxOk 28 ⟨38, 39, 1, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_25 :
    top_1ba_boxOk 28 ⟨39, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_26 :
    top_1ba_boxOk 28 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_27 :
    top_1ba_boxOk 28 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_28 :
    top_1ba_boxOk 28 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_29 :
    top_1ba_boxOk 28 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_30 :
    top_1ba_boxOk 28 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_31 :
    top_1ba_boxOk 28 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_32 :
    top_1ba_boxOk 28 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_33 :
    top_1ba_boxOk 28 ⟨47, 48, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_34 :
    top_1ba_boxOk 28 ⟨48, 49, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_35 :
    top_1ba_boxOk 28 ⟨49, 51, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_36 :
    top_1ba_boxOk 28 ⟨51, 53, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_37 :
    top_1ba_boxOk 28 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_38 :
    top_1ba_boxOk 28 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_39 :
    top_1ba_boxOk 28 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp28_40 :
    top_1ba_boxOk 28 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      28 60 1 29 1 top_1ba_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp28_40 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp30_0 :
    top_1ba_boxOk 30 ⟨124, 125, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_1 :
    top_1ba_boxOk 30 ⟨125, 126, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_2 :
    top_1ba_boxOk 30 ⟨126, 127, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_3 :
    top_1ba_boxOk 30 ⟨127, 128, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_4 :
    top_1ba_boxOk 30 ⟨128, 129, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_5 :
    top_1ba_boxOk 30 ⟨129, 130, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_6 :
    top_1ba_boxOk 30 ⟨130, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_7 :
    top_1ba_boxOk 30 ⟨131, 132, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_8 :
    top_1ba_boxOk 30 ⟨132, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_9 :
    top_1ba_boxOk 30 ⟨133, 135, 4, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_10 :
    top_1ba_boxOk 30 ⟨135, 137, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_11 :
    top_1ba_boxOk 30 ⟨137, 139, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_12 :
    top_1ba_boxOk 30 ⟨139, 141, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_13 :
    top_1ba_boxOk 30 ⟨141, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_14 :
    top_1ba_boxOk 30 ⟨143, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_15 :
    top_1ba_boxOk 30 ⟨145, 147, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_16 :
    top_1ba_boxOk 30 ⟨147, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_17 :
    top_1ba_boxOk 30 ⟨149, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_18 :
    top_1ba_boxOk 30 ⟨151, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_19 :
    top_1ba_boxOk 30 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_20 :
    top_1ba_boxOk 30 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_21 :
    top_1ba_boxOk 30 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_22 :
    top_1ba_boxOk 30 ⟨159, 163, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_23 :
    top_1ba_boxOk 30 ⟨163, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_24 :
    top_1ba_boxOk 30 ⟨167, 171, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_25 :
    top_1ba_boxOk 30 ⟨171, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_26 :
    top_1ba_boxOk 30 ⟨175, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_27 :
    top_1ba_boxOk 30 ⟨179, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_28 :
    top_1ba_boxOk 30 ⟨183, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_29 :
    top_1ba_boxOk 30 ⟨187, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_30 :
    top_1ba_boxOk 30 ⟨191, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_31 :
    top_1ba_boxOk 30 ⟨195, 199, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_32 :
    top_1ba_boxOk 30 ⟨199, 203, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_33 :
    top_1ba_boxOk 30 ⟨203, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_34 :
    top_1ba_boxOk 30 ⟨211, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_35 :
    top_1ba_boxOk 30 ⟨219, 227, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_36 :
    top_1ba_boxOk 30 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp30_37 :
    top_1ba_boxOk 30 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      30 60 1 31 1 top_1ba_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp30_37 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp32_0 :
    top_1ba_boxOk 32 ⟨132, 133, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_1 :
    top_1ba_boxOk 32 ⟨133, 134, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_2 :
    top_1ba_boxOk 32 ⟨134, 135, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_3 :
    top_1ba_boxOk 32 ⟨135, 136, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_4 :
    top_1ba_boxOk 32 ⟨136, 137, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_5 :
    top_1ba_boxOk 32 ⟨137, 138, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_6 :
    top_1ba_boxOk 32 ⟨138, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_7 :
    top_1ba_boxOk 32 ⟨139, 141, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_8 :
    top_1ba_boxOk 32 ⟨141, 143, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_9 :
    top_1ba_boxOk 32 ⟨143, 145, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_10 :
    top_1ba_boxOk 32 ⟨145, 147, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_11 :
    top_1ba_boxOk 32 ⟨147, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_12 :
    top_1ba_boxOk 32 ⟨149, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_13 :
    top_1ba_boxOk 32 ⟨151, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_14 :
    top_1ba_boxOk 32 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_15 :
    top_1ba_boxOk 32 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_16 :
    top_1ba_boxOk 32 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_17 :
    top_1ba_boxOk 32 ⟨159, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_18 :
    top_1ba_boxOk 32 ⟨161, 163, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_19 :
    top_1ba_boxOk 32 ⟨163, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_20 :
    top_1ba_boxOk 32 ⟨165, 169, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_21 :
    top_1ba_boxOk 32 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_22 :
    top_1ba_boxOk 32 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_23 :
    top_1ba_boxOk 32 ⟨177, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_24 :
    top_1ba_boxOk 32 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_25 :
    top_1ba_boxOk 32 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_26 :
    top_1ba_boxOk 32 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_27 :
    top_1ba_boxOk 32 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_28 :
    top_1ba_boxOk 32 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_29 :
    top_1ba_boxOk 32 ⟨201, 205, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_30 :
    top_1ba_boxOk 32 ⟨205, 209, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_31 :
    top_1ba_boxOk 32 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_32 :
    top_1ba_boxOk 32 ⟨217, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_33 :
    top_1ba_boxOk 32 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp32_34 :
    top_1ba_boxOk 32 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      32 60 1 33 1 top_1ba_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp32_34 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp34_0 :
    top_1ba_boxOk 34 ⟨140, 141, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_1 :
    top_1ba_boxOk 34 ⟨141, 142, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_2 :
    top_1ba_boxOk 34 ⟨142, 143, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_3 :
    top_1ba_boxOk 34 ⟨143, 144, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_4 :
    top_1ba_boxOk 34 ⟨144, 145, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_5 :
    top_1ba_boxOk 34 ⟨145, 147, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_6 :
    top_1ba_boxOk 34 ⟨147, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_7 :
    top_1ba_boxOk 34 ⟨149, 151, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_8 :
    top_1ba_boxOk 34 ⟨151, 153, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_9 :
    top_1ba_boxOk 34 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_10 :
    top_1ba_boxOk 34 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_11 :
    top_1ba_boxOk 34 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_12 :
    top_1ba_boxOk 34 ⟨159, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_13 :
    top_1ba_boxOk 34 ⟨161, 163, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_14 :
    top_1ba_boxOk 34 ⟨163, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_15 :
    top_1ba_boxOk 34 ⟨165, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_16 :
    top_1ba_boxOk 34 ⟨167, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_17 :
    top_1ba_boxOk 34 ⟨169, 171, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_18 :
    top_1ba_boxOk 34 ⟨171, 175, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_19 :
    top_1ba_boxOk 34 ⟨175, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_20 :
    top_1ba_boxOk 34 ⟨179, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_21 :
    top_1ba_boxOk 34 ⟨183, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_22 :
    top_1ba_boxOk 34 ⟨187, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_23 :
    top_1ba_boxOk 34 ⟨191, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_24 :
    top_1ba_boxOk 34 ⟨195, 199, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_25 :
    top_1ba_boxOk 34 ⟨199, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_26 :
    top_1ba_boxOk 34 ⟨203, 207, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_27 :
    top_1ba_boxOk 34 ⟨207, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_28 :
    top_1ba_boxOk 34 ⟨211, 215, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_29 :
    top_1ba_boxOk 34 ⟨215, 223, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_30 :
    top_1ba_boxOk 34 ⟨223, 231, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp34_31 :
    top_1ba_boxOk 34 ⟨231, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      34 60 1 35 1 top_1ba_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp34_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp36_0 :
    top_1ba_boxOk 36 ⟨148, 149, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_1 :
    top_1ba_boxOk 36 ⟨149, 150, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_2 :
    top_1ba_boxOk 36 ⟨150, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_3 :
    top_1ba_boxOk 36 ⟨151, 152, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_4 :
    top_1ba_boxOk 36 ⟨76, 77, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_5 :
    top_1ba_boxOk 36 ⟨77, 78, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_6 :
    top_1ba_boxOk 36 ⟨78, 79, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_7 :
    top_1ba_boxOk 36 ⟨79, 80, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_8 :
    top_1ba_boxOk 36 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_9 :
    top_1ba_boxOk 36 ⟨81, 82, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_10 :
    top_1ba_boxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_11 :
    top_1ba_boxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_12 :
    top_1ba_boxOk 36 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_13 :
    top_1ba_boxOk 36 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_14 :
    top_1ba_boxOk 36 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_15 :
    top_1ba_boxOk 36 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_16 :
    top_1ba_boxOk 36 ⟨44, 45, 1, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_17 :
    top_1ba_boxOk 36 ⟨45, 46, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_18 :
    top_1ba_boxOk 36 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_19 :
    top_1ba_boxOk 36 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_20 :
    top_1ba_boxOk 36 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_21 :
    top_1ba_boxOk 36 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_22 :
    top_1ba_boxOk 36 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_23 :
    top_1ba_boxOk 36 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_24 :
    top_1ba_boxOk 36 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_25 :
    top_1ba_boxOk 36 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_26 :
    top_1ba_boxOk 36 ⟨54, 55, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_27 :
    top_1ba_boxOk 36 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_28 :
    top_1ba_boxOk 36 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp36_29 :
    top_1ba_boxOk 36 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      36 60 1 37 1 top_1ba_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp36_29 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp38_0 :
    top_1ba_boxOk 38 ⟨156, 157, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_1 :
    top_1ba_boxOk 38 ⟨157, 158, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_2 :
    top_1ba_boxOk 38 ⟨79, 80, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_3 :
    top_1ba_boxOk 38 ⟨80, 81, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_4 :
    top_1ba_boxOk 38 ⟨81, 82, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_5 :
    top_1ba_boxOk 38 ⟨82, 83, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_6 :
    top_1ba_boxOk 38 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_7 :
    top_1ba_boxOk 38 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_8 :
    top_1ba_boxOk 38 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_9 :
    top_1ba_boxOk 38 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_10 :
    top_1ba_boxOk 38 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_11 :
    top_1ba_boxOk 38 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_12 :
    top_1ba_boxOk 38 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_13 :
    top_1ba_boxOk 38 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_14 :
    top_1ba_boxOk 38 ⟨91, 93, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_15 :
    top_1ba_boxOk 38 ⟨93, 95, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_16 :
    top_1ba_boxOk 38 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_17 :
    top_1ba_boxOk 38 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_18 :
    top_1ba_boxOk 38 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_19 :
    top_1ba_boxOk 38 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_20 :
    top_1ba_boxOk 38 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_21 :
    top_1ba_boxOk 38 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_22 :
    top_1ba_boxOk 38 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_23 :
    top_1ba_boxOk 38 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_24 :
    top_1ba_boxOk 38 ⟨111, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_25 :
    top_1ba_boxOk 38 ⟨113, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp38_26 :
    top_1ba_boxOk 38 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      38 60 1 39 1 top_1ba_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp38_26 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp40_0 :
    top_1ba_boxOk 40 ⟨164, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_1 :
    top_1ba_boxOk 40 ⟨165, 167, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_2 :
    top_1ba_boxOk 40 ⟨167, 169, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_3 :
    top_1ba_boxOk 40 ⟨169, 171, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_4 :
    top_1ba_boxOk 40 ⟨171, 173, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_5 :
    top_1ba_boxOk 40 ⟨173, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_6 :
    top_1ba_boxOk 40 ⟨175, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_7 :
    top_1ba_boxOk 40 ⟨177, 179, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_8 :
    top_1ba_boxOk 40 ⟨179, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_9 :
    top_1ba_boxOk 40 ⟨181, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_10 :
    top_1ba_boxOk 40 ⟨183, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_11 :
    top_1ba_boxOk 40 ⟨185, 187, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_12 :
    top_1ba_boxOk 40 ⟨187, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_13 :
    top_1ba_boxOk 40 ⟨189, 193, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_14 :
    top_1ba_boxOk 40 ⟨193, 197, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_15 :
    top_1ba_boxOk 40 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_16 :
    top_1ba_boxOk 40 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_17 :
    top_1ba_boxOk 40 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_18 :
    top_1ba_boxOk 40 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_19 :
    top_1ba_boxOk 40 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_20 :
    top_1ba_boxOk 40 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_21 :
    top_1ba_boxOk 40 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_22 :
    top_1ba_boxOk 40 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_23 :
    top_1ba_boxOk 40 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp40_24 :
    top_1ba_boxOk 40 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      40 60 1 41 1 top_1ba_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp40_24 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp42_0 :
    top_1ba_boxOk 42 ⟨86, 87, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_1 :
    top_1ba_boxOk 42 ⟨87, 88, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_2 :
    top_1ba_boxOk 42 ⟨88, 89, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_3 :
    top_1ba_boxOk 42 ⟨89, 90, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_4 :
    top_1ba_boxOk 42 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_5 :
    top_1ba_boxOk 42 ⟨91, 92, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_6 :
    top_1ba_boxOk 42 ⟨92, 93, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_7 :
    top_1ba_boxOk 42 ⟨93, 94, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_8 :
    top_1ba_boxOk 42 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_9 :
    top_1ba_boxOk 42 ⟨95, 96, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_10 :
    top_1ba_boxOk 42 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_11 :
    top_1ba_boxOk 42 ⟨97, 99, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_12 :
    top_1ba_boxOk 42 ⟨99, 101, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_13 :
    top_1ba_boxOk 42 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_14 :
    top_1ba_boxOk 42 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_15 :
    top_1ba_boxOk 42 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_16 :
    top_1ba_boxOk 42 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_17 :
    top_1ba_boxOk 42 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_18 :
    top_1ba_boxOk 42 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_19 :
    top_1ba_boxOk 42 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_20 :
    top_1ba_boxOk 42 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp42_21 :
    top_1ba_boxOk 42 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      42 60 1 43 1 top_1ba_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp42_21 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp44_0 :
    top_1ba_boxOk 44 ⟨90, 91, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_1 :
    top_1ba_boxOk 44 ⟨91, 92, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_2 :
    top_1ba_boxOk 44 ⟨92, 93, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_3 :
    top_1ba_boxOk 44 ⟨93, 94, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_4 :
    top_1ba_boxOk 44 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_5 :
    top_1ba_boxOk 44 ⟨95, 96, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_6 :
    top_1ba_boxOk 44 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_7 :
    top_1ba_boxOk 44 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_8 :
    top_1ba_boxOk 44 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_9 :
    top_1ba_boxOk 44 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_10 :
    top_1ba_boxOk 44 ⟨50, 51, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_11 :
    top_1ba_boxOk 44 ⟨51, 52, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_12 :
    top_1ba_boxOk 44 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_13 :
    top_1ba_boxOk 44 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_14 :
    top_1ba_boxOk 44 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_15 :
    top_1ba_boxOk 44 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_16 :
    top_1ba_boxOk 44 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_17 :
    top_1ba_boxOk 44 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_18 :
    top_1ba_boxOk 44 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp44_19 :
    top_1ba_boxOk 44 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      44 60 1 45 1 top_1ba_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp44_19 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp46_0 :
    top_1ba_boxOk 46 ⟨94, 95, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_1 :
    top_1ba_boxOk 46 ⟨95, 96, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_2 :
    top_1ba_boxOk 46 ⟨96, 97, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_3 :
    top_1ba_boxOk 46 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_4 :
    top_1ba_boxOk 46 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_5 :
    top_1ba_boxOk 46 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_6 :
    top_1ba_boxOk 46 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_7 :
    top_1ba_boxOk 46 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_8 :
    top_1ba_boxOk 46 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_9 :
    top_1ba_boxOk 46 ⟨103, 105, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_10 :
    top_1ba_boxOk 46 ⟨105, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_11 :
    top_1ba_boxOk 46 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_12 :
    top_1ba_boxOk 46 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_13 :
    top_1ba_boxOk 46 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_14 :
    top_1ba_boxOk 46 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_15 :
    top_1ba_boxOk 46 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp46_16 :
    top_1ba_boxOk 46 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      46 60 1 47 1 top_1ba_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp46_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp48_0 :
    top_1ba_boxOk 48 ⟨98, 99, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_1 :
    top_1ba_boxOk 48 ⟨99, 100, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_2 :
    top_1ba_boxOk 48 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_3 :
    top_1ba_boxOk 48 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_4 :
    top_1ba_boxOk 48 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_5 :
    top_1ba_boxOk 48 ⟨103, 104, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_6 :
    top_1ba_boxOk 48 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_7 :
    top_1ba_boxOk 48 ⟨105, 106, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_8 :
    top_1ba_boxOk 48 ⟨53, 54, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_9 :
    top_1ba_boxOk 48 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_10 :
    top_1ba_boxOk 48 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_11 :
    top_1ba_boxOk 48 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_12 :
    top_1ba_boxOk 48 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_13 :
    top_1ba_boxOk 48 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp48_14 :
    top_1ba_boxOk 48 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      48 60 1 49 1 top_1ba_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp48_14 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp50_0 :
    top_1ba_boxOk 50 ⟨102, 103, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_1 :
    top_1ba_boxOk 50 ⟨103, 104, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_2 :
    top_1ba_boxOk 50 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_3 :
    top_1ba_boxOk 50 ⟨105, 106, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_4 :
    top_1ba_boxOk 50 ⟨106, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_5 :
    top_1ba_boxOk 50 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_6 :
    top_1ba_boxOk 50 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_7 :
    top_1ba_boxOk 50 ⟨109, 111, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_8 :
    top_1ba_boxOk 50 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_9 :
    top_1ba_boxOk 50 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_10 :
    top_1ba_boxOk 50 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_11 :
    top_1ba_boxOk 50 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp50_12 :
    top_1ba_boxOk 50 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem top_1ba_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      50 60 1 51 1 top_1ba_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp50_12 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
