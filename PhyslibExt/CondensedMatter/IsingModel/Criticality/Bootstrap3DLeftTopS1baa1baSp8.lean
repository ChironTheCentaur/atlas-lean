/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baCore

/-!
# Single Spin Chunk 8 for `[0.50178125, 0.501828125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..34]` for `ltS1baa1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1ba_sp24_0 :
    ltS1baa1ba_boxOk 24 ⟨400, 401, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_1 :
    ltS1baa1ba_boxOk 24 ⟨401, 402, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_2 :
    ltS1baa1ba_boxOk 24 ⟨402, 403, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_3 :
    ltS1baa1ba_boxOk 24 ⟨403, 405, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_4 :
    ltS1baa1ba_boxOk 24 ⟨405, 407, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_5 :
    ltS1baa1ba_boxOk 24 ⟨407, 409, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_6 :
    ltS1baa1ba_boxOk 24 ⟨409, 411, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_7 :
    ltS1baa1ba_boxOk 24 ⟨411, 413, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_8 :
    ltS1baa1ba_boxOk 24 ⟨413, 415, 16, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_9 :
    ltS1baa1ba_boxOk 24 ⟨415, 417, 16, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_10 :
    ltS1baa1ba_boxOk 24 ⟨417, 419, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_11 :
    ltS1baa1ba_boxOk 24 ⟨419, 421, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_12 :
    ltS1baa1ba_boxOk 24 ⟨421, 425, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_13 :
    ltS1baa1ba_boxOk 24 ⟨425, 429, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_14 :
    ltS1baa1ba_boxOk 24 ⟨429, 433, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_15 :
    ltS1baa1ba_boxOk 24 ⟨433, 437, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_16 :
    ltS1baa1ba_boxOk 24 ⟨437, 441, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_17 :
    ltS1baa1ba_boxOk 24 ⟨441, 445, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_18 :
    ltS1baa1ba_boxOk 24 ⟨445, 449, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_19 :
    ltS1baa1ba_boxOk 24 ⟨449, 453, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_20 :
    ltS1baa1ba_boxOk 24 ⟨453, 457, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_21 :
    ltS1baa1ba_boxOk 24 ⟨457, 461, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_22 :
    ltS1baa1ba_boxOk 24 ⟨461, 469, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_23 :
    ltS1baa1ba_boxOk 24 ⟨469, 477, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_24 :
    ltS1baa1ba_boxOk 24 ⟨477, 485, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_25 :
    ltS1baa1ba_boxOk 24 ⟨485, 493, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_26 :
    ltS1baa1ba_boxOk 24 ⟨493, 501, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_27 :
    ltS1baa1ba_boxOk 24 ⟨501, 509, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_28 :
    ltS1baa1ba_boxOk 24 ⟨509, 517, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_29 :
    ltS1baa1ba_boxOk 24 ⟨517, 525, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_30 :
    ltS1baa1ba_boxOk 24 ⟨525, 533, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_31 :
    ltS1baa1ba_boxOk 24 ⟨533, 541, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_32 :
    ltS1baa1ba_boxOk 24 ⟨541, 557, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_33 :
    ltS1baa1ba_boxOk 24 ⟨557, 573, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_34 :
    ltS1baa1ba_boxOk 24 ⟨573, 589, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_35 :
    ltS1baa1ba_boxOk 24 ⟨589, 605, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_36 :
    ltS1baa1ba_boxOk 24 ⟨605, 621, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_37 :
    ltS1baa1ba_boxOk 24 ⟨621, 637, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_38 :
    ltS1baa1ba_boxOk 24 ⟨637, 653, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_39 :
    ltS1baa1ba_boxOk 24 ⟨653, 669, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_40 :
    ltS1baa1ba_boxOk 24 ⟨669, 685, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_41 :
    ltS1baa1ba_boxOk 24 ⟨685, 701, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_42 :
    ltS1baa1ba_boxOk 24 ⟨701, 733, 16, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_43 :
    ltS1baa1ba_boxOk 24 ⟨733, 765, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_44 :
    ltS1baa1ba_boxOk 24 ⟨765, 797, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_45 :
    ltS1baa1ba_boxOk 24 ⟨797, 829, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_46 :
    ltS1baa1ba_boxOk 24 ⟨829, 861, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_47 :
    ltS1baa1ba_boxOk 24 ⟨861, 893, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_48 :
    ltS1baa1ba_boxOk 24 ⟨893, 925, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_49 :
    ltS1baa1ba_boxOk 24 ⟨925, 957, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_50 :
    ltS1baa1ba_boxOk 24 ⟨957, 989, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_51 :
    ltS1baa1ba_boxOk 24 ⟨989, 1021, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_52 :
    ltS1baa1ba_boxOk 24 ⟨1021, 1053, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_53 :
    ltS1baa1ba_boxOk 24 ⟨1053, 1117, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp24_54 :
    ltS1baa1ba_boxOk 24 ⟨1117, 1120, 16, 1, 0, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1ba_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      24 70 1 25 1 ltS1baa1ba_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp24_54 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp26_0 :
    ltS1baa1ba_boxOk 26 ⟨432, 433, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_1 :
    ltS1baa1ba_boxOk 26 ⟨433, 434, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_2 :
    ltS1baa1ba_boxOk 26 ⟨217, 218, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_3 :
    ltS1baa1ba_boxOk 26 ⟨218, 219, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_4 :
    ltS1baa1ba_boxOk 26 ⟨219, 220, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_5 :
    ltS1baa1ba_boxOk 26 ⟨220, 221, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_6 :
    ltS1baa1ba_boxOk 26 ⟨221, 222, 8, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_7 :
    ltS1baa1ba_boxOk 26 ⟨222, 223, 8, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_8 :
    ltS1baa1ba_boxOk 26 ⟨223, 224, 8, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_9 :
    ltS1baa1ba_boxOk 26 ⟨224, 225, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_10 :
    ltS1baa1ba_boxOk 26 ⟨225, 227, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_11 :
    ltS1baa1ba_boxOk 26 ⟨227, 229, 8, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_12 :
    ltS1baa1ba_boxOk 26 ⟨229, 231, 8, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_13 :
    ltS1baa1ba_boxOk 26 ⟨231, 233, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_14 :
    ltS1baa1ba_boxOk 26 ⟨233, 235, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_15 :
    ltS1baa1ba_boxOk 26 ⟨235, 237, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_16 :
    ltS1baa1ba_boxOk 26 ⟨237, 239, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_17 :
    ltS1baa1ba_boxOk 26 ⟨239, 241, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_18 :
    ltS1baa1ba_boxOk 26 ⟨241, 243, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_19 :
    ltS1baa1ba_boxOk 26 ⟨243, 247, 8, 20, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_20 :
    ltS1baa1ba_boxOk 26 ⟨247, 251, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_21 :
    ltS1baa1ba_boxOk 26 ⟨251, 255, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_22 :
    ltS1baa1ba_boxOk 26 ⟨255, 259, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_23 :
    ltS1baa1ba_boxOk 26 ⟨259, 263, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_24 :
    ltS1baa1ba_boxOk 26 ⟨263, 267, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_25 :
    ltS1baa1ba_boxOk 26 ⟨267, 271, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_26 :
    ltS1baa1ba_boxOk 26 ⟨271, 275, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_27 :
    ltS1baa1ba_boxOk 26 ⟨275, 279, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_28 :
    ltS1baa1ba_boxOk 26 ⟨279, 283, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_29 :
    ltS1baa1ba_boxOk 26 ⟨283, 291, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_30 :
    ltS1baa1ba_boxOk 26 ⟨291, 299, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_31 :
    ltS1baa1ba_boxOk 26 ⟨299, 307, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_32 :
    ltS1baa1ba_boxOk 26 ⟨307, 315, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_33 :
    ltS1baa1ba_boxOk 26 ⟨315, 323, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_34 :
    ltS1baa1ba_boxOk 26 ⟨323, 331, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_35 :
    ltS1baa1ba_boxOk 26 ⟨331, 339, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_36 :
    ltS1baa1ba_boxOk 26 ⟨339, 347, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_37 :
    ltS1baa1ba_boxOk 26 ⟨347, 355, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_38 :
    ltS1baa1ba_boxOk 26 ⟨355, 363, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_39 :
    ltS1baa1ba_boxOk 26 ⟨363, 379, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_40 :
    ltS1baa1ba_boxOk 26 ⟨379, 395, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_41 :
    ltS1baa1ba_boxOk 26 ⟨395, 411, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_42 :
    ltS1baa1ba_boxOk 26 ⟨411, 427, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_43 :
    ltS1baa1ba_boxOk 26 ⟨427, 443, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_44 :
    ltS1baa1ba_boxOk 26 ⟨443, 459, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_45 :
    ltS1baa1ba_boxOk 26 ⟨459, 475, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_46 :
    ltS1baa1ba_boxOk 26 ⟨475, 491, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_47 :
    ltS1baa1ba_boxOk 26 ⟨491, 507, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_48 :
    ltS1baa1ba_boxOk 26 ⟨507, 523, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_49 :
    ltS1baa1ba_boxOk 26 ⟨523, 555, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp26_50 :
    ltS1baa1ba_boxOk 26 ⟨555, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1ba_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      26 70 1 27 1 ltS1baa1ba_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp26_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp28_0 :
    ltS1baa1ba_boxOk 28 ⟨232, 233, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_1 :
    ltS1baa1ba_boxOk 28 ⟨233, 234, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_2 :
    ltS1baa1ba_boxOk 28 ⟨234, 235, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_3 :
    ltS1baa1ba_boxOk 28 ⟨235, 236, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_4 :
    ltS1baa1ba_boxOk 28 ⟨236, 237, 8, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_5 :
    ltS1baa1ba_boxOk 28 ⟨237, 238, 8, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_6 :
    ltS1baa1ba_boxOk 28 ⟨238, 239, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_7 :
    ltS1baa1ba_boxOk 28 ⟨239, 241, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_8 :
    ltS1baa1ba_boxOk 28 ⟨241, 243, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_9 :
    ltS1baa1ba_boxOk 28 ⟨243, 245, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_10 :
    ltS1baa1ba_boxOk 28 ⟨245, 247, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_11 :
    ltS1baa1ba_boxOk 28 ⟨247, 249, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_12 :
    ltS1baa1ba_boxOk 28 ⟨249, 251, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_13 :
    ltS1baa1ba_boxOk 28 ⟨251, 253, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_14 :
    ltS1baa1ba_boxOk 28 ⟨253, 255, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_15 :
    ltS1baa1ba_boxOk 28 ⟨255, 257, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_16 :
    ltS1baa1ba_boxOk 28 ⟨257, 261, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_17 :
    ltS1baa1ba_boxOk 28 ⟨261, 265, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_18 :
    ltS1baa1ba_boxOk 28 ⟨265, 269, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_19 :
    ltS1baa1ba_boxOk 28 ⟨269, 273, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_20 :
    ltS1baa1ba_boxOk 28 ⟨273, 277, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_21 :
    ltS1baa1ba_boxOk 28 ⟨277, 281, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_22 :
    ltS1baa1ba_boxOk 28 ⟨281, 285, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_23 :
    ltS1baa1ba_boxOk 28 ⟨285, 289, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_24 :
    ltS1baa1ba_boxOk 28 ⟨289, 293, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_25 :
    ltS1baa1ba_boxOk 28 ⟨293, 297, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_26 :
    ltS1baa1ba_boxOk 28 ⟨297, 305, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_27 :
    ltS1baa1ba_boxOk 28 ⟨305, 313, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_28 :
    ltS1baa1ba_boxOk 28 ⟨313, 321, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_29 :
    ltS1baa1ba_boxOk 28 ⟨321, 329, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_30 :
    ltS1baa1ba_boxOk 28 ⟨329, 337, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_31 :
    ltS1baa1ba_boxOk 28 ⟨337, 345, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_32 :
    ltS1baa1ba_boxOk 28 ⟨345, 353, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_33 :
    ltS1baa1ba_boxOk 28 ⟨353, 361, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_34 :
    ltS1baa1ba_boxOk 28 ⟨361, 369, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_35 :
    ltS1baa1ba_boxOk 28 ⟨369, 377, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_36 :
    ltS1baa1ba_boxOk 28 ⟨377, 393, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_37 :
    ltS1baa1ba_boxOk 28 ⟨393, 409, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_38 :
    ltS1baa1ba_boxOk 28 ⟨409, 425, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_39 :
    ltS1baa1ba_boxOk 28 ⟨425, 441, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_40 :
    ltS1baa1ba_boxOk 28 ⟨441, 457, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_41 :
    ltS1baa1ba_boxOk 28 ⟨457, 473, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_42 :
    ltS1baa1ba_boxOk 28 ⟨473, 489, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_43 :
    ltS1baa1ba_boxOk 28 ⟨489, 505, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_44 :
    ltS1baa1ba_boxOk 28 ⟨505, 521, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_45 :
    ltS1baa1ba_boxOk 28 ⟨521, 537, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp28_46 :
    ltS1baa1ba_boxOk 28 ⟨537, 560, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1ba_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      28 70 1 29 1 ltS1baa1ba_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp28_46 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp30_0 :
    ltS1baa1ba_boxOk 30 ⟨248, 249, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_1 :
    ltS1baa1ba_boxOk 30 ⟨249, 250, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_2 :
    ltS1baa1ba_boxOk 30 ⟨250, 251, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_3 :
    ltS1baa1ba_boxOk 30 ⟨251, 252, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_4 :
    ltS1baa1ba_boxOk 30 ⟨252, 253, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_5 :
    ltS1baa1ba_boxOk 30 ⟨253, 254, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_6 :
    ltS1baa1ba_boxOk 30 ⟨127, 128, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_7 :
    ltS1baa1ba_boxOk 30 ⟨128, 129, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_8 :
    ltS1baa1ba_boxOk 30 ⟨129, 130, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_9 :
    ltS1baa1ba_boxOk 30 ⟨130, 131, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_10 :
    ltS1baa1ba_boxOk 30 ⟨131, 132, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_11 :
    ltS1baa1ba_boxOk 30 ⟨132, 133, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_12 :
    ltS1baa1ba_boxOk 30 ⟨133, 134, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_13 :
    ltS1baa1ba_boxOk 30 ⟨134, 135, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_14 :
    ltS1baa1ba_boxOk 30 ⟨135, 137, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_15 :
    ltS1baa1ba_boxOk 30 ⟨137, 139, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_16 :
    ltS1baa1ba_boxOk 30 ⟨139, 141, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_17 :
    ltS1baa1ba_boxOk 30 ⟨141, 143, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_18 :
    ltS1baa1ba_boxOk 30 ⟨143, 145, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_19 :
    ltS1baa1ba_boxOk 30 ⟨145, 147, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_20 :
    ltS1baa1ba_boxOk 30 ⟨147, 149, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_21 :
    ltS1baa1ba_boxOk 30 ⟨149, 151, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_22 :
    ltS1baa1ba_boxOk 30 ⟨151, 153, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_23 :
    ltS1baa1ba_boxOk 30 ⟨153, 155, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_24 :
    ltS1baa1ba_boxOk 30 ⟨155, 159, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_25 :
    ltS1baa1ba_boxOk 30 ⟨159, 163, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_26 :
    ltS1baa1ba_boxOk 30 ⟨163, 167, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_27 :
    ltS1baa1ba_boxOk 30 ⟨167, 171, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_28 :
    ltS1baa1ba_boxOk 30 ⟨171, 175, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_29 :
    ltS1baa1ba_boxOk 30 ⟨175, 179, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_30 :
    ltS1baa1ba_boxOk 30 ⟨179, 183, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_31 :
    ltS1baa1ba_boxOk 30 ⟨183, 187, 4, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_32 :
    ltS1baa1ba_boxOk 30 ⟨187, 191, 4, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_33 :
    ltS1baa1ba_boxOk 30 ⟨191, 195, 4, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_34 :
    ltS1baa1ba_boxOk 30 ⟨195, 203, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_35 :
    ltS1baa1ba_boxOk 30 ⟨203, 211, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_36 :
    ltS1baa1ba_boxOk 30 ⟨211, 219, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_37 :
    ltS1baa1ba_boxOk 30 ⟨219, 227, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_38 :
    ltS1baa1ba_boxOk 30 ⟨227, 235, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_39 :
    ltS1baa1ba_boxOk 30 ⟨235, 243, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_40 :
    ltS1baa1ba_boxOk 30 ⟨243, 251, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_41 :
    ltS1baa1ba_boxOk 30 ⟨251, 259, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_42 :
    ltS1baa1ba_boxOk 30 ⟨259, 267, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp30_43 :
    ltS1baa1ba_boxOk 30 ⟨267, 280, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1ba_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      30 70 1 31 1 ltS1baa1ba_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp30_43 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp32_0 :
    ltS1baa1ba_boxOk 32 ⟨264, 265, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_1 :
    ltS1baa1ba_boxOk 32 ⟨265, 266, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_2 :
    ltS1baa1ba_boxOk 32 ⟨266, 267, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_3 :
    ltS1baa1ba_boxOk 32 ⟨267, 268, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_4 :
    ltS1baa1ba_boxOk 32 ⟨268, 269, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_5 :
    ltS1baa1ba_boxOk 32 ⟨269, 271, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_6 :
    ltS1baa1ba_boxOk 32 ⟨271, 273, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_7 :
    ltS1baa1ba_boxOk 32 ⟨273, 275, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_8 :
    ltS1baa1ba_boxOk 32 ⟨275, 277, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_9 :
    ltS1baa1ba_boxOk 32 ⟨277, 279, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_10 :
    ltS1baa1ba_boxOk 32 ⟨279, 281, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_11 :
    ltS1baa1ba_boxOk 32 ⟨281, 283, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_12 :
    ltS1baa1ba_boxOk 32 ⟨283, 285, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_13 :
    ltS1baa1ba_boxOk 32 ⟨285, 289, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_14 :
    ltS1baa1ba_boxOk 32 ⟨289, 293, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_15 :
    ltS1baa1ba_boxOk 32 ⟨293, 297, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_16 :
    ltS1baa1ba_boxOk 32 ⟨297, 301, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_17 :
    ltS1baa1ba_boxOk 32 ⟨301, 305, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_18 :
    ltS1baa1ba_boxOk 32 ⟨305, 309, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_19 :
    ltS1baa1ba_boxOk 32 ⟨309, 313, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_20 :
    ltS1baa1ba_boxOk 32 ⟨313, 317, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_21 :
    ltS1baa1ba_boxOk 32 ⟨317, 321, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_22 :
    ltS1baa1ba_boxOk 32 ⟨321, 329, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_23 :
    ltS1baa1ba_boxOk 32 ⟨329, 337, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_24 :
    ltS1baa1ba_boxOk 32 ⟨337, 345, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_25 :
    ltS1baa1ba_boxOk 32 ⟨345, 353, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_26 :
    ltS1baa1ba_boxOk 32 ⟨353, 361, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_27 :
    ltS1baa1ba_boxOk 32 ⟨361, 369, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_28 :
    ltS1baa1ba_boxOk 32 ⟨369, 377, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_29 :
    ltS1baa1ba_boxOk 32 ⟨377, 385, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_30 :
    ltS1baa1ba_boxOk 32 ⟨385, 393, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_31 :
    ltS1baa1ba_boxOk 32 ⟨393, 401, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_32 :
    ltS1baa1ba_boxOk 32 ⟨401, 417, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_33 :
    ltS1baa1ba_boxOk 32 ⟨417, 433, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_34 :
    ltS1baa1ba_boxOk 32 ⟨433, 449, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_35 :
    ltS1baa1ba_boxOk 32 ⟨449, 465, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_36 :
    ltS1baa1ba_boxOk 32 ⟨465, 481, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_37 :
    ltS1baa1ba_boxOk 32 ⟨481, 497, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_38 :
    ltS1baa1ba_boxOk 32 ⟨497, 513, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_39 :
    ltS1baa1ba_boxOk 32 ⟨513, 529, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_40 :
    ltS1baa1ba_boxOk 32 ⟨1058, 1089, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp32_41 :
    ltS1baa1ba_boxOk 32 ⟨1089, 1120, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1ba_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      32 70 1 33 1 ltS1baa1ba_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp32_41 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1ba_sp34_0 :
    ltS1baa1ba_boxOk 34 ⟨280, 281, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_1 :
    ltS1baa1ba_boxOk 34 ⟨281, 282, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_2 :
    ltS1baa1ba_boxOk 34 ⟨282, 283, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_3 :
    ltS1baa1ba_boxOk 34 ⟨283, 284, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_4 :
    ltS1baa1ba_boxOk 34 ⟨142, 143, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_5 :
    ltS1baa1ba_boxOk 34 ⟨143, 144, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_6 :
    ltS1baa1ba_boxOk 34 ⟨144, 145, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_7 :
    ltS1baa1ba_boxOk 34 ⟨145, 146, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_8 :
    ltS1baa1ba_boxOk 34 ⟨146, 147, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_9 :
    ltS1baa1ba_boxOk 34 ⟨147, 148, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_10 :
    ltS1baa1ba_boxOk 34 ⟨148, 149, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_11 :
    ltS1baa1ba_boxOk 34 ⟨149, 150, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_12 :
    ltS1baa1ba_boxOk 34 ⟨75, 76, 2, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_13 :
    ltS1baa1ba_boxOk 34 ⟨76, 77, 2, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_14 :
    ltS1baa1ba_boxOk 34 ⟨77, 78, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_15 :
    ltS1baa1ba_boxOk 34 ⟨78, 79, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_16 :
    ltS1baa1ba_boxOk 34 ⟨79, 80, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_17 :
    ltS1baa1ba_boxOk 34 ⟨80, 81, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_18 :
    ltS1baa1ba_boxOk 34 ⟨81, 82, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_19 :
    ltS1baa1ba_boxOk 34 ⟨82, 83, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_20 :
    ltS1baa1ba_boxOk 34 ⟨83, 84, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_21 :
    ltS1baa1ba_boxOk 34 ⟨42, 43, 1, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_22 :
    ltS1baa1ba_boxOk 34 ⟨43, 44, 1, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_23 :
    ltS1baa1ba_boxOk 34 ⟨44, 45, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_24 :
    ltS1baa1ba_boxOk 34 ⟨45, 46, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_25 :
    ltS1baa1ba_boxOk 34 ⟨46, 47, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_26 :
    ltS1baa1ba_boxOk 34 ⟨47, 48, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_27 :
    ltS1baa1ba_boxOk 34 ⟨48, 49, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_28 :
    ltS1baa1ba_boxOk 34 ⟨49, 50, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_29 :
    ltS1baa1ba_boxOk 34 ⟨50, 51, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_30 :
    ltS1baa1ba_boxOk 34 ⟨51, 52, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_31 :
    ltS1baa1ba_boxOk 34 ⟨52, 54, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_32 :
    ltS1baa1ba_boxOk 34 ⟨54, 56, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_33 :
    ltS1baa1ba_boxOk 34 ⟨56, 58, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_34 :
    ltS1baa1ba_boxOk 34 ⟨58, 60, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_35 :
    ltS1baa1ba_boxOk 34 ⟨60, 62, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_36 :
    ltS1baa1ba_boxOk 34 ⟨62, 64, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_37 :
    ltS1baa1ba_boxOk 34 ⟨64, 66, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_38 :
    ltS1baa1ba_boxOk 34 ⟨66, 68, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp34_39 :
    ltS1baa1ba_boxOk 34 ⟨68, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1ba_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      34 70 1 35 1 ltS1baa1ba_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp34_39 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
