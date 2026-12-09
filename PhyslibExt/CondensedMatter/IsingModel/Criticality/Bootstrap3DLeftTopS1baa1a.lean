/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aSp9

/-!
# Single Spin Final for `[0.5016875, 0.50178125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..68]` for `ltS1baa1a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1a_sp40_0 :
    ltS1baa1a_boxOk 40 ⟨328, 329, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_1 :
    ltS1baa1a_boxOk 40 ⟨329, 330, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_2 :
    ltS1baa1a_boxOk 40 ⟨165, 166, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_3 :
    ltS1baa1a_boxOk 40 ⟨166, 167, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_4 :
    ltS1baa1a_boxOk 40 ⟨167, 168, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_5 :
    ltS1baa1a_boxOk 40 ⟨168, 169, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_6 :
    ltS1baa1a_boxOk 40 ⟨169, 170, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_7 :
    ltS1baa1a_boxOk 40 ⟨170, 171, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_8 :
    ltS1baa1a_boxOk 40 ⟨171, 173, 4, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_9 :
    ltS1baa1a_boxOk 40 ⟨173, 175, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_10 :
    ltS1baa1a_boxOk 40 ⟨175, 177, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_11 :
    ltS1baa1a_boxOk 40 ⟨177, 179, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_12 :
    ltS1baa1a_boxOk 40 ⟨179, 181, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_13 :
    ltS1baa1a_boxOk 40 ⟨181, 183, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_14 :
    ltS1baa1a_boxOk 40 ⟨183, 185, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_15 :
    ltS1baa1a_boxOk 40 ⟨185, 187, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_16 :
    ltS1baa1a_boxOk 40 ⟨187, 191, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_17 :
    ltS1baa1a_boxOk 40 ⟨191, 195, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_18 :
    ltS1baa1a_boxOk 40 ⟨195, 199, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_19 :
    ltS1baa1a_boxOk 40 ⟨199, 203, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_20 :
    ltS1baa1a_boxOk 40 ⟨203, 207, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_21 :
    ltS1baa1a_boxOk 40 ⟨207, 211, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_22 :
    ltS1baa1a_boxOk 40 ⟨211, 215, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_23 :
    ltS1baa1a_boxOk 40 ⟨215, 219, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_24 :
    ltS1baa1a_boxOk 40 ⟨219, 223, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_25 :
    ltS1baa1a_boxOk 40 ⟨223, 231, 4, 8, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_26 :
    ltS1baa1a_boxOk 40 ⟨231, 239, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_27 :
    ltS1baa1a_boxOk 40 ⟨239, 247, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_28 :
    ltS1baa1a_boxOk 40 ⟨247, 255, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_29 :
    ltS1baa1a_boxOk 40 ⟨255, 263, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_30 :
    ltS1baa1a_boxOk 40 ⟨263, 271, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_31 :
    ltS1baa1a_boxOk 40 ⟨271, 280, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      40 70 1 41 1 ltS1baa1a_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp40_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp42_0 :
    ltS1baa1a_boxOk 42 ⟨344, 345, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_1 :
    ltS1baa1a_boxOk 42 ⟨345, 347, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_2 :
    ltS1baa1a_boxOk 42 ⟨347, 349, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_3 :
    ltS1baa1a_boxOk 42 ⟨349, 351, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_4 :
    ltS1baa1a_boxOk 42 ⟨351, 353, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_5 :
    ltS1baa1a_boxOk 42 ⟨353, 355, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_6 :
    ltS1baa1a_boxOk 42 ⟨355, 357, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_7 :
    ltS1baa1a_boxOk 42 ⟨357, 361, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_8 :
    ltS1baa1a_boxOk 42 ⟨361, 365, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_9 :
    ltS1baa1a_boxOk 42 ⟨365, 369, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_10 :
    ltS1baa1a_boxOk 42 ⟨369, 373, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_11 :
    ltS1baa1a_boxOk 42 ⟨373, 377, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_12 :
    ltS1baa1a_boxOk 42 ⟨377, 381, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_13 :
    ltS1baa1a_boxOk 42 ⟨381, 385, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_14 :
    ltS1baa1a_boxOk 42 ⟨385, 389, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_15 :
    ltS1baa1a_boxOk 42 ⟨389, 397, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_16 :
    ltS1baa1a_boxOk 42 ⟨397, 405, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_17 :
    ltS1baa1a_boxOk 42 ⟨405, 413, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_18 :
    ltS1baa1a_boxOk 42 ⟨413, 421, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_19 :
    ltS1baa1a_boxOk 42 ⟨421, 429, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_20 :
    ltS1baa1a_boxOk 42 ⟨429, 437, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_21 :
    ltS1baa1a_boxOk 42 ⟨437, 445, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_22 :
    ltS1baa1a_boxOk 42 ⟨445, 453, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_23 :
    ltS1baa1a_boxOk 42 ⟨453, 461, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_24 :
    ltS1baa1a_boxOk 42 ⟨461, 477, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_25 :
    ltS1baa1a_boxOk 42 ⟨477, 493, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_26 :
    ltS1baa1a_boxOk 42 ⟨493, 509, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_27 :
    ltS1baa1a_boxOk 42 ⟨509, 525, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_28 :
    ltS1baa1a_boxOk 42 ⟨525, 541, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_29 :
    ltS1baa1a_boxOk 42 ⟨541, 560, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      42 70 1 43 1 ltS1baa1a_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp42_29 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp44_0 :
    ltS1baa1a_boxOk 44 ⟨180, 181, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_1 :
    ltS1baa1a_boxOk 44 ⟨181, 182, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_2 :
    ltS1baa1a_boxOk 44 ⟨182, 183, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_3 :
    ltS1baa1a_boxOk 44 ⟨183, 184, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_4 :
    ltS1baa1a_boxOk 44 ⟨184, 185, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_5 :
    ltS1baa1a_boxOk 44 ⟨185, 186, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_6 :
    ltS1baa1a_boxOk 44 ⟨93, 94, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_7 :
    ltS1baa1a_boxOk 44 ⟨94, 95, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_8 :
    ltS1baa1a_boxOk 44 ⟨95, 96, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_9 :
    ltS1baa1a_boxOk 44 ⟨96, 97, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_10 :
    ltS1baa1a_boxOk 44 ⟨97, 98, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_11 :
    ltS1baa1a_boxOk 44 ⟨98, 99, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_12 :
    ltS1baa1a_boxOk 44 ⟨99, 100, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_13 :
    ltS1baa1a_boxOk 44 ⟨100, 101, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_14 :
    ltS1baa1a_boxOk 44 ⟨101, 103, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_15 :
    ltS1baa1a_boxOk 44 ⟨103, 105, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_16 :
    ltS1baa1a_boxOk 44 ⟨105, 107, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_17 :
    ltS1baa1a_boxOk 44 ⟨107, 109, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_18 :
    ltS1baa1a_boxOk 44 ⟨109, 111, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_19 :
    ltS1baa1a_boxOk 44 ⟨111, 113, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_20 :
    ltS1baa1a_boxOk 44 ⟨113, 115, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_21 :
    ltS1baa1a_boxOk 44 ⟨115, 117, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_22 :
    ltS1baa1a_boxOk 44 ⟨117, 119, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_23 :
    ltS1baa1a_boxOk 44 ⟨119, 123, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_24 :
    ltS1baa1a_boxOk 44 ⟨123, 127, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_25 :
    ltS1baa1a_boxOk 44 ⟨127, 131, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_26 :
    ltS1baa1a_boxOk 44 ⟨131, 135, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_27 :
    ltS1baa1a_boxOk 44 ⟨135, 140, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      44 70 1 45 1 ltS1baa1a_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp44_27 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp46_0 :
    ltS1baa1a_boxOk 46 ⟨188, 189, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_1 :
    ltS1baa1a_boxOk 46 ⟨189, 190, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_2 :
    ltS1baa1a_boxOk 46 ⟨190, 191, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_3 :
    ltS1baa1a_boxOk 46 ⟨191, 192, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_4 :
    ltS1baa1a_boxOk 46 ⟨192, 193, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_5 :
    ltS1baa1a_boxOk 46 ⟨193, 194, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_6 :
    ltS1baa1a_boxOk 46 ⟨97, 98, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_7 :
    ltS1baa1a_boxOk 46 ⟨98, 99, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_8 :
    ltS1baa1a_boxOk 46 ⟨99, 100, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_9 :
    ltS1baa1a_boxOk 46 ⟨100, 101, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_10 :
    ltS1baa1a_boxOk 46 ⟨101, 102, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_11 :
    ltS1baa1a_boxOk 46 ⟨102, 103, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_12 :
    ltS1baa1a_boxOk 46 ⟨103, 104, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_13 :
    ltS1baa1a_boxOk 46 ⟨52, 53, 1, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_14 :
    ltS1baa1a_boxOk 46 ⟨53, 54, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_15 :
    ltS1baa1a_boxOk 46 ⟨54, 55, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_16 :
    ltS1baa1a_boxOk 46 ⟨55, 56, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_17 :
    ltS1baa1a_boxOk 46 ⟨56, 57, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_18 :
    ltS1baa1a_boxOk 46 ⟨57, 58, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_19 :
    ltS1baa1a_boxOk 46 ⟨58, 59, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_20 :
    ltS1baa1a_boxOk 46 ⟨59, 60, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_21 :
    ltS1baa1a_boxOk 46 ⟨60, 61, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_22 :
    ltS1baa1a_boxOk 46 ⟨61, 63, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_23 :
    ltS1baa1a_boxOk 46 ⟨63, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_24 :
    ltS1baa1a_boxOk 46 ⟨65, 67, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_25 :
    ltS1baa1a_boxOk 46 ⟨134, 137, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_26 :
    ltS1baa1a_boxOk 46 ⟨137, 140, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      46 70 1 47 1 ltS1baa1a_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp46_26 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp48_0 :
    ltS1baa1a_boxOk 48 ⟨196, 197, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_1 :
    ltS1baa1a_boxOk 48 ⟨197, 198, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_2 :
    ltS1baa1a_boxOk 48 ⟨198, 199, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_3 :
    ltS1baa1a_boxOk 48 ⟨199, 200, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_4 :
    ltS1baa1a_boxOk 48 ⟨200, 201, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_5 :
    ltS1baa1a_boxOk 48 ⟨201, 203, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_6 :
    ltS1baa1a_boxOk 48 ⟨203, 205, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_7 :
    ltS1baa1a_boxOk 48 ⟨205, 207, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_8 :
    ltS1baa1a_boxOk 48 ⟨207, 209, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_9 :
    ltS1baa1a_boxOk 48 ⟨209, 211, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_10 :
    ltS1baa1a_boxOk 48 ⟨211, 213, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_11 :
    ltS1baa1a_boxOk 48 ⟨213, 215, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_12 :
    ltS1baa1a_boxOk 48 ⟨215, 219, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_13 :
    ltS1baa1a_boxOk 48 ⟨219, 223, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_14 :
    ltS1baa1a_boxOk 48 ⟨223, 227, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_15 :
    ltS1baa1a_boxOk 48 ⟨227, 231, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_16 :
    ltS1baa1a_boxOk 48 ⟨231, 235, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_17 :
    ltS1baa1a_boxOk 48 ⟨235, 239, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_18 :
    ltS1baa1a_boxOk 48 ⟨239, 243, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_19 :
    ltS1baa1a_boxOk 48 ⟨243, 247, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_20 :
    ltS1baa1a_boxOk 48 ⟨247, 251, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_21 :
    ltS1baa1a_boxOk 48 ⟨251, 259, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_22 :
    ltS1baa1a_boxOk 48 ⟨259, 267, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_23 :
    ltS1baa1a_boxOk 48 ⟨534, 547, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_24 :
    ltS1baa1a_boxOk 48 ⟨547, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      48 70 1 49 1 ltS1baa1a_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp48_24 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp50_0 :
    ltS1baa1a_boxOk 50 ⟨204, 205, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_1 :
    ltS1baa1a_boxOk 50 ⟨205, 206, 4, 10, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_2 :
    ltS1baa1a_boxOk 50 ⟨206, 207, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_3 :
    ltS1baa1a_boxOk 50 ⟨207, 208, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_4 :
    ltS1baa1a_boxOk 50 ⟨208, 209, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_5 :
    ltS1baa1a_boxOk 50 ⟨209, 211, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_6 :
    ltS1baa1a_boxOk 50 ⟨211, 213, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_7 :
    ltS1baa1a_boxOk 50 ⟨213, 215, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_8 :
    ltS1baa1a_boxOk 50 ⟨215, 217, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_9 :
    ltS1baa1a_boxOk 50 ⟨217, 219, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_10 :
    ltS1baa1a_boxOk 50 ⟨219, 221, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_11 :
    ltS1baa1a_boxOk 50 ⟨221, 223, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_12 :
    ltS1baa1a_boxOk 50 ⟨223, 227, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_13 :
    ltS1baa1a_boxOk 50 ⟨227, 231, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_14 :
    ltS1baa1a_boxOk 50 ⟨231, 235, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_15 :
    ltS1baa1a_boxOk 50 ⟨235, 239, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_16 :
    ltS1baa1a_boxOk 50 ⟨239, 243, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_17 :
    ltS1baa1a_boxOk 50 ⟨243, 247, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_18 :
    ltS1baa1a_boxOk 50 ⟨247, 251, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_19 :
    ltS1baa1a_boxOk 50 ⟨251, 255, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_20 :
    ltS1baa1a_boxOk 50 ⟨255, 259, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_21 :
    ltS1baa1a_boxOk 50 ⟨259, 267, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_22 :
    ltS1baa1a_boxOk 50 ⟨534, 547, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_23 :
    ltS1baa1a_boxOk 50 ⟨547, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      50 70 1 51 1 ltS1baa1a_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp50_23 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp52_0 :
    ltS1baa1a_boxOk 52 ⟨212, 213, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_1 :
    ltS1baa1a_boxOk 52 ⟨213, 214, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_2 :
    ltS1baa1a_boxOk 52 ⟨214, 215, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_3 :
    ltS1baa1a_boxOk 52 ⟨215, 216, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_4 :
    ltS1baa1a_boxOk 52 ⟨108, 109, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_5 :
    ltS1baa1a_boxOk 52 ⟨109, 110, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_6 :
    ltS1baa1a_boxOk 52 ⟨110, 111, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_7 :
    ltS1baa1a_boxOk 52 ⟨111, 112, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_8 :
    ltS1baa1a_boxOk 52 ⟨112, 113, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_9 :
    ltS1baa1a_boxOk 52 ⟨113, 114, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_10 :
    ltS1baa1a_boxOk 52 ⟨114, 115, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_11 :
    ltS1baa1a_boxOk 52 ⟨115, 117, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_12 :
    ltS1baa1a_boxOk 52 ⟨117, 119, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_13 :
    ltS1baa1a_boxOk 52 ⟨119, 121, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_14 :
    ltS1baa1a_boxOk 52 ⟨121, 123, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_15 :
    ltS1baa1a_boxOk 52 ⟨123, 125, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_16 :
    ltS1baa1a_boxOk 52 ⟨125, 127, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_17 :
    ltS1baa1a_boxOk 52 ⟨127, 129, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_18 :
    ltS1baa1a_boxOk 52 ⟨129, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_19 :
    ltS1baa1a_boxOk 52 ⟨131, 133, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_20 :
    ltS1baa1a_boxOk 52 ⟨133, 137, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_21 :
    ltS1baa1a_boxOk 52 ⟨137, 140, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      52 70 1 53 1 ltS1baa1a_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp52_21 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp54_0 :
    ltS1baa1a_boxOk 54 ⟨220, 221, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_1 :
    ltS1baa1a_boxOk 54 ⟨221, 222, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_2 :
    ltS1baa1a_boxOk 54 ⟨222, 223, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_3 :
    ltS1baa1a_boxOk 54 ⟨223, 224, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_4 :
    ltS1baa1a_boxOk 54 ⟨112, 113, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_5 :
    ltS1baa1a_boxOk 54 ⟨113, 114, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_6 :
    ltS1baa1a_boxOk 54 ⟨114, 115, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_7 :
    ltS1baa1a_boxOk 54 ⟨115, 116, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_8 :
    ltS1baa1a_boxOk 54 ⟨116, 117, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_9 :
    ltS1baa1a_boxOk 54 ⟨117, 118, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_10 :
    ltS1baa1a_boxOk 54 ⟨118, 119, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_11 :
    ltS1baa1a_boxOk 54 ⟨119, 121, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_12 :
    ltS1baa1a_boxOk 54 ⟨121, 123, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_13 :
    ltS1baa1a_boxOk 54 ⟨123, 125, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_14 :
    ltS1baa1a_boxOk 54 ⟨125, 127, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_15 :
    ltS1baa1a_boxOk 54 ⟨127, 129, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_16 :
    ltS1baa1a_boxOk 54 ⟨129, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_17 :
    ltS1baa1a_boxOk 54 ⟨131, 133, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_18 :
    ltS1baa1a_boxOk 54 ⟨133, 135, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_19 :
    ltS1baa1a_boxOk 54 ⟨135, 139, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_20 :
    ltS1baa1a_boxOk 54 ⟨139, 140, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      54 70 1 55 1 ltS1baa1a_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp54_20 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp56_0 :
    ltS1baa1a_boxOk 56 ⟨228, 229, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_1 :
    ltS1baa1a_boxOk 56 ⟨229, 230, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_2 :
    ltS1baa1a_boxOk 56 ⟨230, 231, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_3 :
    ltS1baa1a_boxOk 56 ⟨231, 232, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_4 :
    ltS1baa1a_boxOk 56 ⟨116, 117, 2, 6, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_5 :
    ltS1baa1a_boxOk 56 ⟨117, 118, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_6 :
    ltS1baa1a_boxOk 56 ⟨118, 119, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_7 :
    ltS1baa1a_boxOk 56 ⟨119, 120, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_8 :
    ltS1baa1a_boxOk 56 ⟨120, 121, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_9 :
    ltS1baa1a_boxOk 56 ⟨121, 122, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_10 :
    ltS1baa1a_boxOk 56 ⟨61, 62, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_11 :
    ltS1baa1a_boxOk 56 ⟨62, 63, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_12 :
    ltS1baa1a_boxOk 56 ⟨63, 64, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_13 :
    ltS1baa1a_boxOk 56 ⟨64, 65, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_14 :
    ltS1baa1a_boxOk 56 ⟨65, 66, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_15 :
    ltS1baa1a_boxOk 56 ⟨66, 67, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_16 :
    ltS1baa1a_boxOk 56 ⟨67, 68, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_17 :
    ltS1baa1a_boxOk 56 ⟨68, 69, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_18 :
    ltS1baa1a_boxOk 56 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      56 70 1 57 1 ltS1baa1a_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp56_18 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp58_0 :
    ltS1baa1a_boxOk 58 ⟨236, 237, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_1 :
    ltS1baa1a_boxOk 58 ⟨237, 238, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_2 :
    ltS1baa1a_boxOk 58 ⟨238, 239, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_3 :
    ltS1baa1a_boxOk 58 ⟨239, 241, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_4 :
    ltS1baa1a_boxOk 58 ⟨241, 243, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_5 :
    ltS1baa1a_boxOk 58 ⟨243, 245, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_6 :
    ltS1baa1a_boxOk 58 ⟨245, 247, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_7 :
    ltS1baa1a_boxOk 58 ⟨247, 249, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_8 :
    ltS1baa1a_boxOk 58 ⟨249, 251, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_9 :
    ltS1baa1a_boxOk 58 ⟨251, 253, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_10 :
    ltS1baa1a_boxOk 58 ⟨253, 257, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_11 :
    ltS1baa1a_boxOk 58 ⟨257, 261, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_12 :
    ltS1baa1a_boxOk 58 ⟨261, 265, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_13 :
    ltS1baa1a_boxOk 58 ⟨265, 269, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_14 :
    ltS1baa1a_boxOk 58 ⟨269, 273, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_15 :
    ltS1baa1a_boxOk 58 ⟨546, 553, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_16 :
    ltS1baa1a_boxOk 58 ⟨553, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      58 70 1 59 1 ltS1baa1a_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp58_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp60_0 :
    ltS1baa1a_boxOk 60 ⟨244, 245, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_1 :
    ltS1baa1a_boxOk 60 ⟨245, 246, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_2 :
    ltS1baa1a_boxOk 60 ⟨246, 247, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_3 :
    ltS1baa1a_boxOk 60 ⟨247, 249, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_4 :
    ltS1baa1a_boxOk 60 ⟨249, 251, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_5 :
    ltS1baa1a_boxOk 60 ⟨251, 253, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_6 :
    ltS1baa1a_boxOk 60 ⟨253, 255, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_7 :
    ltS1baa1a_boxOk 60 ⟨255, 257, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_8 :
    ltS1baa1a_boxOk 60 ⟨257, 259, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_9 :
    ltS1baa1a_boxOk 60 ⟨259, 263, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_10 :
    ltS1baa1a_boxOk 60 ⟨263, 267, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_11 :
    ltS1baa1a_boxOk 60 ⟨267, 271, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_12 :
    ltS1baa1a_boxOk 60 ⟨271, 275, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_13 :
    ltS1baa1a_boxOk 60 ⟨275, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp60_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      60 70 1 61 1 ltS1baa1a_sp60_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp60_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp62_0 :
    ltS1baa1a_boxOk 62 ⟨252, 253, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_1 :
    ltS1baa1a_boxOk 62 ⟨253, 254, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_2 :
    ltS1baa1a_boxOk 62 ⟨127, 128, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_3 :
    ltS1baa1a_boxOk 62 ⟨128, 129, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_4 :
    ltS1baa1a_boxOk 62 ⟨129, 130, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_5 :
    ltS1baa1a_boxOk 62 ⟨130, 131, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_6 :
    ltS1baa1a_boxOk 62 ⟨131, 132, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_7 :
    ltS1baa1a_boxOk 62 ⟨132, 133, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_8 :
    ltS1baa1a_boxOk 62 ⟨133, 134, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_9 :
    ltS1baa1a_boxOk 62 ⟨67, 68, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_10 :
    ltS1baa1a_boxOk 62 ⟨68, 69, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_11 :
    ltS1baa1a_boxOk 62 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp62_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      62 70 1 63 1 ltS1baa1a_sp62_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp62_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp64_0 :
    ltS1baa1a_boxOk 64 ⟨260, 261, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_1 :
    ltS1baa1a_boxOk 64 ⟨261, 262, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_2 :
    ltS1baa1a_boxOk 64 ⟨131, 132, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_3 :
    ltS1baa1a_boxOk 64 ⟨132, 133, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_4 :
    ltS1baa1a_boxOk 64 ⟨133, 134, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_5 :
    ltS1baa1a_boxOk 64 ⟨134, 135, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_6 :
    ltS1baa1a_boxOk 64 ⟨135, 136, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_7 :
    ltS1baa1a_boxOk 64 ⟨136, 137, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_8 :
    ltS1baa1a_boxOk 64 ⟨137, 138, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_9 :
    ltS1baa1a_boxOk 64 ⟨69, 70, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp64_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      64 70 1 65 1 ltS1baa1a_sp64_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp64_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp66_0 :
    ltS1baa1a_boxOk 66 ⟨536, 539, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_1 :
    ltS1baa1a_boxOk 66 ⟨539, 542, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_2 :
    ltS1baa1a_boxOk 66 ⟨542, 545, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_3 :
    ltS1baa1a_boxOk 66 ⟨545, 548, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_4 :
    ltS1baa1a_boxOk 66 ⟨548, 551, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_5 :
    ltS1baa1a_boxOk 66 ⟨551, 554, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_6 :
    ltS1baa1a_boxOk 66 ⟨277, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp66_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      66 70 1 67 1 ltS1baa1a_sp66_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp66_6 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp68_0 :
    ltS1baa1a_boxOk 68 ⟨276, 277, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp68_1 :
    ltS1baa1a_boxOk 68 ⟨277, 278, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp68_2 :
    ltS1baa1a_boxOk 68 ⟨278, 279, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp68_3 :
    ltS1baa1a_boxOk 68 ⟨279, 280, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp68_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      68 70 1 69 1 ltS1baa1a_sp68_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp68_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp68_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp68_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp68_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp_all_ok :
    (List.range ltS1baa1a_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
        ℓ 70 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS1baa1a_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS1baa1a_sp2_ok
  | 1 => exact ltS1baa1a_sp4_ok
  | 2 => exact ltS1baa1a_sp6_ok
  | 3 => exact ltS1baa1a_sp8_ok
  | 4 => exact ltS1baa1a_sp10_ok
  | 5 => exact ltS1baa1a_sp12_ok
  | 6 => exact ltS1baa1a_sp14_ok
  | 7 => exact ltS1baa1a_sp16_ok
  | 8 => exact ltS1baa1a_sp18_ok
  | 9 => exact ltS1baa1a_sp20_ok
  | 10 => exact ltS1baa1a_sp22_ok
  | 11 => exact ltS1baa1a_sp24_ok
  | 12 => exact ltS1baa1a_sp26_ok
  | 13 => exact ltS1baa1a_sp28_ok
  | 14 => exact ltS1baa1a_sp30_ok
  | 15 => exact ltS1baa1a_sp32_ok
  | 16 => exact ltS1baa1a_sp34_ok
  | 17 => exact ltS1baa1a_sp36_ok
  | 18 => exact ltS1baa1a_sp38_ok
  | 19 => exact ltS1baa1a_sp40_ok
  | 20 => exact ltS1baa1a_sp42_ok
  | 21 => exact ltS1baa1a_sp44_ok
  | 22 => exact ltS1baa1a_sp46_ok
  | 23 => exact ltS1baa1a_sp48_ok
  | 24 => exact ltS1baa1a_sp50_ok
  | 25 => exact ltS1baa1a_sp52_ok
  | 26 => exact ltS1baa1a_sp54_ok
  | 27 => exact ltS1baa1a_sp56_ok
  | 28 => exact ltS1baa1a_sp58_ok
  | 29 => exact ltS1baa1a_sp60_ok
  | 30 => exact ltS1baa1a_sp62_ok
  | 31 => exact ltS1baa1a_sp64_ok
  | 32 => exact ltS1baa1a_sp66_ok
  | 33 => exact ltS1baa1a_sp68_ok
  | _ + 34 => simp [ltS1baa1a_spinSpins] at hidx

theorem ltS1baa1a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (16054 : ℝ) / 32000 ≤ ds) (hs1 : ds ≤ (16057 : ℝ) / 32000)
    (he0 : (109 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS1baa1a_excluded_of_spins ltS1baa1a_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
