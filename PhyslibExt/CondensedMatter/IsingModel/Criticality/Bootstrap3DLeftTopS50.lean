/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Sp9

/-!
# Single Spin Final for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..58]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp40_0 :
    ltS50_boxOk 40 ⟨164, 165, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_1 :
    ltS50_boxOk 40 ⟨165, 166, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_2 :
    ltS50_boxOk 40 ⟨166, 167, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_3 :
    ltS50_boxOk 40 ⟨167, 168, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_4 :
    ltS50_boxOk 40 ⟨84, 85, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_5 :
    ltS50_boxOk 40 ⟨85, 86, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_6 :
    ltS50_boxOk 40 ⟨86, 87, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_7 :
    ltS50_boxOk 40 ⟨87, 88, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_8 :
    ltS50_boxOk 40 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_9 :
    ltS50_boxOk 40 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_10 :
    ltS50_boxOk 40 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_11 :
    ltS50_boxOk 40 ⟨91, 92, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_12 :
    ltS50_boxOk 40 ⟨92, 93, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_13 :
    ltS50_boxOk 40 ⟨93, 95, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_14 :
    ltS50_boxOk 40 ⟨95, 97, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_15 :
    ltS50_boxOk 40 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_16 :
    ltS50_boxOk 40 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_17 :
    ltS50_boxOk 40 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_18 :
    ltS50_boxOk 40 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_19 :
    ltS50_boxOk 40 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_20 :
    ltS50_boxOk 40 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_21 :
    ltS50_boxOk 40 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_22 :
    ltS50_boxOk 40 ⟨111, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_23 :
    ltS50_boxOk 40 ⟨113, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_24 :
    ltS50_boxOk 40 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      40 60 1 41 1 ltS50_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp40_24 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp42_0 :
    ltS50_boxOk 42 ⟨172, 173, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_1 :
    ltS50_boxOk 42 ⟨173, 174, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_2 :
    ltS50_boxOk 42 ⟨174, 175, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_3 :
    ltS50_boxOk 42 ⟨175, 177, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_4 :
    ltS50_boxOk 42 ⟨177, 179, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_5 :
    ltS50_boxOk 42 ⟨179, 181, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_6 :
    ltS50_boxOk 42 ⟨181, 183, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_7 :
    ltS50_boxOk 42 ⟨183, 185, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_8 :
    ltS50_boxOk 42 ⟨185, 187, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_9 :
    ltS50_boxOk 42 ⟨187, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_10 :
    ltS50_boxOk 42 ⟨189, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_11 :
    ltS50_boxOk 42 ⟨191, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_12 :
    ltS50_boxOk 42 ⟨193, 197, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_13 :
    ltS50_boxOk 42 ⟨197, 201, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_14 :
    ltS50_boxOk 42 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_15 :
    ltS50_boxOk 42 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_16 :
    ltS50_boxOk 42 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_17 :
    ltS50_boxOk 42 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_18 :
    ltS50_boxOk 42 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_19 :
    ltS50_boxOk 42 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_20 :
    ltS50_boxOk 42 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_21 :
    ltS50_boxOk 42 ⟨229, 237, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_22 :
    ltS50_boxOk 42 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      42 60 1 43 1 ltS50_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp42_22 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp44_0 :
    ltS50_boxOk 44 ⟨180, 181, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_1 :
    ltS50_boxOk 44 ⟨181, 182, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_2 :
    ltS50_boxOk 44 ⟨91, 92, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_3 :
    ltS50_boxOk 44 ⟨92, 93, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_4 :
    ltS50_boxOk 44 ⟨93, 94, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_5 :
    ltS50_boxOk 44 ⟨94, 95, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_6 :
    ltS50_boxOk 44 ⟨95, 96, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_7 :
    ltS50_boxOk 44 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_8 :
    ltS50_boxOk 44 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_9 :
    ltS50_boxOk 44 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_10 :
    ltS50_boxOk 44 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_11 :
    ltS50_boxOk 44 ⟨50, 51, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_12 :
    ltS50_boxOk 44 ⟨51, 52, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_13 :
    ltS50_boxOk 44 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_14 :
    ltS50_boxOk 44 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_15 :
    ltS50_boxOk 44 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_16 :
    ltS50_boxOk 44 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_17 :
    ltS50_boxOk 44 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_18 :
    ltS50_boxOk 44 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_19 :
    ltS50_boxOk 44 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_20 :
    ltS50_boxOk 44 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      44 60 1 45 1 ltS50_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp44_20 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp46_0 :
    ltS50_boxOk 46 ⟨188, 189, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_1 :
    ltS50_boxOk 46 ⟨189, 190, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_2 :
    ltS50_boxOk 46 ⟨95, 96, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_3 :
    ltS50_boxOk 46 ⟨96, 97, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_4 :
    ltS50_boxOk 46 ⟨97, 98, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_5 :
    ltS50_boxOk 46 ⟨98, 99, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_6 :
    ltS50_boxOk 46 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_7 :
    ltS50_boxOk 46 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_8 :
    ltS50_boxOk 46 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_9 :
    ltS50_boxOk 46 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_10 :
    ltS50_boxOk 46 ⟨103, 105, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_11 :
    ltS50_boxOk 46 ⟨105, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_12 :
    ltS50_boxOk 46 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_13 :
    ltS50_boxOk 46 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_14 :
    ltS50_boxOk 46 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_15 :
    ltS50_boxOk 46 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_16 :
    ltS50_boxOk 46 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_17 :
    ltS50_boxOk 46 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      46 60 1 47 1 ltS50_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp46_17 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp48_0 :
    ltS50_boxOk 48 ⟨196, 197, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_1 :
    ltS50_boxOk 48 ⟨197, 199, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_2 :
    ltS50_boxOk 48 ⟨199, 201, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_3 :
    ltS50_boxOk 48 ⟨201, 203, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_4 :
    ltS50_boxOk 48 ⟨203, 205, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_5 :
    ltS50_boxOk 48 ⟨205, 207, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_6 :
    ltS50_boxOk 48 ⟨207, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_7 :
    ltS50_boxOk 48 ⟨209, 211, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_8 :
    ltS50_boxOk 48 ⟨211, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_9 :
    ltS50_boxOk 48 ⟨213, 217, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_10 :
    ltS50_boxOk 48 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_11 :
    ltS50_boxOk 48 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_12 :
    ltS50_boxOk 48 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_13 :
    ltS50_boxOk 48 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_14 :
    ltS50_boxOk 48 ⟨466, 473, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_15 :
    ltS50_boxOk 48 ⟨473, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      48 60 1 49 1 ltS50_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp48_15 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp50_0 :
    ltS50_boxOk 50 ⟨102, 103, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_1 :
    ltS50_boxOk 50 ⟨103, 104, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_2 :
    ltS50_boxOk 50 ⟨104, 105, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_3 :
    ltS50_boxOk 50 ⟨105, 106, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_4 :
    ltS50_boxOk 50 ⟨106, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_5 :
    ltS50_boxOk 50 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_6 :
    ltS50_boxOk 50 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_7 :
    ltS50_boxOk 50 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_8 :
    ltS50_boxOk 50 ⟨55, 56, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_9 :
    ltS50_boxOk 50 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_10 :
    ltS50_boxOk 50 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_11 :
    ltS50_boxOk 50 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_12 :
    ltS50_boxOk 50 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      50 60 1 51 1 ltS50_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp50_12 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp52_0 :
    ltS50_boxOk 52 ⟨106, 107, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_1 :
    ltS50_boxOk 52 ⟨107, 108, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_2 :
    ltS50_boxOk 52 ⟨108, 109, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_3 :
    ltS50_boxOk 52 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_4 :
    ltS50_boxOk 52 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_5 :
    ltS50_boxOk 52 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_6 :
    ltS50_boxOk 52 ⟨112, 113, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_7 :
    ltS50_boxOk 52 ⟨113, 114, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_8 :
    ltS50_boxOk 52 ⟨57, 58, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_9 :
    ltS50_boxOk 52 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_10 :
    ltS50_boxOk 52 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      52 60 1 53 1 ltS50_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp52_10 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp54_0 :
    ltS50_boxOk 54 ⟨110, 111, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_1 :
    ltS50_boxOk 54 ⟨111, 112, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_2 :
    ltS50_boxOk 54 ⟨112, 113, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_3 :
    ltS50_boxOk 54 ⟨113, 114, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_4 :
    ltS50_boxOk 54 ⟨114, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_5 :
    ltS50_boxOk 54 ⟨115, 116, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_6 :
    ltS50_boxOk 54 ⟨116, 117, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_7 :
    ltS50_boxOk 54 ⟨117, 118, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_8 :
    ltS50_boxOk 54 ⟨59, 60, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      54 60 1 55 1 ltS50_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp54_8 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp56_0 :
    ltS50_boxOk 56 ⟨456, 459, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp56_1 :
    ltS50_boxOk 56 ⟨459, 462, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp56_2 :
    ltS50_boxOk 56 ⟨462, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp56_3 :
    ltS50_boxOk 56 ⟨465, 468, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp56_4 :
    ltS50_boxOk 56 ⟨234, 237, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp56_5 :
    ltS50_boxOk 56 ⟨237, 240, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      56 60 1 57 1 ltS50_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp56_5 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp58_0 :
    ltS50_boxOk 58 ⟨118, 119, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp58_1 :
    ltS50_boxOk 58 ⟨119, 120, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      58 60 1 59 1 ltS50_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp58_1 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS50_sp_all_ok :
    (List.range ltS50_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS50_m11 ltS50_m11Col ltS50_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS50_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS50_sp2_ok
  | 1 => exact ltS50_sp4_ok
  | 2 => exact ltS50_sp6_ok
  | 3 => exact ltS50_sp8_ok
  | 4 => exact ltS50_sp10_ok
  | 5 => exact ltS50_sp12_ok
  | 6 => exact ltS50_sp14_ok
  | 7 => exact ltS50_sp16_ok
  | 8 => exact ltS50_sp18_ok
  | 9 => exact ltS50_sp20_ok
  | 10 => exact ltS50_sp22_ok
  | 11 => exact ltS50_sp24_ok
  | 12 => exact ltS50_sp26_ok
  | 13 => exact ltS50_sp28_ok
  | 14 => exact ltS50_sp30_ok
  | 15 => exact ltS50_sp32_ok
  | 16 => exact ltS50_sp34_ok
  | 17 => exact ltS50_sp36_ok
  | 18 => exact ltS50_sp38_ok
  | 19 => exact ltS50_sp40_ok
  | 20 => exact ltS50_sp42_ok
  | 21 => exact ltS50_sp44_ok
  | 22 => exact ltS50_sp46_ok
  | 23 => exact ltS50_sp48_ok
  | 24 => exact ltS50_sp50_ok
  | 25 => exact ltS50_sp52_ok
  | 26 => exact ltS50_sp54_ok
  | 27 => exact ltS50_sp56_ok
  | 28 => exact ltS50_sp58_ok
  | _ + 29 => simp [ltS50_spinSpins] at hidx

theorem ltS50_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1024 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1025 : ℝ) / 2000)
    (he0 : (69 : ℝ) / 50 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS50_excluded_of_spins ltS50_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
