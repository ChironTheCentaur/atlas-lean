/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Sp9

/-!
# Single Spin Final for `[0.51620, 0.51650] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [36..58]` for `ltS64` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS64_sp36_0 :
    ltS64_boxOk 36 ⟨148, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_1 :
    ltS64_boxOk 36 ⟨149, 150, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_2 :
    ltS64_boxOk 36 ⟨150, 151, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_3 :
    ltS64_boxOk 36 ⟨151, 152, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_4 :
    ltS64_boxOk 36 ⟨152, 153, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_5 :
    ltS64_boxOk 36 ⟨153, 154, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_6 :
    ltS64_boxOk 36 ⟨154, 155, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_7 :
    ltS64_boxOk 36 ⟨155, 156, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_8 :
    ltS64_boxOk 36 ⟨156, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_9 :
    ltS64_boxOk 36 ⟨157, 158, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_10 :
    ltS64_boxOk 36 ⟨79, 80, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_11 :
    ltS64_boxOk 36 ⟨80, 81, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_12 :
    ltS64_boxOk 36 ⟨81, 82, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_13 :
    ltS64_boxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_14 :
    ltS64_boxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_15 :
    ltS64_boxOk 36 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_16 :
    ltS64_boxOk 36 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_17 :
    ltS64_boxOk 36 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_18 :
    ltS64_boxOk 36 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_19 :
    ltS64_boxOk 36 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_20 :
    ltS64_boxOk 36 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_21 :
    ltS64_boxOk 36 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_22 :
    ltS64_boxOk 36 ⟨91, 93, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_23 :
    ltS64_boxOk 36 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_24 :
    ltS64_boxOk 36 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_25 :
    ltS64_boxOk 36 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_26 :
    ltS64_boxOk 36 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_27 :
    ltS64_boxOk 36 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_28 :
    ltS64_boxOk 36 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_29 :
    ltS64_boxOk 36 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_30 :
    ltS64_boxOk 36 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_31 :
    ltS64_boxOk 36 ⟨109, 111, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_32 :
    ltS64_boxOk 36 ⟨111, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_33 :
    ltS64_boxOk 36 ⟨113, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_34 :
    ltS64_boxOk 36 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      36 60 1 37 1 ltS64_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp36_34 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp38_0 :
    ltS64_boxOk 38 ⟨156, 157, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_1 :
    ltS64_boxOk 38 ⟨157, 158, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_2 :
    ltS64_boxOk 38 ⟨158, 159, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_3 :
    ltS64_boxOk 38 ⟨159, 160, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_4 :
    ltS64_boxOk 38 ⟨160, 161, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_5 :
    ltS64_boxOk 38 ⟨161, 162, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_6 :
    ltS64_boxOk 38 ⟨162, 163, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_7 :
    ltS64_boxOk 38 ⟨163, 164, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_8 :
    ltS64_boxOk 38 ⟨164, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_9 :
    ltS64_boxOk 38 ⟨165, 167, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_10 :
    ltS64_boxOk 38 ⟨167, 169, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_11 :
    ltS64_boxOk 38 ⟨169, 171, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_12 :
    ltS64_boxOk 38 ⟨171, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_13 :
    ltS64_boxOk 38 ⟨173, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_14 :
    ltS64_boxOk 38 ⟨175, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_15 :
    ltS64_boxOk 38 ⟨177, 179, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_16 :
    ltS64_boxOk 38 ⟨179, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_17 :
    ltS64_boxOk 38 ⟨181, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_18 :
    ltS64_boxOk 38 ⟨183, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_19 :
    ltS64_boxOk 38 ⟨185, 187, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_20 :
    ltS64_boxOk 38 ⟨187, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_21 :
    ltS64_boxOk 38 ⟨189, 193, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_22 :
    ltS64_boxOk 38 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_23 :
    ltS64_boxOk 38 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_24 :
    ltS64_boxOk 38 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_25 :
    ltS64_boxOk 38 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_26 :
    ltS64_boxOk 38 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_27 :
    ltS64_boxOk 38 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_28 :
    ltS64_boxOk 38 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_29 :
    ltS64_boxOk 38 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_30 :
    ltS64_boxOk 38 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_31 :
    ltS64_boxOk 38 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_32 :
    ltS64_boxOk 38 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      38 60 1 39 1 ltS64_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp38_32 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp40_0 :
    ltS64_boxOk 40 ⟨164, 165, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_1 :
    ltS64_boxOk 40 ⟨165, 166, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_2 :
    ltS64_boxOk 40 ⟨166, 167, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_3 :
    ltS64_boxOk 40 ⟨167, 168, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_4 :
    ltS64_boxOk 40 ⟨168, 169, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_5 :
    ltS64_boxOk 40 ⟨169, 170, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_6 :
    ltS64_boxOk 40 ⟨170, 171, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_7 :
    ltS64_boxOk 40 ⟨171, 172, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_8 :
    ltS64_boxOk 40 ⟨86, 87, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_9 :
    ltS64_boxOk 40 ⟨87, 88, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_10 :
    ltS64_boxOk 40 ⟨88, 89, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_11 :
    ltS64_boxOk 40 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_12 :
    ltS64_boxOk 40 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_13 :
    ltS64_boxOk 40 ⟨91, 92, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_14 :
    ltS64_boxOk 40 ⟨92, 93, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_15 :
    ltS64_boxOk 40 ⟨93, 94, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_16 :
    ltS64_boxOk 40 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_17 :
    ltS64_boxOk 40 ⟨95, 96, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_18 :
    ltS64_boxOk 40 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_19 :
    ltS64_boxOk 40 ⟨97, 99, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_20 :
    ltS64_boxOk 40 ⟨99, 101, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_21 :
    ltS64_boxOk 40 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_22 :
    ltS64_boxOk 40 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_23 :
    ltS64_boxOk 40 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_24 :
    ltS64_boxOk 40 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_25 :
    ltS64_boxOk 40 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_26 :
    ltS64_boxOk 40 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_27 :
    ltS64_boxOk 40 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_28 :
    ltS64_boxOk 40 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_29 :
    ltS64_boxOk 40 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      40 60 1 41 1 ltS64_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp40_29 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp42_0 :
    ltS64_boxOk 42 ⟨172, 173, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_1 :
    ltS64_boxOk 42 ⟨173, 174, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_2 :
    ltS64_boxOk 42 ⟨174, 175, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_3 :
    ltS64_boxOk 42 ⟨175, 176, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_4 :
    ltS64_boxOk 42 ⟨176, 177, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_5 :
    ltS64_boxOk 42 ⟨177, 178, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_6 :
    ltS64_boxOk 42 ⟨178, 179, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_7 :
    ltS64_boxOk 42 ⟨179, 181, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_8 :
    ltS64_boxOk 42 ⟨181, 183, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_9 :
    ltS64_boxOk 42 ⟨183, 185, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_10 :
    ltS64_boxOk 42 ⟨185, 187, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_11 :
    ltS64_boxOk 42 ⟨187, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_12 :
    ltS64_boxOk 42 ⟨189, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_13 :
    ltS64_boxOk 42 ⟨191, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_14 :
    ltS64_boxOk 42 ⟨193, 195, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_15 :
    ltS64_boxOk 42 ⟨195, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_16 :
    ltS64_boxOk 42 ⟨197, 199, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_17 :
    ltS64_boxOk 42 ⟨199, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_18 :
    ltS64_boxOk 42 ⟨201, 205, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_19 :
    ltS64_boxOk 42 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_20 :
    ltS64_boxOk 42 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_21 :
    ltS64_boxOk 42 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_22 :
    ltS64_boxOk 42 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_23 :
    ltS64_boxOk 42 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_24 :
    ltS64_boxOk 42 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_25 :
    ltS64_boxOk 42 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_26 :
    ltS64_boxOk 42 ⟨466, 473, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_27 :
    ltS64_boxOk 42 ⟨473, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      42 60 1 43 1 ltS64_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp42_27 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp44_0 :
    ltS64_boxOk 44 ⟨180, 181, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_1 :
    ltS64_boxOk 44 ⟨181, 182, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_2 :
    ltS64_boxOk 44 ⟨182, 183, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_3 :
    ltS64_boxOk 44 ⟨183, 184, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_4 :
    ltS64_boxOk 44 ⟨184, 185, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_5 :
    ltS64_boxOk 44 ⟨185, 186, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_6 :
    ltS64_boxOk 44 ⟨93, 94, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_7 :
    ltS64_boxOk 44 ⟨94, 95, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_8 :
    ltS64_boxOk 44 ⟨95, 96, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_9 :
    ltS64_boxOk 44 ⟨96, 97, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_10 :
    ltS64_boxOk 44 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_11 :
    ltS64_boxOk 44 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_12 :
    ltS64_boxOk 44 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_13 :
    ltS64_boxOk 44 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_14 :
    ltS64_boxOk 44 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_15 :
    ltS64_boxOk 44 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_16 :
    ltS64_boxOk 44 ⟨103, 104, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_17 :
    ltS64_boxOk 44 ⟨52, 53, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_18 :
    ltS64_boxOk 44 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_19 :
    ltS64_boxOk 44 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_20 :
    ltS64_boxOk 44 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_21 :
    ltS64_boxOk 44 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_22 :
    ltS64_boxOk 44 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_23 :
    ltS64_boxOk 44 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_24 :
    ltS64_boxOk 44 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      44 60 1 45 1 ltS64_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp44_24 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp46_0 :
    ltS64_boxOk 46 ⟨188, 189, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_1 :
    ltS64_boxOk 46 ⟨189, 190, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_2 :
    ltS64_boxOk 46 ⟨190, 191, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_3 :
    ltS64_boxOk 46 ⟨191, 192, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_4 :
    ltS64_boxOk 46 ⟨192, 193, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_5 :
    ltS64_boxOk 46 ⟨193, 195, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_6 :
    ltS64_boxOk 46 ⟨195, 197, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_7 :
    ltS64_boxOk 46 ⟨197, 199, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_8 :
    ltS64_boxOk 46 ⟨199, 201, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_9 :
    ltS64_boxOk 46 ⟨201, 203, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_10 :
    ltS64_boxOk 46 ⟨203, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_11 :
    ltS64_boxOk 46 ⟨205, 207, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_12 :
    ltS64_boxOk 46 ⟨207, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_13 :
    ltS64_boxOk 46 ⟨209, 211, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_14 :
    ltS64_boxOk 46 ⟨211, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_15 :
    ltS64_boxOk 46 ⟨213, 215, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_16 :
    ltS64_boxOk 46 ⟨215, 219, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_17 :
    ltS64_boxOk 46 ⟨219, 223, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_18 :
    ltS64_boxOk 46 ⟨223, 227, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_19 :
    ltS64_boxOk 46 ⟨227, 231, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_20 :
    ltS64_boxOk 46 ⟨231, 235, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_21 :
    ltS64_boxOk 46 ⟨235, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      46 60 1 47 1 ltS64_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp46_21 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp48_0 :
    ltS64_boxOk 48 ⟨196, 197, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_1 :
    ltS64_boxOk 48 ⟨197, 198, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_2 :
    ltS64_boxOk 48 ⟨198, 199, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_3 :
    ltS64_boxOk 48 ⟨199, 200, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_4 :
    ltS64_boxOk 48 ⟨100, 101, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_5 :
    ltS64_boxOk 48 ⟨101, 102, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_6 :
    ltS64_boxOk 48 ⟨102, 103, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_7 :
    ltS64_boxOk 48 ⟨103, 104, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_8 :
    ltS64_boxOk 48 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_9 :
    ltS64_boxOk 48 ⟨105, 106, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_10 :
    ltS64_boxOk 48 ⟨106, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_11 :
    ltS64_boxOk 48 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_12 :
    ltS64_boxOk 48 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_13 :
    ltS64_boxOk 48 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_14 :
    ltS64_boxOk 48 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_15 :
    ltS64_boxOk 48 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_16 :
    ltS64_boxOk 48 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_17 :
    ltS64_boxOk 48 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_18 :
    ltS64_boxOk 48 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_19 :
    ltS64_boxOk 48 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      48 60 1 49 1 ltS64_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp48_19 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp50_0 :
    ltS64_boxOk 50 ⟨204, 205, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_1 :
    ltS64_boxOk 50 ⟨205, 206, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_2 :
    ltS64_boxOk 50 ⟨206, 207, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_3 :
    ltS64_boxOk 50 ⟨207, 209, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_4 :
    ltS64_boxOk 50 ⟨209, 211, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_5 :
    ltS64_boxOk 50 ⟨211, 213, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_6 :
    ltS64_boxOk 50 ⟨213, 215, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_7 :
    ltS64_boxOk 50 ⟨215, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_8 :
    ltS64_boxOk 50 ⟨217, 219, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_9 :
    ltS64_boxOk 50 ⟨219, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_10 :
    ltS64_boxOk 50 ⟨221, 223, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_11 :
    ltS64_boxOk 50 ⟨223, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_12 :
    ltS64_boxOk 50 ⟨225, 227, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_13 :
    ltS64_boxOk 50 ⟨227, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_14 :
    ltS64_boxOk 50 ⟨229, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_15 :
    ltS64_boxOk 50 ⟨466, 473, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_16 :
    ltS64_boxOk 50 ⟨473, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      50 60 1 51 1 ltS64_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp50_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp52_0 :
    ltS64_boxOk 52 ⟨212, 213, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_1 :
    ltS64_boxOk 52 ⟨213, 214, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_2 :
    ltS64_boxOk 52 ⟨107, 108, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_3 :
    ltS64_boxOk 52 ⟨108, 109, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_4 :
    ltS64_boxOk 52 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_5 :
    ltS64_boxOk 52 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_6 :
    ltS64_boxOk 52 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_7 :
    ltS64_boxOk 52 ⟨112, 113, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_8 :
    ltS64_boxOk 52 ⟨113, 114, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_9 :
    ltS64_boxOk 52 ⟨114, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_10 :
    ltS64_boxOk 52 ⟨115, 116, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_11 :
    ltS64_boxOk 52 ⟨116, 117, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_12 :
    ltS64_boxOk 52 ⟨117, 118, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_13 :
    ltS64_boxOk 52 ⟨59, 60, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      52 60 1 53 1 ltS64_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp52_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp54_0 :
    ltS64_boxOk 54 ⟨220, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_1 :
    ltS64_boxOk 54 ⟨221, 223, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_2 :
    ltS64_boxOk 54 ⟨223, 225, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_3 :
    ltS64_boxOk 54 ⟨225, 227, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_4 :
    ltS64_boxOk 54 ⟨227, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_5 :
    ltS64_boxOk 54 ⟨229, 231, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_6 :
    ltS64_boxOk 54 ⟨231, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_7 :
    ltS64_boxOk 54 ⟨233, 235, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_8 :
    ltS64_boxOk 54 ⟨235, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_9 :
    ltS64_boxOk 54 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      54 60 1 55 1 ltS64_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp54_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp56_0 :
    ltS64_boxOk 56 ⟨456, 459, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_1 :
    ltS64_boxOk 56 ⟨459, 462, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_2 :
    ltS64_boxOk 56 ⟨462, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_3 :
    ltS64_boxOk 56 ⟨465, 468, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_4 :
    ltS64_boxOk 56 ⟨468, 471, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_5 :
    ltS64_boxOk 56 ⟨471, 474, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_6 :
    ltS64_boxOk 56 ⟨474, 477, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_7 :
    ltS64_boxOk 56 ⟨477, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      56 60 1 57 1 ltS64_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp56_7 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp58_0 :
    ltS64_boxOk 58 ⟨236, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp58_1 :
    ltS64_boxOk 58 ⟨237, 239, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp58_2 :
    ltS64_boxOk 58 ⟨239, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      58 60 1 59 1 ltS64_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp58_2 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS64_sp_all_ok :
    (List.range ltS64_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS64_m11 ltS64_m11Col ltS64_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS64_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS64_sp2_ok
  | 1 => exact ltS64_sp4_ok
  | 2 => exact ltS64_sp6_ok
  | 3 => exact ltS64_sp8_ok
  | 4 => exact ltS64_sp10_ok
  | 5 => exact ltS64_sp12_ok
  | 6 => exact ltS64_sp14_ok
  | 7 => exact ltS64_sp16_ok
  | 8 => exact ltS64_sp18_ok
  | 9 => exact ltS64_sp20_ok
  | 10 => exact ltS64_sp22_ok
  | 11 => exact ltS64_sp24_ok
  | 12 => exact ltS64_sp26_ok
  | 13 => exact ltS64_sp28_ok
  | 14 => exact ltS64_sp30_ok
  | 15 => exact ltS64_sp32_ok
  | 16 => exact ltS64_sp34_ok
  | 17 => exact ltS64_sp36_ok
  | 18 => exact ltS64_sp38_ok
  | 19 => exact ltS64_sp40_ok
  | 20 => exact ltS64_sp42_ok
  | 21 => exact ltS64_sp44_ok
  | 22 => exact ltS64_sp46_ok
  | 23 => exact ltS64_sp48_ok
  | 24 => exact ltS64_sp50_ok
  | 25 => exact ltS64_sp52_ok
  | 26 => exact ltS64_sp54_ok
  | 27 => exact ltS64_sp56_ok
  | 28 => exact ltS64_sp58_ok
  | _ + 29 => simp [ltS64_spinSpins] at hidx

theorem ltS64_excluded.{u, v} {ds de : ℝ}
    (hs0 : (5162 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5165 : ℝ) / 10000)
    (he0 : (141 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS64_excluded_of_spins ltS64_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
