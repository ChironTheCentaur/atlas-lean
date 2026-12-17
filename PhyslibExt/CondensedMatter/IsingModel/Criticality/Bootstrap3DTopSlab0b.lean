/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bSp9

/-!
# Single Spin Final for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..58]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp42_0 :
    top_0b_boxOk 42 ⟨86, 87, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_1 :
    top_0b_boxOk 42 ⟨87, 88, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_2 :
    top_0b_boxOk 42 ⟨88, 89, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_3 :
    top_0b_boxOk 42 ⟨89, 90, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_4 :
    top_0b_boxOk 42 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_5 :
    top_0b_boxOk 42 ⟨91, 92, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_6 :
    top_0b_boxOk 42 ⟨92, 93, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_7 :
    top_0b_boxOk 42 ⟨93, 94, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_8 :
    top_0b_boxOk 42 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_9 :
    top_0b_boxOk 42 ⟨95, 96, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_10 :
    top_0b_boxOk 42 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_11 :
    top_0b_boxOk 42 ⟨97, 99, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_12 :
    top_0b_boxOk 42 ⟨99, 101, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_13 :
    top_0b_boxOk 42 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_14 :
    top_0b_boxOk 42 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_15 :
    top_0b_boxOk 42 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_16 :
    top_0b_boxOk 42 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_17 :
    top_0b_boxOk 42 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_18 :
    top_0b_boxOk 42 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_19 :
    top_0b_boxOk 42 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_20 :
    top_0b_boxOk 42 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_21 :
    top_0b_boxOk 42 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      42 60 1 43 1 top_0b_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp42_21 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp44_0 :
    top_0b_boxOk 44 ⟨90, 91, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_1 :
    top_0b_boxOk 44 ⟨91, 92, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_2 :
    top_0b_boxOk 44 ⟨92, 93, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_3 :
    top_0b_boxOk 44 ⟨93, 94, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_4 :
    top_0b_boxOk 44 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_5 :
    top_0b_boxOk 44 ⟨95, 96, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_6 :
    top_0b_boxOk 44 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_7 :
    top_0b_boxOk 44 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_8 :
    top_0b_boxOk 44 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_9 :
    top_0b_boxOk 44 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_10 :
    top_0b_boxOk 44 ⟨50, 51, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_11 :
    top_0b_boxOk 44 ⟨51, 52, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_12 :
    top_0b_boxOk 44 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_13 :
    top_0b_boxOk 44 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_14 :
    top_0b_boxOk 44 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_15 :
    top_0b_boxOk 44 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_16 :
    top_0b_boxOk 44 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_17 :
    top_0b_boxOk 44 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_18 :
    top_0b_boxOk 44 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_19 :
    top_0b_boxOk 44 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      44 60 1 45 1 top_0b_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp44_19 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp46_0 :
    top_0b_boxOk 46 ⟨94, 95, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_1 :
    top_0b_boxOk 46 ⟨95, 96, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_2 :
    top_0b_boxOk 46 ⟨96, 97, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_3 :
    top_0b_boxOk 46 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_4 :
    top_0b_boxOk 46 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_5 :
    top_0b_boxOk 46 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_6 :
    top_0b_boxOk 46 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_7 :
    top_0b_boxOk 46 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_8 :
    top_0b_boxOk 46 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_9 :
    top_0b_boxOk 46 ⟨103, 105, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_10 :
    top_0b_boxOk 46 ⟨105, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_11 :
    top_0b_boxOk 46 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_12 :
    top_0b_boxOk 46 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_13 :
    top_0b_boxOk 46 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_14 :
    top_0b_boxOk 46 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_15 :
    top_0b_boxOk 46 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_16 :
    top_0b_boxOk 46 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      46 60 1 47 1 top_0b_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp46_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp48_0 :
    top_0b_boxOk 48 ⟨98, 99, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_1 :
    top_0b_boxOk 48 ⟨99, 100, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_2 :
    top_0b_boxOk 48 ⟨100, 101, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_3 :
    top_0b_boxOk 48 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_4 :
    top_0b_boxOk 48 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_5 :
    top_0b_boxOk 48 ⟨103, 104, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_6 :
    top_0b_boxOk 48 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_7 :
    top_0b_boxOk 48 ⟨105, 106, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_8 :
    top_0b_boxOk 48 ⟨53, 54, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_9 :
    top_0b_boxOk 48 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_10 :
    top_0b_boxOk 48 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_11 :
    top_0b_boxOk 48 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_12 :
    top_0b_boxOk 48 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_13 :
    top_0b_boxOk 48 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_14 :
    top_0b_boxOk 48 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      48 60 1 49 1 top_0b_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp48_14 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp50_0 :
    top_0b_boxOk 50 ⟨102, 103, 2, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_1 :
    top_0b_boxOk 50 ⟨103, 104, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_2 :
    top_0b_boxOk 50 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_3 :
    top_0b_boxOk 50 ⟨105, 106, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_4 :
    top_0b_boxOk 50 ⟨106, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_5 :
    top_0b_boxOk 50 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_6 :
    top_0b_boxOk 50 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_7 :
    top_0b_boxOk 50 ⟨109, 111, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_8 :
    top_0b_boxOk 50 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_9 :
    top_0b_boxOk 50 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_10 :
    top_0b_boxOk 50 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_11 :
    top_0b_boxOk 50 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_12 :
    top_0b_boxOk 50 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      50 60 1 51 1 top_0b_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp50_12 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp52_0 :
    top_0b_boxOk 52 ⟨106, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_1 :
    top_0b_boxOk 52 ⟨107, 108, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_2 :
    top_0b_boxOk 52 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_3 :
    top_0b_boxOk 52 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_4 :
    top_0b_boxOk 52 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_5 :
    top_0b_boxOk 52 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_6 :
    top_0b_boxOk 52 ⟨56, 57, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_7 :
    top_0b_boxOk 52 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_8 :
    top_0b_boxOk 52 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_9 :
    top_0b_boxOk 52 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      52 60 1 53 1 top_0b_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp52_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp54_0 :
    top_0b_boxOk 54 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_1 :
    top_0b_boxOk 54 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_2 :
    top_0b_boxOk 54 ⟨112, 113, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_3 :
    top_0b_boxOk 54 ⟨113, 114, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_4 :
    top_0b_boxOk 54 ⟨114, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_5 :
    top_0b_boxOk 54 ⟨115, 117, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_6 :
    top_0b_boxOk 54 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_7 :
    top_0b_boxOk 54 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      54 60 1 55 1 top_0b_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp54_7 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp56_0 :
    top_0b_boxOk 56 ⟨228, 231, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp56_1 :
    top_0b_boxOk 56 ⟨231, 234, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp56_2 :
    top_0b_boxOk 56 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp56_3 :
    top_0b_boxOk 56 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      56 60 1 57 1 top_0b_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp56_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp58_0 :
    top_0b_boxOk 58 ⟨118, 119, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp58_1 :
    top_0b_boxOk 58 ⟨119, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      58 60 1 59 1 top_0b_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp58_1 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_0b_sp_all_ok :
    (List.range top_0b_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (top_0b_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact top_0b_sp2_ok
  | 1 => exact top_0b_sp4_ok
  | 2 => exact top_0b_sp6_ok
  | 3 => exact top_0b_sp8_ok
  | 4 => exact top_0b_sp10_ok
  | 5 => exact top_0b_sp12_ok
  | 6 => exact top_0b_sp14_ok
  | 7 => exact top_0b_sp16_ok
  | 8 => exact top_0b_sp18_ok
  | 9 => exact top_0b_sp20_ok
  | 10 => exact top_0b_sp22_ok
  | 11 => exact top_0b_sp24_ok
  | 12 => exact top_0b_sp26_ok
  | 13 => exact top_0b_sp28_ok
  | 14 => exact top_0b_sp30_ok
  | 15 => exact top_0b_sp32_ok
  | 16 => exact top_0b_sp34_ok
  | 17 => exact top_0b_sp36_ok
  | 18 => exact top_0b_sp38_ok
  | 19 => exact top_0b_sp40_ok
  | 20 => exact top_0b_sp42_ok
  | 21 => exact top_0b_sp44_ok
  | 22 => exact top_0b_sp46_ok
  | 23 => exact top_0b_sp48_ok
  | 24 => exact top_0b_sp50_ok
  | 25 => exact top_0b_sp52_ok
  | 26 => exact top_0b_sp54_ok
  | 27 => exact top_0b_sp56_ok
  | 28 => exact top_0b_sp58_ok
  | _ + 29 => simp [top_0b_spinSpins] at hidx

theorem top_0b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10347 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10354 : ℝ) / 20000)
    (he0 : (57 : ℝ) / 40 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  top_0b_excluded_of_spins top_0b_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
