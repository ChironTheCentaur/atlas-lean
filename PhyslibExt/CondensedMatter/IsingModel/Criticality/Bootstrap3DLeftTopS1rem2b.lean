/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bSp6

/-!
# Single Spin Final for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..58]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp42_0 :
    ltS1rem2b_boxOk 42 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_1 :
    ltS1rem2b_boxOk 42 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_2 :
    ltS1rem2b_boxOk 42 ⟨44, 45, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_3 :
    ltS1rem2b_boxOk 42 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_4 :
    ltS1rem2b_boxOk 42 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_5 :
    ltS1rem2b_boxOk 42 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_6 :
    ltS1rem2b_boxOk 42 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_7 :
    ltS1rem2b_boxOk 42 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_8 :
    ltS1rem2b_boxOk 42 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_9 :
    ltS1rem2b_boxOk 42 ⟨51, 53, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_10 :
    ltS1rem2b_boxOk 42 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_11 :
    ltS1rem2b_boxOk 42 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_12 :
    ltS1rem2b_boxOk 42 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_13 :
    ltS1rem2b_boxOk 42 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      42 60 1 43 1 ltS1rem2b_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp42_13 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp44_0 :
    ltS1rem2b_boxOk 44 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_1 :
    ltS1rem2b_boxOk 44 ⟨91, 93, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_2 :
    ltS1rem2b_boxOk 44 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_3 :
    ltS1rem2b_boxOk 44 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_4 :
    ltS1rem2b_boxOk 44 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_5 :
    ltS1rem2b_boxOk 44 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_6 :
    ltS1rem2b_boxOk 44 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_7 :
    ltS1rem2b_boxOk 44 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_8 :
    ltS1rem2b_boxOk 44 ⟨105, 109, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_9 :
    ltS1rem2b_boxOk 44 ⟨109, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_10 :
    ltS1rem2b_boxOk 44 ⟨226, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_11 :
    ltS1rem2b_boxOk 44 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      44 60 1 45 1 ltS1rem2b_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp44_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp46_0 :
    ltS1rem2b_boxOk 46 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_1 :
    ltS1rem2b_boxOk 46 ⟨95, 97, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_2 :
    ltS1rem2b_boxOk 46 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_3 :
    ltS1rem2b_boxOk 46 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_4 :
    ltS1rem2b_boxOk 46 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_5 :
    ltS1rem2b_boxOk 46 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_6 :
    ltS1rem2b_boxOk 46 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_7 :
    ltS1rem2b_boxOk 46 ⟨107, 111, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_8 :
    ltS1rem2b_boxOk 46 ⟨111, 115, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_9 :
    ltS1rem2b_boxOk 46 ⟨115, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      46 60 1 47 1 ltS1rem2b_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp46_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp48_0 :
    ltS1rem2b_boxOk 48 ⟨49, 50, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_1 :
    ltS1rem2b_boxOk 48 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_2 :
    ltS1rem2b_boxOk 48 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_3 :
    ltS1rem2b_boxOk 48 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_4 :
    ltS1rem2b_boxOk 48 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_5 :
    ltS1rem2b_boxOk 48 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_6 :
    ltS1rem2b_boxOk 48 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_7 :
    ltS1rem2b_boxOk 48 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_8 :
    ltS1rem2b_boxOk 48 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      48 60 1 49 1 ltS1rem2b_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp48_8 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp50_0 :
    ltS1rem2b_boxOk 50 ⟨51, 52, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_1 :
    ltS1rem2b_boxOk 50 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_2 :
    ltS1rem2b_boxOk 50 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_3 :
    ltS1rem2b_boxOk 50 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_4 :
    ltS1rem2b_boxOk 50 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_5 :
    ltS1rem2b_boxOk 50 ⟨56, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_6 :
    ltS1rem2b_boxOk 50 ⟨58, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      50 60 1 51 1 ltS1rem2b_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp50_6 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp52_0 :
    ltS1rem2b_boxOk 52 ⟨53, 54, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp52_1 :
    ltS1rem2b_boxOk 52 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp52_2 :
    ltS1rem2b_boxOk 52 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp52_3 :
    ltS1rem2b_boxOk 52 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp52_4 :
    ltS1rem2b_boxOk 52 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp52_5 :
    ltS1rem2b_boxOk 52 ⟨58, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      52 60 1 53 1 ltS1rem2b_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp52_5 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp54_0 :
    ltS1rem2b_boxOk 54 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp54_1 :
    ltS1rem2b_boxOk 54 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp54_2 :
    ltS1rem2b_boxOk 54 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp54_3 :
    ltS1rem2b_boxOk 54 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp54_4 :
    ltS1rem2b_boxOk 54 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      54 60 1 55 1 ltS1rem2b_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp54_4 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp56_0 :
    ltS1rem2b_boxOk 56 ⟨228, 231, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp56_1 :
    ltS1rem2b_boxOk 56 ⟨231, 234, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp56_2 :
    ltS1rem2b_boxOk 56 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      56 60 1 57 1 ltS1rem2b_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp56_2 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp58_0 :
    ltS1rem2b_boxOk 58 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      58 60 1 59 1 ltS1rem2b_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp58_0 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2b_sp_all_ok :
    (List.range ltS1rem2b_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS1rem2b_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS1rem2b_sp2_ok
  | 1 => exact ltS1rem2b_sp4_ok
  | 2 => exact ltS1rem2b_sp6_ok
  | 3 => exact ltS1rem2b_sp8_ok
  | 4 => exact ltS1rem2b_sp10_ok
  | 5 => exact ltS1rem2b_sp12_ok
  | 6 => exact ltS1rem2b_sp14_ok
  | 7 => exact ltS1rem2b_sp16_ok
  | 8 => exact ltS1rem2b_sp18_ok
  | 9 => exact ltS1rem2b_sp20_ok
  | 10 => exact ltS1rem2b_sp22_ok
  | 11 => exact ltS1rem2b_sp24_ok
  | 12 => exact ltS1rem2b_sp26_ok
  | 13 => exact ltS1rem2b_sp28_ok
  | 14 => exact ltS1rem2b_sp30_ok
  | 15 => exact ltS1rem2b_sp32_ok
  | 16 => exact ltS1rem2b_sp34_ok
  | 17 => exact ltS1rem2b_sp36_ok
  | 18 => exact ltS1rem2b_sp38_ok
  | 19 => exact ltS1rem2b_sp40_ok
  | 20 => exact ltS1rem2b_sp42_ok
  | 21 => exact ltS1rem2b_sp44_ok
  | 22 => exact ltS1rem2b_sp46_ok
  | 23 => exact ltS1rem2b_sp48_ok
  | 24 => exact ltS1rem2b_sp50_ok
  | 25 => exact ltS1rem2b_sp52_ok
  | 26 => exact ltS1rem2b_sp54_ok
  | 27 => exact ltS1rem2b_sp56_ok
  | 28 => exact ltS1rem2b_sp58_ok
  | _ + 29 => simp [ltS1rem2b_spinSpins] at hidx

theorem ltS1rem2b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8045 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8048 : ℝ) / 16000)
    (he0 : (23 : ℝ) / 20 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS1rem2b_excluded_of_spins ltS1rem2b_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
