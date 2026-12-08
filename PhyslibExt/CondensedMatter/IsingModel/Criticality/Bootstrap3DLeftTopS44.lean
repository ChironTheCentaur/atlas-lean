/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Sp8

/-!
# Single Spin Final for `[0.51185, 0.51200] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [50..58]` for `ltS44` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS44_sp50_0 :
    ltS44_boxOk 50 ⟨102, 103, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_1 :
    ltS44_boxOk 50 ⟨103, 104, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_2 :
    ltS44_boxOk 50 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_3 :
    ltS44_boxOk 50 ⟨105, 106, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_4 :
    ltS44_boxOk 50 ⟨106, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_5 :
    ltS44_boxOk 50 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_6 :
    ltS44_boxOk 50 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_7 :
    ltS44_boxOk 50 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_8 :
    ltS44_boxOk 50 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_9 :
    ltS44_boxOk 50 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_10 :
    ltS44_boxOk 50 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_11 :
    ltS44_boxOk 50 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      50 60 1 51 1 ltS44_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp50_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp52_0 :
    ltS44_boxOk 52 ⟨106, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_1 :
    ltS44_boxOk 52 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_2 :
    ltS44_boxOk 52 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_3 :
    ltS44_boxOk 52 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_4 :
    ltS44_boxOk 52 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_5 :
    ltS44_boxOk 52 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_6 :
    ltS44_boxOk 52 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_7 :
    ltS44_boxOk 52 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_8 :
    ltS44_boxOk 52 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_9 :
    ltS44_boxOk 52 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      52 60 1 53 1 ltS44_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp52_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp54_0 :
    ltS44_boxOk 54 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_1 :
    ltS44_boxOk 54 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_2 :
    ltS44_boxOk 54 ⟨112, 113, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_3 :
    ltS44_boxOk 54 ⟨113, 114, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_4 :
    ltS44_boxOk 54 ⟨114, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_5 :
    ltS44_boxOk 54 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_6 :
    ltS44_boxOk 54 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_7 :
    ltS44_boxOk 54 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      54 60 1 55 1 ltS44_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp54_7 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp56_0 :
    ltS44_boxOk 56 ⟨456, 459, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp56_1 :
    ltS44_boxOk 56 ⟨459, 465, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp56_2 :
    ltS44_boxOk 56 ⟨465, 471, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp56_3 :
    ltS44_boxOk 56 ⟨942, 951, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp56_4 :
    ltS44_boxOk 56 ⟨951, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      56 60 1 57 1 ltS44_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp56_4 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp58_0 :
    ltS44_boxOk 58 ⟨118, 119, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp58_1 :
    ltS44_boxOk 58 ⟨119, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      58 60 1 59 1 ltS44_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp58_1 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp_all_ok :
    (List.range ltS44_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS44_m11 ltS44_m11Col ltS44_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS44_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS44_sp2_ok
  | 1 => exact ltS44_sp4_ok
  | 2 => exact ltS44_sp6_ok
  | 3 => exact ltS44_sp8_ok
  | 4 => exact ltS44_sp10_ok
  | 5 => exact ltS44_sp12_ok
  | 6 => exact ltS44_sp14_ok
  | 7 => exact ltS44_sp16_ok
  | 8 => exact ltS44_sp18_ok
  | 9 => exact ltS44_sp20_ok
  | 10 => exact ltS44_sp22_ok
  | 11 => exact ltS44_sp24_ok
  | 12 => exact ltS44_sp26_ok
  | 13 => exact ltS44_sp28_ok
  | 14 => exact ltS44_sp30_ok
  | 15 => exact ltS44_sp32_ok
  | 16 => exact ltS44_sp34_ok
  | 17 => exact ltS44_sp36_ok
  | 18 => exact ltS44_sp38_ok
  | 19 => exact ltS44_sp40_ok
  | 20 => exact ltS44_sp42_ok
  | 21 => exact ltS44_sp44_ok
  | 22 => exact ltS44_sp46_ok
  | 23 => exact ltS44_sp48_ok
  | 24 => exact ltS44_sp50_ok
  | 25 => exact ltS44_sp52_ok
  | 26 => exact ltS44_sp54_ok
  | 27 => exact ltS44_sp56_ok
  | 28 => exact ltS44_sp58_ok
  | _ + 29 => simp [ltS44_spinSpins] at hidx

theorem ltS44_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10237 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10240 : ℝ) / 20000)
    (he0 : (133 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS44_excluded_of_spins ltS44_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
