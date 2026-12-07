/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baSp8

/-!
# Single-Correlator Spinning Continuum (Final) for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [52..58]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp52_0 :
    top_1ba_boxOk 52 ⟨106, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_1 :
    top_1ba_boxOk 52 ⟨107, 108, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_2 :
    top_1ba_boxOk 52 ⟨108, 109, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_3 :
    top_1ba_boxOk 52 ⟨109, 110, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_4 :
    top_1ba_boxOk 52 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_5 :
    top_1ba_boxOk 52 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_6 :
    top_1ba_boxOk 52 ⟨56, 57, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_7 :
    top_1ba_boxOk 52 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_8 :
    top_1ba_boxOk 52 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_9 :
    top_1ba_boxOk 52 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      52 60 1 53 1 top_1ba_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp52_9 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp54_0 :
    top_1ba_boxOk 54 ⟨110, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_1 :
    top_1ba_boxOk 54 ⟨111, 112, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_2 :
    top_1ba_boxOk 54 ⟨112, 113, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_3 :
    top_1ba_boxOk 54 ⟨113, 114, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_4 :
    top_1ba_boxOk 54 ⟨114, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_5 :
    top_1ba_boxOk 54 ⟨115, 117, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_6 :
    top_1ba_boxOk 54 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_7 :
    top_1ba_boxOk 54 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      54 60 1 55 1 top_1ba_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp54_7 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp56_0 :
    top_1ba_boxOk 56 ⟨228, 231, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp56_1 :
    top_1ba_boxOk 56 ⟨231, 234, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp56_2 :
    top_1ba_boxOk 56 ⟨234, 237, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp56_3 :
    top_1ba_boxOk 56 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      56 60 1 57 1 top_1ba_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp56_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp58_0 :
    top_1ba_boxOk 58 ⟨118, 119, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp58_1 :
    top_1ba_boxOk 58 ⟨119, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      58 60 1 59 1 top_1ba_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp58_1 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem top_1ba_sp_all_ok :
    (List.range top_1ba_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (top_1ba_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact top_1ba_sp2_ok
  | 1 => exact top_1ba_sp4_ok
  | 2 => exact top_1ba_sp6_ok
  | 3 => exact top_1ba_sp8_ok
  | 4 => exact top_1ba_sp10_ok
  | 5 => exact top_1ba_sp12_ok
  | 6 => exact top_1ba_sp14_ok
  | 7 => exact top_1ba_sp16_ok
  | 8 => exact top_1ba_sp18_ok
  | 9 => exact top_1ba_sp20_ok
  | 10 => exact top_1ba_sp22_ok
  | 11 => exact top_1ba_sp24_ok
  | 12 => exact top_1ba_sp26_ok
  | 13 => exact top_1ba_sp28_ok
  | 14 => exact top_1ba_sp30_ok
  | 15 => exact top_1ba_sp32_ok
  | 16 => exact top_1ba_sp34_ok
  | 17 => exact top_1ba_sp36_ok
  | 18 => exact top_1ba_sp38_ok
  | 19 => exact top_1ba_sp40_ok
  | 20 => exact top_1ba_sp42_ok
  | 21 => exact top_1ba_sp44_ok
  | 22 => exact top_1ba_sp46_ok
  | 23 => exact top_1ba_sp48_ok
  | 24 => exact top_1ba_sp50_ok
  | 25 => exact top_1ba_sp52_ok
  | 26 => exact top_1ba_sp54_ok
  | 27 => exact top_1ba_sp56_ok
  | 28 => exact top_1ba_sp58_ok
  | _ + 29 => simp [top_1ba_spinSpins] at hidx

theorem top_1ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20722 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20729 : ℝ) / 40000)
    (he0 : (57 : ℝ) / 40 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  top_1ba_excluded_of_spins top_1ba_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
