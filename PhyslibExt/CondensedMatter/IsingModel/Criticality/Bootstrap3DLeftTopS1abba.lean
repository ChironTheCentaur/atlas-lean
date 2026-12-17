/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaSp7

/-!
# Single Spin Final for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..38]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp30_0 :
    ltS1abba_boxOk 30 ⟨124, 125, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_1 :
    ltS1abba_boxOk 30 ⟨125, 126, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_2 :
    ltS1abba_boxOk 30 ⟨126, 127, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_3 :
    ltS1abba_boxOk 30 ⟨127, 128, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_4 :
    ltS1abba_boxOk 30 ⟨128, 129, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_5 :
    ltS1abba_boxOk 30 ⟨129, 130, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_6 :
    ltS1abba_boxOk 30 ⟨130, 131, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_7 :
    ltS1abba_boxOk 30 ⟨131, 133, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_8 :
    ltS1abba_boxOk 30 ⟨133, 135, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_9 :
    ltS1abba_boxOk 30 ⟨135, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_10 :
    ltS1abba_boxOk 30 ⟨137, 139, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_11 :
    ltS1abba_boxOk 30 ⟨139, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_12 :
    ltS1abba_boxOk 30 ⟨141, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_13 :
    ltS1abba_boxOk 30 ⟨143, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_14 :
    ltS1abba_boxOk 30 ⟨145, 147, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_15 :
    ltS1abba_boxOk 30 ⟨147, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_16 :
    ltS1abba_boxOk 30 ⟨149, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_17 :
    ltS1abba_boxOk 30 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_18 :
    ltS1abba_boxOk 30 ⟨310, 315, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_19 :
    ltS1abba_boxOk 30 ⟨315, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      30 40 1 31 1 ltS1abba_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp30_19 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp32_0 :
    ltS1abba_boxOk 32 ⟨132, 133, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_1 :
    ltS1abba_boxOk 32 ⟨133, 134, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_2 :
    ltS1abba_boxOk 32 ⟨134, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_3 :
    ltS1abba_boxOk 32 ⟨135, 136, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_4 :
    ltS1abba_boxOk 32 ⟨136, 137, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_5 :
    ltS1abba_boxOk 32 ⟨137, 138, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_6 :
    ltS1abba_boxOk 32 ⟨69, 70, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_7 :
    ltS1abba_boxOk 32 ⟨70, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_8 :
    ltS1abba_boxOk 32 ⟨71, 72, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_9 :
    ltS1abba_boxOk 32 ⟨72, 73, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_10 :
    ltS1abba_boxOk 32 ⟨73, 74, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_11 :
    ltS1abba_boxOk 32 ⟨74, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_12 :
    ltS1abba_boxOk 32 ⟨75, 76, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_13 :
    ltS1abba_boxOk 32 ⟨76, 77, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_14 :
    ltS1abba_boxOk 32 ⟨77, 78, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_15 :
    ltS1abba_boxOk 32 ⟨78, 79, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_16 :
    ltS1abba_boxOk 32 ⟨79, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      32 40 1 33 1 ltS1abba_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp32_16 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp34_0 :
    ltS1abba_boxOk 34 ⟨140, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_1 :
    ltS1abba_boxOk 34 ⟨141, 142, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_2 :
    ltS1abba_boxOk 34 ⟨142, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_3 :
    ltS1abba_boxOk 34 ⟨143, 144, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_4 :
    ltS1abba_boxOk 34 ⟨144, 145, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_5 :
    ltS1abba_boxOk 34 ⟨145, 147, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_6 :
    ltS1abba_boxOk 34 ⟨147, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_7 :
    ltS1abba_boxOk 34 ⟨149, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_8 :
    ltS1abba_boxOk 34 ⟨151, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_9 :
    ltS1abba_boxOk 34 ⟨153, 155, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_10 :
    ltS1abba_boxOk 34 ⟨155, 157, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_11 :
    ltS1abba_boxOk 34 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      34 40 1 35 1 ltS1abba_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp34_11 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp36_0 :
    ltS1abba_boxOk 36 ⟨296, 299, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_1 :
    ltS1abba_boxOk 36 ⟨299, 302, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_2 :
    ltS1abba_boxOk 36 ⟨302, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_3 :
    ltS1abba_boxOk 36 ⟨305, 308, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_4 :
    ltS1abba_boxOk 36 ⟨308, 311, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_5 :
    ltS1abba_boxOk 36 ⟨311, 314, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_6 :
    ltS1abba_boxOk 36 ⟨314, 317, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_7 :
    ltS1abba_boxOk 36 ⟨317, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      36 40 1 37 1 ltS1abba_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp36_7 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp38_0 :
    ltS1abba_boxOk 38 ⟨156, 157, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp38_1 :
    ltS1abba_boxOk 38 ⟨157, 158, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp38_2 :
    ltS1abba_boxOk 38 ⟨158, 159, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp38_3 :
    ltS1abba_boxOk 38 ⟨159, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      38 40 1 39 1 ltS1abba_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp38_3 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp_all_ok :
    (List.range ltS1abba_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
        ℓ 40 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS1abba_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS1abba_sp2_ok
  | 1 => exact ltS1abba_sp4_ok
  | 2 => exact ltS1abba_sp6_ok
  | 3 => exact ltS1abba_sp8_ok
  | 4 => exact ltS1abba_sp10_ok
  | 5 => exact ltS1abba_sp12_ok
  | 6 => exact ltS1abba_sp14_ok
  | 7 => exact ltS1abba_sp16_ok
  | 8 => exact ltS1abba_sp18_ok
  | 9 => exact ltS1abba_sp20_ok
  | 10 => exact ltS1abba_sp22_ok
  | 11 => exact ltS1abba_sp24_ok
  | 12 => exact ltS1abba_sp26_ok
  | 13 => exact ltS1abba_sp28_ok
  | 14 => exact ltS1abba_sp30_ok
  | 15 => exact ltS1abba_sp32_ok
  | 16 => exact ltS1abba_sp34_ok
  | 17 => exact ltS1abba_sp36_ok
  | 18 => exact ltS1abba_sp38_ok
  | _ + 19 => simp [ltS1abba_spinSpins] at hidx

theorem ltS1abba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8018 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8021 : ℝ) / 16000)
    (he0 : (10899 : ℝ) / 10000 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS1abba_excluded_of_spins ltS1abba_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
