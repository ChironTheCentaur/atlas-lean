/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContractionRule
public import Mathlib

/-!
# Tests for `Scaling.ContractionRule`

* Control for the weight `ρ` inside the smeared coefficients of `diag_hasSum`: on the
  zero-dimensional torus with `S = 1`, `ρ = 2`, dropping `ρ` from the right side turns the
  identity into `HasSum (fun _ => 1) 2`, which is false.
* Axiom audit of the headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContractionRule

open StatMech.Ising.Scaling.ContractionRule StatMech.Ising.Scaling.TorusFourierDecay
  StatMech.Ising.Scaling.TorusInversion MeasureTheory

theorem coeff_zero_dim (v : ℂ) (n : Fin 0 → ℤ) : torusCoeff (k := 0) (fun _ => v) n = v := by
  simp [torusCoeff, torusChar, Measure.real, volume_pi]

/-- Control: without `ρ` the `k = 0`, `S = 1`, `ρ = 2` instance is false. -/
example : ¬ HasSum (fun n : Fin 0 → ℤ =>
    torusCoeff (k := 0) (fun x => ∫ y, (torusChar (-n) y) • ((fun _ _ => (1 : ℂ)) x y)) n)
    (∫ y : Fin 0 → ℝ, (fun _ => (2 : ℂ)) y • ((fun _ _ => (1 : ℂ)) y y)) := by
  intro h
  have hone : ∀ n : Fin 0 → ℤ, torusCoeff (k := 0)
      (fun x => ∫ y, (torusChar (-n) y) • ((fun _ _ => (1 : ℂ)) x y)) n = 1 := by
    intro n
    simp [torusCoeff, torusChar, Measure.real, volume_pi]
  simp only [hone] at h
  have h2 : (∫ y : Fin 0 → ℝ, (fun _ => (2 : ℂ)) y • ((fun _ _ => (1 : ℂ)) y y)) = 2 := by
    simp [Measure.real, volume_pi]
  rw [h2] at h
  have h1 : HasSum (fun _ : Fin 0 → ℤ => (1 : ℂ)) 1 := by
    simp
  have := h.unique h1
  norm_num at this

/-- ... while the hypotheses of `diag_hasSum` hold for that instance (with `c = 1`, `w = 1`). -/
example : Continuous (Function.uncurry fun (_ _ : Fin 0 → ℝ) => (1 : ℂ)) ∧
    (∀ y, Function.support (fun x : Fin 0 → ℝ => (fun (_ _ : Fin 0 → ℝ) => (1 : ℂ)) x y) ⊆
      cBox 0 1) ∧ Continuous (fun _ : Fin 0 → ℝ => (2 : ℂ)) ∧
    Function.support (fun _ : Fin 0 → ℝ => (2 : ℂ)) ⊆ cBox 0 1 ∧
    Summable (fun _ : Fin 0 → ℤ => (1 : ℝ)) ∧
    ∀ y n, ‖torusCoeff (k := 0) (fun x => (fun (_ _ : Fin 0 → ℝ) => (1 : ℂ)) x y) n‖ ≤ 1 := by
  refine ⟨continuous_const, fun y x _ => ?_, continuous_const, fun x _ => ?_, Summable.of_finite,
    fun y n => ?_⟩
  · simp [cBox, Set.mem_Icc]
  · simp [cBox, Set.mem_Icc]
  · rw [coeff_zero_dim]; simp

/--
info: 'StatMech.Ising.Scaling.ContractionRule.diag_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diag_hasSum

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContractionRule
