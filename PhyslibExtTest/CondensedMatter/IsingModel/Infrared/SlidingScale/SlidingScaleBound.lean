/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.SlidingScaleBound
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.SlidingScaleBound`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.SlidingScaleBound

/--
info: 'StatMech.Ising.Infrared.SlidingScale.sliding_scale_infrared_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.sliding_scale_infrared_bound

/--
info: 'StatMech.Ising.Infrared.SlidingScale.sliding_scale_infrared_bound_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.sliding_scale_infrared_bound_div

/--
info: 'StatMech.Ising.Infrared.SlidingScale.sliding_scale_infrared_bound_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.sliding_scale_infrared_bound_critical

open StatMech.Ising StatMech.Ising.Infrared.SlidingScale MeasureTheory in
/-- The bound with every quantity written out: `χ_n` is the sum of `⟨σ_0 σ_x⟩` over
`x ∈ [-n, n]^d`, where `⟨·⟩` is the free infinite-volume state at zero field. -/
example {d : ℕ} (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → β ≤ betaC d →
    ∀ ℓ L : ℕ, 1 ≤ ℓ → ℓ ≤ L →
      (∑ x ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(L : ℤ)) L,
        ∫ ω, spin ω 0 * spin ω x ∂(freeState d β 0 : Measure _)) / (L : ℝ) ^ 2 ≤
      C * ((∑ x ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(ℓ : ℤ)) ℓ,
        ∫ ω, spin ω 0 * spin ω x ∂(freeState d β 0 : Measure _)) / (ℓ : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := sliding_scale_infrared_bound hd
  refine ⟨C, hC, fun β hβ hβc ℓ L hℓ hL => ?_⟩
  have e : ∀ x : Fin d → ℤ, ∫ ω, spin ω 0 * spin ω x ∂(freeState d β 0 : Measure _) =
      Triviality.freePhysTwoPoint d β x := fun x => by
    have := integral_spin_mul_spin hβ (0 : Fin d → ℤ) x
    rwa [sub_zero] at this
  simp_rw [e]
  exact h β hβ hβc ℓ L hℓ hL

open StatMech.Ising.Scaling StatMech.Ising.Infrared.SlidingScale in
/-- From scale `1`: the critical box sums grow at most like `L²`. -/
example : ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → boxSum (critG 3) L ≤ C * (L : ℝ) ^ 2 := by
  obtain ⟨C, -, h⟩ := sliding_scale_infrared_bound_critical (d := 3) le_rfl
  refine ⟨C * boxSum (critG 3) 1, fun L hL => ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have := h 1 L le_rfl hL
  rw [div_le_iff₀ (by positivity)] at this
  simpa using this

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.SlidingScaleBound
