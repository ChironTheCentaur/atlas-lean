/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.LowMomentumBound
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.LowMomentumBound`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.LowMomentumBound

/--
info: 'StatMech.Ising.Infrared.SlidingScale.shat_le_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.shat_le_diag

/--
info: 'StatMech.Ising.Infrared.SlidingScale.exists_shat_ge_boxSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.exists_shat_ge_boxSum

/--
info: 'StatMech.Ising.Infrared.SlidingScale.low_momentum_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.low_momentum_lower_bound

open StatMech.Ising StatMech.Ising.Infrared.SlidingScale MeasureTheory in
/-- The bound for `d = 3` with every quantity written out. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → β < betaC 3 → ∀ R : ℕ, 1 ≤ R →
    ∀ k : Fin 3 → ℝ, (∀ i, |k i| ≤ 1 / R) →
      c * (∑ x ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) R,
        ∫ ω, spin ω 0 * spin ω x ∂(freeState 3 β 0 : Measure _)) ≤
      ∑' x : Fin 3 → ℤ, (∫ ω, spin ω 0 * spin ω x ∂(freeState 3 β 0 : Measure _)) *
        Real.cos (∑ i, k i * x i) := by
  obtain ⟨c, hc, h⟩ := low_momentum_lower_bound (d := 3) le_rfl
  refine ⟨c, hc, fun β hβ hβc R hR k hk => ?_⟩
  have e : ∀ x : Fin 3 → ℤ, ∫ ω, spin ω 0 * spin ω x ∂(freeState 3 β 0 : Measure _) =
      Triviality.freePhysTwoPoint 3 β x := fun x => by
    have := integral_spin_mul_spin hβ (0 : Fin 3 → ℤ) x
    rwa [sub_zero] at this
  simp_rw [e]
  exact h β hβ hβc R hR k hk

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.LowMomentumBound
