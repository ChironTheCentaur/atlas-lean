/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatingPrediction
public import Mathlib

/-!
# Tests for `Scaling.SeparatingPrediction`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SeparatingPrediction

/--
info: 'StatMech.Ising.Scaling.Field.freeState_exists_prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.freeState_exists_prediction

/--
info: 'StatMech.Ising.Scaling.Field.freeState_two_mul_stateCov_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.freeState_two_mul_stateCov_le

/--
info: 'StatMech.Ising.Scaling.Field.freeState_site_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.freeState_site_lower

/--
info: 'StatMech.Ising.Scaling.Field.stateCov_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.stateCov_eq_integral

/--
info: 'StatMech.Ising.Scaling.Field.freeState_two_mul_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.freeState_two_mul_sum_le

open Finset StatMech.Ising StatMech.Lattice StatMech.Ising.Scaling.Field

/-- The case used by the prediction bound: a cube surface at the critical point in three
dimensions, with one test inside and one outside. -/
example (R : ℕ) (S D : Finset (Site 3)) (hDS : D ⊆ S)
    (hD : ∀ x : Site 3, x ∈ D ↔ (∀ i, |x i| ≤ 4 * (R : ℤ)) ∧ ∃ i, |x i| = 4 * (R : ℤ))
    {f h : Site 3 → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x, ¬ (∀ i, |x i| < 4 * (R : ℤ)) → f x = 0) (hh : ∀ x, (∀ i, |x i| < 4 * (R : ℤ)) → h x = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (H : ∀ b : Site 3 → ℝ, (∀ x ∉ D, b x = 0) →
      stateCov (StatMech.Ising.betaC 3) S b (f + h) ^ 2 ≤ M * stateCov (StatMech.Ising.betaC 3) S b b) :
    2 * stateCov (StatMech.Ising.betaC 3) S f h ≤ M := by
  refine freeState_two_mul_stateCov_le (StatMech.Ising.Scaling.Transfer.betaC_nonneg 3) hDS {x | ∀ i, |x i| < 4 * (R : ℤ)} ?_
    hf0 hh0 hf hh hM H
  have key : ∀ x y : Site 3, (hypercubicLattice 3).Adj x y → x ∉ D → y ∉ D →
      (∀ i, |x i| < 4 * (R : ℤ)) → ∀ i, |y i| < 4 * (R : ℤ) := by
    intro x y hxy _ hy hx i
    have h1 : ∀ j, |x j - y j| ≤ 1 := fun j => by
      have h := (hypercubicLattice_adj 3 x y).1 hxy
      have := single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [h] at this
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    have h2 : ∀ j, |y j| ≤ 4 * (R : ℤ) := fun j => by
      have a := h1 j; have b := hx j
      rw [abs_le] at a ⊢; rw [abs_lt] at b
      constructor <;> omega
    refine lt_of_le_of_ne (h2 i) fun h => hy ((hD y).2 ⟨h2, i, h⟩)
  exact fun x y hxy hx hy => ⟨key x y hxy hx hy, key y x hxy.symm hy hx⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SeparatingPrediction
