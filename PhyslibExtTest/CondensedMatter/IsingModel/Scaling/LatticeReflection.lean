/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeReflectionCritical
public import Mathlib

/-!
# Tests for `Scaling.LatticeReflection`, `LatticeReflectionL2`, `LatticeReflectionCritical`

* Necessity control for the closed-half hypotheses of `sum_mul_comp_refl_nonneg`: on two sites
  swapped by `θ`, `φ = σ₁ - σ₀` has `φ ∘ θ = -φ`, so `∑ φ (φ ∘ θ) = -8 < 0`. With `A = {0}` this
  `φ` does not depend on `A` only; with `A = univ` the point `0 ∈ A` has `θ 0 ∈ A` but is not fixed.
* The three reflections of `ℤ³` that Qiu's argument uses are instances: `x₀ = 0`, `x₀ = x₁`,
  `x₀ = -x₁`, and their reflection positivity statements elaborate in `d = 3`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LatticeReflection

open StatMech StatMech.Ising StatMech.Ising.Scaling.LatticeReflection StatMech.Lattice
open StatMech.Ising.Scaling.ReflectionSemigroup MeasureTheory

/-- The control observable `φ τ = σ₁ - σ₀` on two sites. -/
noncomputable def ctrlφ (τ : Fin 2 → Bool) : ℝ :=
  (if τ 1 then 1 else -1) - (if τ 0 then 1 else -1)

lemma ctrlφ_swap (τ : Fin 2 → Bool) : ctrlφ (τ ∘ Equiv.swap 0 1) = - ctrlφ τ := by
  simp only [ctrlφ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem ctrl_sum_neg :
    ∑ τ : Fin 2 → Bool, ctrlφ τ * ctrlφ (τ ∘ Equiv.swap 0 1) < 0 := by
  simp_rw [ctrlφ_swap, mul_neg, Finset.sum_neg_distrib, neg_lt_zero]
  refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨![true, false], Finset.mem_univ _, ?_⟩
  norm_num [ctrlφ]

/-- Control: the counting lemma fails without `hφ` (`A = {0}`, other hypotheses hold). -/
example : ¬ ∀ φ : (Fin 2 → Bool) → ℝ,
    0 ≤ ∑ τ : Fin 2 → Bool, φ τ * φ (τ ∘ Equiv.swap 0 1) :=
  fun h => absurd (h ctrlφ) (not_le.2 ctrl_sum_neg)

/-- Control: the counting lemma fails without `hfix` (`A = univ`, `φ` depends on `A`). -/
example : ¬ (∀ (x : Fin 2), x ∈ (Set.univ : Set (Fin 2)) → Equiv.swap 0 1 x ∈ Set.univ →
    Equiv.swap (0 : Fin 2) 1 x = x) := by
  intro h
  have := h 0 trivial trivial
  simp at this

/-- With `A = univ` every hypothesis but `hfix` holds and the conclusion fails for `ctrlφ`. -/
example : (∀ x : Fin 2, x ∉ (Set.univ : Set (Fin 2)) → Equiv.swap 0 1 x ∈ Set.univ) ∧
    (∀ τ τ' : Fin 2 → Bool, (∀ x ∈ (Set.univ : Set (Fin 2)), τ x = τ' x) → ctrlφ τ = ctrlφ τ') ∧
    ∑ τ : Fin 2 → Bool, ctrlφ τ * ctrlφ (τ ∘ Equiv.swap 0 1) < 0 :=
  ⟨fun _ h => absurd trivial h, fun τ τ' h => by rw [funext fun x => h x trivial],
    ctrl_sum_neg⟩

/-! ### The reflections of `ℤ³` used by Qiu -/

/-- `x₀ = 0`. -/
noncomputable example : SiteReflection 3 := coordRefl 0
/-- `x₀ = x₁`. -/
noncomputable example : SiteReflection 3 := diagRefl (i := 0) (j := 1) (by decide)
/-- `x₀ = -x₁`. -/
noncomputable example : SiteReflection 3 := antiDiagRefl (i := 0) (j := 1) (by decide)

example (β h : ℝ) :
    IsRP ((diagRefl (d := 3) (i := 0) (j := 1) (by decide)).reflFree β h)
      (halfL2 (freeState 3 β h : Measure (ConfigSpace (Site 3)))
        {x | 0 ≤ (diagRefl (d := 3) (i := 0) (j := 1) (by decide)).ℓ x}) :=
  SiteReflection.isRP_freeState _ β h

/-- Critical free state, mirror `x₀ - x₁ = k` (translate by `k e₀`). -/
example (k : ℤ) :
    IsRP (reflL2 ((diagRefl (d := 3) (i := 0) (j := 1) (by decide)).actAt (Pi.single 0 k))
      (SiteReflection.measurePreserving_actAt _ (by norm_num) _))
      (halfL2 (critFree 3)
        {x | 0 ≤ (diagRefl (d := 3) (i := 0) (j := 1) (by decide)).ℓ (x - Pi.single 0 k)}) :=
  SiteReflection.isRP_critical _ (by norm_num) _

/-- The mirror of the translated diagonal reflection is `x₀ - x₁ = k`. -/
example (k : ℤ) (x : Site 3) :
    (diagRefl (d := 3) (i := 0) (j := 1) (by decide)).ℓ (x - Pi.single 0 k) = x 0 - x 1 - k := by
  simp [diagRefl]; ring

/-! ### Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.sum_mul_comp_refl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sum_mul_comp_refl_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.SiteReflection.freeMeasure_refl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SiteReflection.freeMeasure_refl_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.SiteReflection.freeState_refl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SiteReflection.freeState_refl_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.SiteReflection.measurePreserving_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SiteReflection.measurePreserving_act

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.probabilityMeasure_eq_of_integral_spinProd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms probabilityMeasure_eq_of_integral_spinProd_eq

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.isRP_halfL2_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isRP_halfL2_of_real

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.SiteReflection.isRP_freeState' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SiteReflection.isRP_freeState

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.freeState_map_shift_at_betaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms freeState_map_shift_at_betaC

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.SiteReflection.freeState_reflAt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SiteReflection.freeState_reflAt_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.SiteReflection.isRP_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SiteReflection.isRP_critical

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LatticeReflection
