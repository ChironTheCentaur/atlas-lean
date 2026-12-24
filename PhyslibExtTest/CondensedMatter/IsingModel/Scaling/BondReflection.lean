/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BondReflection
public import Mathlib

/-!
# Tests for `Scaling.BondReflection`

* Necessity control for `β ≥ 0` in `sum_isingWeight_bondRefl_nonneg`: on the one-edge graph on two
  sites swapped by `θ`, with `A = {1}` and `φ = σ₁`, every other hypothesis holds and
  `∑ w(σ) φ(σ∘θ) φ(σ) = 2 (e^β - e^{-β}) < 0` at `β = -1`.
* The headline `criticalBondRP` in `d = 3`, applied to the bond plane `x₀ = k + 1/2`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BondReflection

open StatMech StatMech.Ising StatMech.Ising.Scaling.LatticeReflection StatMech.Lattice
open MeasureTheory
open scoped BoundedContinuousFunction

/-- The control observable `φ τ = σ₁`. -/
noncomputable def ctrlφ (τ : Fin 2 → Bool) : ℝ := spin τ 1

lemma ctrl_sum_eq (β : ℝ) :
    ∑ τ : Fin 2 → Bool, isingWeight (⊤ : SimpleGraph (Fin 2)) β 0 τ *
      (ctrlφ (τ ∘ Equiv.swap 0 1) * ctrlφ τ) = 2 * (Real.exp β - Real.exp (-β)) := by
  have hE : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by decide
  have hsw : ∀ τ : Fin 2 → Bool, spin (τ ∘ Equiv.swap 0 1) 1 = spin τ 0 := fun τ => by
    simp [spin]
  simp only [isingWeight, hamiltonian, hE, Finset.sum_singleton, bond_mk, zero_mul, sub_zero,
    ctrlφ, hsw]
  let f : Bool × Bool → ℝ := fun p => Real.exp (-β * -((if p.1 then 1 else -1) *
    (if p.2 then 1 else -1))) * ((if p.1 then 1 else -1) * (if p.2 then 1 else -1))
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Bool) _ f (fun τ => by simp [f, spin])]
  simp [f, Fintype.sum_prod_type]
  ring

/-- At `β = -1` the sum is negative. -/
theorem ctrl_sum_neg :
    ∑ τ : Fin 2 → Bool, isingWeight (⊤ : SimpleGraph (Fin 2)) (-1) 0 τ *
      (ctrlφ (τ ∘ Equiv.swap 0 1) * ctrlφ τ) < 0 := by
  rw [ctrl_sum_eq]
  have : Real.exp (-1) < Real.exp (-(-1)) := Real.exp_lt_exp.2 (by norm_num)
  linarith

/-- Control: with `β = -1` every hypothesis of `sum_isingWeight_bondRefl_nonneg` except `β ≥ 0`
holds (`θ = swap`, `A = {1}`, `φ = σ₁`) and its conclusion fails. -/
example : (∀ x : Fin 2, Equiv.swap 0 1 (Equiv.swap 0 1 x) = x) ∧
    (∀ x : Fin 2, x = 1 ↔ ¬ Equiv.swap 0 1 x = 1) ∧
    (∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
      (⊤ : SimpleGraph (Fin 2)).Adj (Equiv.swap 0 1 x) (Equiv.swap 0 1 y)) ∧
    (∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y → x = 1 → ¬ y = 1 → y = Equiv.swap 0 1 x) ∧
    (∀ τ τ' : Fin 2 → Bool, (∀ x, x = 1 → τ x = τ' x) → ctrlφ τ = ctrlφ τ') ∧
    ¬ 0 ≤ ∑ τ : Fin 2 → Bool, isingWeight (⊤ : SimpleGraph (Fin 2)) (-1) 0 τ *
      (ctrlφ (τ ∘ Equiv.swap 0 1) * ctrlφ τ) :=
  ⟨by decide, by decide, by decide, by decide,
    fun τ τ' h => by simp only [ctrlφ, spin, h 1 rfl], not_le.2 ctrl_sum_neg⟩

/-- The same graph with `β = 1` satisfies the lemma, so the control discriminates. -/
example : 0 ≤ ∑ τ : Fin 2 → Bool, isingWeight (⊤ : SimpleGraph (Fin 2)) 1 0 τ *
    (ctrlφ (τ ∘ Equiv.swap 0 1) * ctrlφ τ) :=
  sum_isingWeight_bondRefl_nonneg _ (Equiv.swap 0 1) (by decide) (fun x => x = 1) (by decide)
    (by decide) (by decide) 1 zero_le_one ctrlφ (fun τ τ' h => by simp only [ctrlφ, spin, h 1 rfl])

/-! ### The headline in `d = 3` -/

/-- Critical bond-plane reflection positivity in `ℤ³`, plane `x₀ = k + 1/2`. -/
example (k : ℤ) (F : ConfigSpace (Site 3) →ᵇ ℝ) (hF : DependsOn {x | k < x 0} F) :
    0 ≤ ∫ ω, F (bondActAt 0 k ω) * F ω ∂(critFree 3) :=
  criticalBondRP (by norm_num) 0 k F hF

/-- The bond reflection fixes no site and swaps `x₀ = k` with `x₀ = k + 1`. -/
example (k : ℤ) (x : Site 3) (hx : x 0 = k + 1) : bondθ 0 k x 0 = k := by
  rw [bondθ_apply_self, hx]; ring

/-! ### Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.sum_isingWeight_bondRefl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sum_isingWeight_bondRefl_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.slabMeasure_bondRefl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms slabMeasure_bondRefl_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.tendsto_slabMeasure_spinProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_slabMeasure_spinProd

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.tendsto_integral_of_tendsto_spinProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_integral_of_tendsto_spinProd

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.critFree_bondRefl_zero_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critFree_bondRefl_zero_nonneg

/--
info: 'StatMech.Ising.Scaling.LatticeReflection.criticalBondRP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms criticalBondRP

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BondReflection
