/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# The Kozma–Nitzan correlation inequalities for finite-graph Bernoulli percolation

This module gives a self-contained, elementary formalization of the Kozma–Nitzan (2024)
percolation correlation inequalities (Conjectures 1, 2, 3, and 4) on arbitrary finite graphs
with arbitrary independent edge weights `p : E → [0, 1]`, following the short proof of
Blanc-Renaudie (2026).

## Main results

For any finite graph `(V, E, ends)` with independent edge-open probabilities `p : E → [0, 1]`,
vertex `v₀ : V`, nonempty vertex set `A : Finset V`, and monotone cluster functional
`F : Finset V → ℝ` (`C₁ ⊆ C₂ → F C₁ ≤ F C₂`):

* `StatMech.Percolation.kozmaNitzan_theorem3`: positivity of the iterated projection operator
  `π_{A ∪ {b}, ℬ} ∘ κ_{b, A}` on monotone cluster functionals (for `p_e ∈ (0, 1)`).
* `StatMech.Percolation.kozmaNitzan_theorem2`: positivity of `π_{A, ℬ} Δ_{A, F}` for every
  disjoint vertex list `ℬ`.
* `StatMech.Percolation.kozmaNitzan_theorem1` (Kozma–Nitzan Conjecture 4):
  there exists `a ∈ A` minimizing `𝔼[F(C_a)]` over `A` such that
  `𝔼[F(C_{v₀}); v₀ ↔ A] ≥ 𝔼[F(C_a); v₀ ↔ A]`.
* `StatMech.Percolation.kozmaNitzan_conjecture2_strong` (Kozma–Nitzan strong Conjecture 2):
  `∃ a ∈ A, ℙ(v₀ ↔ b, v₀ ↔ A) ≥ ℙ(a ↔ b, v₀ ↔ A)`.
* `StatMech.Percolation.kozmaNitzan_conjecture1` (Kozma–Nitzan Conjecture 1):
  `∃ a ∈ A, ℙ(v₀ ↔ b) ≥ ℙ(v₀ ↔ b, v₀ ↔ A) ≥ ℙ(v₀ ↔ A) * ℙ(a ↔ b)`.

## References

* G. Kozma and S. Nitzan, *A reduction of the θ(p_c) = 0 problem to a conjectured inequality*,
  arXiv:2401.12397 (2024).
* A. Blanc-Renaudie, *Notes on Kozma and Nitzan's proof of θ(p_c) = 0*,
  arXiv:2610.10502 (2026).
-/

@[expose] public section

open Finset Filter Topology
open scoped BigOperators

namespace StatMech
namespace Percolation

/-! ## A. Finite product Bernoulli measures, expectation, and Harris/FKG -/

section FiniteProduct

universe u
variable {E : Type u}

/-- `f` depends only on coordinates satisfying `Q : E → Prop`. -/
def knDependsOn (Q : E → Prop) (f : (E → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : E → Bool, (∀ e, Q e → ω₁ e = ω₂ e) → f ω₁ = f ω₂

/-- Pointwise order on edge configurations (`ω₁ ≤ ω₂` means every `ω₁`-open edge is `ω₂`-open). -/
def knConfigLe (ω₁ ω₂ : E → Bool) : Prop :=
  ∀ e, ω₁ e = true → ω₂ e = true

variable [Fintype E]

/-- Product Bernoulli weight of an edge configuration `ω : E → Bool` under edge probabilities
`p : E → ℝ`. -/
def knWeight (p : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p e else 1 - p e

lemma knWeight_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (ω : E → Bool) :
    0 ≤ knWeight p ω := by
  apply Finset.prod_nonneg
  intro e _
  cases ω e <;> simp [(hp e).1, sub_nonneg.mpr (hp e).2]

lemma knWeight_pos {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1) (ω : E → Bool) :
    0 < knWeight p ω := by
  apply Finset.prod_pos
  intro e _
  cases ω e <;> simp [(hp e).1, sub_pos.mpr (hp e).2]

variable [DecidableEq E]

/-- Expectation of `X : (E → Bool) → ℝ` under edge probabilities `p`. -/
def knExp (p : E → ℝ) (X : (E → Bool) → ℝ) : ℝ :=
  ∑ ω : E → Bool, knWeight p ω * X ω

/-- Probability of an event `P` on `(E → Bool)` under edge probabilities `p`. -/
noncomputable def knProb (p : E → ℝ) (P : (E → Bool) → Prop) : ℝ :=
  open scoped Classical in knExp p (fun ω => if P ω then 1 else 0)

lemma knWeight_sum_eq_one (p : E → ℝ) : ∑ ω : E → Bool, knWeight p ω = 1 := by
  unfold knWeight
  have h := Fintype.prod_sum (fun (e : E) (b : Bool) => if b then p e else 1 - p e)
  rw [← h]
  apply Finset.prod_eq_one
  intro e _
  rw [Fintype.sum_bool]
  simp

lemma knExp_const (p : E → ℝ) (c : ℝ) : knExp p (fun _ => c) = c := by
  unfold knExp
  rw [← Finset.sum_mul, knWeight_sum_eq_one, one_mul]

lemma knExp_add (p : E → ℝ) (X Y : (E → Bool) → ℝ) :
    knExp p (fun ω => X ω + Y ω) = knExp p X + knExp p Y := by
  unfold knExp
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma knExp_sub (p : E → ℝ) (X Y : (E → Bool) → ℝ) :
    knExp p (fun ω => X ω - Y ω) = knExp p X - knExp p Y := by
  unfold knExp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma knExp_smul (p : E → ℝ) (c : ℝ) (X : (E → Bool) → ℝ) :
    knExp p (fun ω => c * X ω) = c * knExp p X := by
  unfold knExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma knExp_mul_const (p : E → ℝ) (X : (E → Bool) → ℝ) (c : ℝ) :
    knExp p (fun ω => X ω * c) = knExp p X * c := by
  unfold knExp
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma knExp_sum {ι : Type*} (p : E → ℝ) (I : Finset ι) (X : ι → (E → Bool) → ℝ) :
    knExp p (fun ω => ∑ i ∈ I, X i ω) = ∑ i ∈ I, knExp p (X i) := by
  unfold knExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma knExp_mono {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {X Y : (E → Bool) → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    knExp p X ≤ knExp p Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hXY ω) (knWeight_nonneg hp ω)

lemma knExp_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {X : (E → Bool) → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ knExp p X := by
  simpa only [knExp_const] using knExp_mono hp hX

lemma knProb_eq_knExp (p : E → ℝ) (P : (E → Bool) → Prop) [DecidablePred P] :
    knProb p P = knExp p (fun ω => if P ω then 1 else 0) := by
  unfold knProb
  congr 1; funext ω
  by_cases h : P ω <;> simp [h]

lemma knProb_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (P : (E → Bool) → Prop) :
    0 ≤ knProb p P := by
  classical
  rw [knProb_eq_knExp]
  exact knExp_nonneg hp fun ω => by split_ifs <;> norm_num

lemma knProb_le_one {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (P : (E → Bool) → Prop) :
    knProb p P ≤ 1 := by
  classical
  rw [knProb_eq_knExp]
  simpa only [knExp_const] using knExp_mono hp (Y := fun _ => (1 : ℝ))
    fun ω => by split_ifs <;> norm_num

lemma knProb_mono {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {P Q : (E → Bool) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    knProb p P ≤ knProb p Q := by
  classical
  rw [knProb_eq_knExp, knProb_eq_knExp]
  exact knExp_mono hp fun ω => by
    by_cases hP : P ω
    · simp [hP, hPQ ω hP]
    · by_cases hQ : Q ω <;> simp [hP, hQ]

lemma knProb_pos_of_witness {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {P : (E → Bool) → Prop} {ω₀ : E → Bool} (hω₀ : P ω₀) :
    0 < knProb p P := by
  classical
  rw [knProb_eq_knExp]
  unfold knExp
  refine lt_of_lt_of_le (knWeight_pos hp ω₀) ?_
  have hle : knWeight p ω₀ * (if P ω₀ then (1 : ℝ) else 0) ≤
      ∑ ω : E → Bool, knWeight p ω * (if P ω then 1 else 0) :=
    Finset.single_le_sum (f := fun ω => knWeight p ω * (if P ω then (1 : ℝ) else 0))
      (fun ω _ => mul_nonneg (knWeight_pos hp ω).le (by split_ifs <;> norm_num))
      (Finset.mem_univ ω₀)
  simpa [hω₀] using hle

/-- **Product factorization across complementary edge sets:** if `f` depends only on edges
satisfying `Q` and `g` depends only on edges satisfying `¬ Q`, then `𝔼[f · g] = 𝔼[f] · 𝔼[g]`. -/
theorem knExp_mul_of_disjoint_dep (p : E → ℝ) (Q : E → Prop)
    (f g : (E → Bool) → ℝ)
    (hf : knDependsOn Q f) (hg : knDependsOn (fun e => ¬ Q e) g) :
    knExp p (fun ω => f ω * g ω) = knExp p f * knExp p g := by
  classical
  let eSplit : (E → Bool) ≃ ({e // Q e} → Bool) × ({e // ¬ Q e} → Bool) :=
    { toFun := fun ω => (fun e => ω e.1, fun e => ω e.1)
      invFun := fun pair e => if h : Q e then pair.1 ⟨e, h⟩ else pair.2 ⟨e, h⟩
      left_inv := fun ω => by funext e; by_cases h : Q e <;> simp [h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by ext ⟨e, h⟩ <;> simp [h] }
  let w₁ : ({e // Q e} → Bool) → ℝ :=
    fun ω₁ => ∏ e : {e // Q e}, if ω₁ e then p e.1 else 1 - p e.1
  let w₂ : ({e // ¬ Q e} → Bool) → ℝ :=
    fun ω₂ => ∏ e : {e // ¬ Q e}, if ω₂ e then p e.1 else 1 - p e.1
  let f₁ : ({e // Q e} → Bool) → ℝ := fun ω₁ => f (eSplit.symm (ω₁, fun _ => false))
  let g₂ : ({e // ¬ Q e} → Bool) → ℝ := fun ω₂ => g (eSplit.symm (fun _ => false, ω₂))
  have hw : ∀ ω₁ ω₂, knWeight p (eSplit.symm (ω₁, ω₂)) = w₁ ω₁ * w₂ ω₂ := by
    intro ω₁ ω₂
    unfold knWeight w₁ w₂
    rw [← Fintype.prod_subtype_mul_prod_subtype Q
      (fun e => if eSplit.symm (ω₁, ω₂) e then p e else 1 - p e)]
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_; simp [eSplit, e.2]
    · refine Finset.prod_congr rfl fun e _ => ?_; simp [eSplit, e.2]
  have hf_eq : ∀ ω₁ ω₂, f (eSplit.symm (ω₁, ω₂)) = f₁ ω₁ := fun ω₁ ω₂ =>
    hf _ _ fun e he => by simp [eSplit, he]
  have hg_eq : ∀ ω₁ ω₂, g (eSplit.symm (ω₁, ω₂)) = g₂ ω₂ := fun ω₁ ω₂ =>
    hg _ _ fun e he => by simp [eSplit, he]
  have hw₁_sum : ∑ ω₁ : {e // Q e} → Bool, w₁ ω₁ = 1 := by
    simpa [knWeight, w₁] using knWeight_sum_eq_one (fun e : {e // Q e} => p e.1)
  have hw₂_sum : ∑ ω₂ : {e // ¬ Q e} → Bool, w₂ ω₂ = 1 := by
    simpa [knWeight, w₂] using knWeight_sum_eq_one (fun e : {e // ¬ Q e} => p e.1)
  have hLHS : knExp p (fun ω => f ω * g ω) =
      (∑ ω₁, w₁ ω₁ * f₁ ω₁) * (∑ ω₂, w₂ ω₂ * g₂ ω₂) := by
    unfold knExp
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
    dsimp only
    rw [hw, hf_eq, hg_eq]
    ring
  have hfSum : knExp p f = ∑ ω₁, w₁ ω₁ * f₁ ω₁ := by
    unfold knExp
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    calc
      ∑ ω₁, ∑ ω₂, knWeight p (eSplit.symm (ω₁, ω₂)) * f (eSplit.symm (ω₁, ω₂))
          = ∑ ω₁, (w₁ ω₁ * f₁ ω₁) * ∑ ω₂, w₂ ω₂ := by
            refine Finset.sum_congr rfl fun ω₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω₂ _ => ?_
            rw [hw, hf_eq]; ring
      _ = ∑ ω₁, w₁ ω₁ * f₁ ω₁ := by simp [hw₂_sum]
  have hgSum : knExp p g = ∑ ω₂, w₂ ω₂ * g₂ ω₂ := by
    unfold knExp
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    calc
      ∑ ω₁, ∑ ω₂, knWeight p (eSplit.symm (ω₁, ω₂)) * g (eSplit.symm (ω₁, ω₂))
          = (∑ ω₁, w₁ ω₁) * ∑ ω₂, w₂ ω₂ * g₂ ω₂ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω₂ _ => ?_
            rw [hw, hg_eq]; ring
      _ = ∑ ω₂, w₂ ω₂ * g₂ ω₂ := by simp [hw₁_sum]
  rw [hLHS, hfSum, hgSum]

/-- **Harris–FKG inequality** for finite product Bernoulli measures with arbitrary weights
`p : E → [0, 1]`. -/
theorem knHarris_fkg :
    ∀ {E : Type u} [Fintype E] [DecidableEq E] (p : E → ℝ),
      (∀ e, 0 ≤ p e ∧ p e ≤ 1) →
      ∀ (f g : (E → Bool) → ℝ),
        (∀ ω₁ ω₂, knConfigLe ω₁ ω₂ → f ω₁ ≤ f ω₂) →
        (∀ ω₁ ω₂, knConfigLe ω₁ ω₂ → g ω₁ ≤ g ω₂) →
        knExp p f * knExp p g ≤ knExp p (fun ω => f ω * g ω) := by
  intro E _ _ p hp f g hf hg
  suffices ∀ n : ℕ, ∀ {E' : Type u} [Fintype E'] [DecidableEq E'], Fintype.card E' = n →
      ∀ (p' : E' → ℝ), (∀ e, 0 ≤ p' e ∧ p' e ≤ 1) →
      ∀ (f' g' : (E' → Bool) → ℝ),
        (∀ ω₁ ω₂, knConfigLe ω₁ ω₂ → f' ω₁ ≤ f' ω₂) →
        (∀ ω₁ ω₂, knConfigLe ω₁ ω₂ → g' ω₁ ≤ g' ω₂) →
        knExp p' f' * knExp p' g' ≤ knExp p' (fun ω => f' ω * g' ω) from
    this (Fintype.card E) rfl p hp f g hf hg
  intro n
  induction n with
  | zero =>
    intro E' _ _ hcard p' _ f' g' _ _
    have : IsEmpty E' := Fintype.card_eq_zero_iff.mp hcard
    let ω₀ : E' → Bool := fun e => isEmptyElim e
    have hU : (Finset.univ : Finset (E' → Bool)) = {ω₀} := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun e => isEmptyElim e
    have hw : knWeight p' ω₀ = 1 := by simp [knWeight]
    unfold knExp
    rw [hU]
    simp [hw]
  | succ m ih =>
    intro E' _ _ hcard p' hp' f' g' hf' hg'
    have hne : Nonempty E' := Fintype.card_pos_iff.mp (by omega)
    let e₀ : E' := Classical.choice hne
    let E'' := {e : E' // e ≠ e₀}
    have hcard'' : Fintype.card E'' = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
    let eSplit : (E' → Bool) ≃ Bool × (E'' → Bool) :=
      { toFun := fun ω => (ω e₀, fun e => ω e.1)
        invFun := fun pair e => if h : e = e₀ then pair.1 else pair.2 ⟨e, h⟩
        left_inv := fun ω => by funext e; by_cases h : e = e₀ <;> simp [h]
        right_inv := fun ⟨b, ω'⟩ => by
          ext
          · simp
          · rename_i e; simp [e.2] }
    let p'' : E'' → ℝ := fun e => p' e.1
    have hp'' : ∀ e : E'', 0 ≤ p'' e ∧ p'' e ≤ 1 := fun e => hp' e.1
    let fb : Bool → (E'' → Bool) → ℝ := fun b ω' => f' (eSplit.symm (b, ω'))
    let gb : Bool → (E'' → Bool) → ℝ := fun b ω' => g' (eSplit.symm (b, ω'))
    have hfb_mono : ∀ b ω₁ ω₂, knConfigLe ω₁ ω₂ → fb b ω₁ ≤ fb b ω₂ := by
      intro b ω₁ ω₂ hle
      refine hf' _ _ fun e he => ?_
      by_cases h : e = e₀
      · simpa [eSplit, h] using he
      · simp only [eSplit, Equiv.coe_fn_symm_mk, dite_eq_right h] at he ⊢
        exact hle ⟨e, h⟩ he
    have hgb_mono : ∀ b ω₁ ω₂, knConfigLe ω₁ ω₂ → gb b ω₁ ≤ gb b ω₂ := by
      intro b ω₁ ω₂ hle
      refine hg' _ _ fun e he => ?_
      by_cases h : e = e₀
      · simpa [eSplit, h] using he
      · simp only [eSplit, Equiv.coe_fn_symm_mk, dite_eq_right h] at he ⊢
        exact hle ⟨e, h⟩ he
    have hfb_bool : ∀ ω', fb false ω' ≤ fb true ω' := fun ω' =>
      hf' _ _ fun e he => by
        by_cases h : e = e₀
        · simp [eSplit, h] at he
        · simpa [eSplit, h] using he
    have hgb_bool : ∀ ω', gb false ω' ≤ gb true ω' := fun ω' =>
      hg' _ _ fun e he => by
        by_cases h : e = e₀
        · simp [eSplit, h] at he
        · simpa [eSplit, h] using he
    have hdecomp : ∀ (X : (E' → Bool) → ℝ),
        knExp p' X = p' e₀ * knExp p'' (fun ω' => X (eSplit.symm (true, ω'))) +
          (1 - p' e₀) * knExp p'' (fun ω' => X (eSplit.symm (false, ω'))) := by
      intro X
      unfold knExp
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      have hw : ∀ b ω', knWeight p' (eSplit.symm (b, ω')) =
          (if b then p' e₀ else 1 - p' e₀) * knWeight p'' ω' := by
        intro b ω'
        unfold knWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
        have h1 : (if eSplit.symm (b, ω') e₀ then p' e₀ else 1 - p' e₀) =
            (if b then p' e₀ else 1 - p' e₀) := by simp [eSplit]
        rw [h1]
        congr 1
        refine Finset.prod_bij (fun e he => ⟨e, (Finset.mem_erase.mp he).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e _ => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩, rfl⟩)
          (fun e he => ?_)
        have hne' : e ≠ e₀ := (Finset.mem_erase.mp he).1
        simp [eSplit, hne', p'']
      simp_rw [hw, ite_true, Bool.false_eq_true, ite_false, mul_assoc, ← Finset.mul_sum]
    have hIH_t := ih hcard'' p'' hp'' (fb true) (gb true) (hfb_mono true) (hgb_mono true)
    have hIH_f := ih hcard'' p'' hp'' (fb false) (gb false) (hfb_mono false) (hgb_mono false)
    have hEt : knExp p'' (fb false) ≤ knExp p'' (fb true) := knExp_mono hp'' hfb_bool
    have hGt : knExp p'' (gb false) ≤ knExp p'' (gb true) := knExp_mono hp'' hgb_bool
    have hp0 : 0 ≤ p' e₀ := (hp' e₀).1
    have hp1 : 0 ≤ 1 - p' e₀ := sub_nonneg.mpr (hp' e₀).2
    rw [hdecomp f', hdecomp g', hdecomp (fun ω => f' ω * g' ω)]
    have hcheb :
        (p' e₀ * knExp p'' (fb true) + (1 - p' e₀) * knExp p'' (fb false)) *
          (p' e₀ * knExp p'' (gb true) + (1 - p' e₀) * knExp p'' (gb false)) ≤
        p' e₀ * (knExp p'' (fb true) * knExp p'' (gb true)) +
          (1 - p' e₀) * (knExp p'' (fb false) * knExp p'' (gb false)) := by
      have hsq : 0 ≤ p' e₀ * (1 - p' e₀) *
          (knExp p'' (fb true) - knExp p'' (fb false)) *
          (knExp p'' (gb true) - knExp p'' (gb false)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp0 hp1) (sub_nonneg.mpr hEt))
          (sub_nonneg.mpr hGt)
      nlinarith
    exact hcheb.trans (add_le_add (mul_le_mul_of_nonneg_left hIH_t hp0)
      (mul_le_mul_of_nonneg_left hIH_f hp1))

end FiniteProduct

/-! ## B. Graph connectivity, clusters, and `maskOff` (Aizenman's off method) -/

section GraphClusters

variable {V E : Type*}

/-- One-step open adjacency in `(V, E, ends)` under edge configuration `ω`. -/
def knAdj (ends : E → V × V) (ω : E → Bool) (u v : V) : Prop :=
  ∃ e : E, ω e = true ∧
    ((ends e).1 = u ∧ (ends e).2 = v ∨ (ends e).1 = v ∧ (ends e).2 = u)

/-- Open connectivity relation `u ↔ v` in `(V, E, ends)` under configuration `ω`. -/
def knConn (ends : E → V × V) (ω : E → Bool) (u v : V) : Prop :=
  Relation.ReflTransGen (knAdj ends ω) u v

lemma knAdj_symm {ends : E → V × V} {ω : E → Bool} {u v : V}
    (h : knAdj ends ω u v) : knAdj ends ω v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma knAdj_mono {ends : E → V × V} {ω₁ ω₂ : E → Bool} (hω : knConfigLe ω₁ ω₂)
    {u v : V} (h : knAdj ends ω₁ u v) : knAdj ends ω₂ u v := by
  rcases h with ⟨e, he, hend⟩
  exact ⟨e, hω e he, hend⟩

lemma knConn_refl (ends : E → V × V) (ω : E → Bool) (u : V) :
    knConn ends ω u u :=
  Relation.ReflTransGen.refl

lemma knConn_symm {ends : E → V × V} {ω : E → Bool} {u v : V}
    (h : knConn ends ω u v) : knConn ends ω v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (knAdj_symm hstep) ih

lemma knConn_trans {ends : E → V × V} {ω : E → Bool} {u v w : V}
    (h1 : knConn ends ω u v) (h2 : knConn ends ω v w) : knConn ends ω u w :=
  Relation.ReflTransGen.trans h1 h2

lemma knConn_mono {ends : E → V × V} {ω₁ ω₂ : E → Bool} (hω : knConfigLe ω₁ ω₂)
    {u v : V} (h : knConn ends ω₁ u v) : knConn ends ω₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (knAdj_mono hω hstep)

lemma knConn_false_iff (ends : E → V × V) (u v : V) :
    knConn ends (fun _ => false) u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      rcases hstep with ⟨e, he, _⟩
      simp at he
  · rintro rfl; exact knConn_refl ends _ u

/-- Connectivity of vertex `u` to a set of vertices `S`. -/
def knConnSet (ends : E → V × V) (ω : E → Bool) (u : V) (S : Finset V) : Prop :=
  ∃ s ∈ S, knConn ends ω u s

lemma knConnSet_mono {ends : E → V × V} {ω₁ ω₂ : E → Bool} (hω : knConfigLe ω₁ ω₂)
    {u : V} {S : Finset V} (h : knConnSet ends ω₁ u S) : knConnSet ends ω₂ u S := by
  rcases h with ⟨s, hs, hconn⟩
  exact ⟨s, hs, knConn_mono hω hconn⟩

/-- Edge `e` touches vertex set `K` if at least one of its endpoints lies in `K`. -/
def knEdgeTouches (ends : E → V × V) (K : Finset V) (e : E) : Prop :=
  (ends e).1 ∈ K ∨ (ends e).2 ∈ K

/-- Deterministic configuration projection forcing all edges touching `K` to be closed. -/
noncomputable def knMaskOff (ends : E → V × V) (K : Finset V) (ω : E → Bool) : E → Bool :=
  open scoped Classical in fun e => if knEdgeTouches ends K e then false else ω e

lemma knMaskOff_le (ends : E → V × V) (K : Finset V) (ω : E → Bool) :
    knConfigLe (knMaskOff ends K ω) ω := by
  classical
  intro e he
  dsimp only [knMaskOff] at he
  split_ifs at he
  exact he

lemma knMaskOff_antitone {ends : E → V × V} {K₁ K₂ : Finset V} (hK : K₁ ⊆ K₂) (ω : E → Bool) :
    knConfigLe (knMaskOff ends K₂ ω) (knMaskOff ends K₁ ω) := by
  classical
  intro e he
  dsimp only [knMaskOff] at he ⊢
  by_cases h₂ : knEdgeTouches ends K₂ e
  · rw [ite_eq_left h₂] at he; simp at he
  · have h₁ : ¬ knEdgeTouches ends K₁ e := fun h =>
      h₂ (h.imp (fun hx => hK hx) (fun hx => hK hx))
    rw [ite_eq_right h₂] at he
    rwa [ite_eq_right h₁]

lemma knMaskOff_mono_config (ends : E → V × V) (K : Finset V)
    {ω₁ ω₂ : E → Bool} (hω : knConfigLe ω₁ ω₂) :
    knConfigLe (knMaskOff ends K ω₁) (knMaskOff ends K ω₂) := by
  classical
  intro e he
  dsimp only [knMaskOff] at he ⊢
  by_cases hK : knEdgeTouches ends K e
  · rw [ite_eq_left hK] at he; simp at he
  · rw [ite_eq_right hK] at he ⊢
    exact hω e he

lemma knMaskOff_dependsOn_not_touches (ends : E → V × V) (K : Finset V)
    (X : (E → Bool) → ℝ) :
    knDependsOn (fun e => ¬ knEdgeTouches ends K e) (fun ω => X (knMaskOff ends K ω)) := by
  classical
  intro ω₁ ω₂ hEq
  have hω : knMaskOff ends K ω₁ = knMaskOff ends K ω₂ := by
    funext e
    dsimp only [knMaskOff]
    by_cases h : knEdgeTouches ends K e
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, hEq e h]
  dsimp only
  rw [hω]

lemma knConn_exit_edge {ends : E → V × V} {ω : E → Bool} {K : Finset V} {u v : V}
    (h : knConn ends ω u v) (hu : u ∈ K) (hv : v ∉ K) :
    ∃ a ∈ K, ∃ b ∉ K, knAdj ends ω a b := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ K
    · exact ⟨b, hb, c, hv, hbc⟩
    · exact ih hb

lemma knConn_within_agree {ends : E → V × V} {ω₁ ω₂ : E → Bool} {K : Finset V}
    (hEq : ∀ e, knEdgeTouches ends K e → ω₁ e = ω₂ e)
    {u v : V} (h : knConn ends ω₁ u v)
    (hclosed : ∀ a ∈ K, ∀ b, knAdj ends ω₁ a b → b ∈ K) (hu : u ∈ K) :
    knConn ends ω₂ u v ∧ v ∈ K := by
  induction h with
  | refl => exact ⟨knConn_refl ends ω₂ u, hu⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hub, hbK⟩
    have hcK : c ∈ K := hclosed b hbK c hbc
    rcases hbc with ⟨e, he, hend⟩
    have htouch : knEdgeTouches ends K e := by
      rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl hbK
      · exact Or.inr hbK
    exact ⟨Relation.ReflTransGen.tail hub ⟨e, (hEq e htouch).symm.trans he, hend⟩, hcK⟩

/-- Aizenman's off-expectation `𝔼_{off K}[X] = 𝔼_p[X ∘ maskOff K]`. -/
noncomputable def knOffExp [Fintype E] [DecidableEq E] (ends : E → V × V) (p : E → ℝ)
    (K : Finset V) (X : (E → Bool) → ℝ) : ℝ :=
  knExp p (fun ω => X (knMaskOff ends K ω))

lemma knHarris_off_cov_nonneg [Fintype E] [DecidableEq E] (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (K : Finset V) (f g : (E → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, knConfigLe ω₁ ω₂ → f ω₁ ≤ f ω₂)
    (hg : ∀ ω₁ ω₂, knConfigLe ω₁ ω₂ → g ω₁ ≤ g ω₂) :
    knOffExp ends p K f * knOffExp ends p K g ≤
      knOffExp ends p K (fun ω => f ω * g ω) :=
  knHarris_fkg p hp (fun ω => f (knMaskOff ends K ω)) (fun ω => g (knMaskOff ends K ω))
    (fun _ _ h => hf _ _ (knMaskOff_mono_config ends K h))
    (fun _ _ h => hg _ _ (knMaskOff_mono_config ends K h))

variable [Fintype V]

/-- Open cluster `C_x(ω)` of a vertex `x`. -/
noncomputable def knCluster (ends : E → V × V) (ω : E → Bool) (x : V) : Finset V :=
  open scoped Classical in Finset.univ.filter (knConn ends ω x)

/-- Union `C_S(ω)` of open clusters of vertices in `S`. -/
noncomputable def knClusterSet (ends : E → V × V) (ω : E → Bool) (S : Finset V) : Finset V :=
  open scoped Classical in Finset.univ.filter (fun y => knConnSet ends ω y S)

lemma mem_knCluster {ends : E → V × V} {ω : E → Bool} {x y : V} :
    y ∈ knCluster ends ω x ↔ knConn ends ω x y := by
  classical simp [knCluster]

lemma self_mem_knCluster (ends : E → V × V) (ω : E → Bool) (x : V) :
    x ∈ knCluster ends ω x :=
  mem_knCluster.mpr (knConn_refl ends ω x)

lemma knCluster_eq_of_conn {ends : E → V × V} {ω : E → Bool} {x y : V}
    (h : knConn ends ω x y) : knCluster ends ω x = knCluster ends ω y := by
  ext z
  simp only [mem_knCluster]
  exact ⟨fun hxz => knConn_trans (knConn_symm h) hxz, fun hyz => knConn_trans h hyz⟩

lemma knCluster_false (ends : E → V × V) (x : V) :
    knCluster ends (fun _ => false) x = {x} := by
  ext y
  simp [mem_knCluster, knConn_false_iff, eq_comm]

lemma knCluster_mono {ends : E → V × V} {ω₁ ω₂ : E → Bool} (hω : knConfigLe ω₁ ω₂) (x : V) :
    knCluster ends ω₁ x ⊆ knCluster ends ω₂ x :=
  fun _ hy => mem_knCluster.mpr (knConn_mono hω (mem_knCluster.mp hy))

lemma mem_knClusterSet {ends : E → V × V} {ω : E → Bool} {S : Finset V} {y : V} :
    y ∈ knClusterSet ends ω S ↔ knConnSet ends ω y S := by
  classical simp [knClusterSet]

lemma subset_knClusterSet (ends : E → V × V) (ω : E → Bool) (S : Finset V) :
    S ⊆ knClusterSet ends ω S :=
  fun s hs => mem_knClusterSet.mpr ⟨s, hs, knConn_refl ends ω s⟩

lemma knClusterSet_singleton (ends : E → V × V) (ω : E → Bool) (x : V) :
    knClusterSet ends ω {x} = knCluster ends ω x := by
  ext y
  simp only [mem_knClusterSet, knConnSet, Finset.mem_singleton, exists_eq_left, mem_knCluster]
  exact ⟨knConn_symm, knConn_symm⟩

lemma knClusterSet_mono {ends : E → V × V} {ω₁ ω₂ : E → Bool} (hω : knConfigLe ω₁ ω₂)
    (S : Finset V) : knClusterSet ends ω₁ S ⊆ knClusterSet ends ω₂ S :=
  fun _ hy => mem_knClusterSet.mpr (knConnSet_mono hω (mem_knClusterSet.mp hy))

/-- **Cluster-boundary locality:** `{ω | knClusterSet ends ω S = K}` depends only on edges
touching `K`. -/
lemma knClusterSet_eq_iff_of_agree_touches {ends : E → V × V} {S K : Finset V}
    {ω₁ ω₂ : E → Bool} (hEq : ∀ e, knEdgeTouches ends K e → ω₁ e = ω₂ e) :
    knClusterSet ends ω₁ S = K ↔ knClusterSet ends ω₂ S = K := by
  suffices hdir : ∀ {α β : E → Bool},
      (∀ e, knEdgeTouches ends K e → α e = β e) →
      knClusterSet ends α S = K → knClusterSet ends β S = K from
    ⟨hdir hEq, hdir (fun e he => (hEq e he).symm)⟩
  intro α β hAB hK
  have hclosedα : ∀ a ∈ K, ∀ b, knAdj ends α a b → b ∈ K := by
    intro a ha b hab
    rw [← hK, mem_knClusterSet] at ha ⊢
    rcases ha with ⟨s, hs, hsa⟩
    exact ⟨s, hs, knConn_trans (knConn_symm (Relation.ReflTransGen.single hab)) hsa⟩
  ext y
  rw [mem_knClusterSet]
  constructor
  · rintro ⟨s, hs, hys⟩
    by_contra hyK
    have hsK : s ∈ K := hK ▸ subset_knClusterSet ends α S hs
    obtain ⟨a, haK, b, hbK, hab⟩ := knConn_exit_edge (knConn_symm hys) hsK hyK
    rcases hab with ⟨e, he, hend⟩
    have htouch : knEdgeTouches ends K e := by
      rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl haK
      · exact Or.inr haK
    exact hbK (hclosedα a haK b ⟨e, (hAB e htouch).trans he, hend⟩)
  · intro hyK
    rcases mem_knClusterSet.mp (hK.symm ▸ hyK) with ⟨s, hs, hys⟩
    exact ⟨s, hs, (knConn_within_agree hAB hys hclosedα hyK).1⟩

lemma knConn_eq_maskOff_of_clusterSet_eq {ends : E → V × V} {ω : E → Bool} {S K : Finset V}
    (hK : knClusterSet ends ω S = K) {x : V} (hx : x ∉ K) (y : V) :
    knConn ends ω x y ↔ knConn ends (knMaskOff ends K ω) x y := by
  classical
  constructor
  · intro h
    have havoid : ∀ z, knConn ends ω x z → z ∉ K := by
      intro z hxz hzK
      rw [← hK, mem_knClusterSet] at hzK
      rcases hzK with ⟨s, hs, hzs⟩
      exact hx (hK ▸ mem_knClusterSet.mpr ⟨s, hs, knConn_trans hxz hzs⟩)
    induction h with
    | refl => exact knConn_refl ends _ x
    | @tail b c hxb hbc ih =>
      have hb : b ∉ K := havoid b hxb
      have hc : c ∉ K := havoid c (Relation.ReflTransGen.tail hxb hbc)
      rcases hbc with ⟨e, he, hend⟩
      have hnt : ¬ knEdgeTouches ends K e := by
        rintro (h1 | h2)
        · rcases hend with ⟨h1', _⟩ | ⟨h1', _⟩
          · exact hb (h1' ▸ h1)
          · exact hc (h1' ▸ h1)
        · rcases hend with ⟨_, h2'⟩ | ⟨_, h2'⟩
          · exact hc (h2' ▸ h2)
          · exact hb (h2' ▸ h2)
      refine Relation.ReflTransGen.tail ih ⟨e, ?_, hend⟩
      simpa [knMaskOff, hnt] using he
  · exact knConn_mono (knMaskOff_le ends K ω)

lemma knCluster_eq_maskOff_of_clusterSet_eq {ends : E → V × V} {ω : E → Bool} {S K : Finset V}
    (hK : knClusterSet ends ω S = K) {x : V} (hx : x ∉ K) :
    knCluster ends ω x = knCluster ends (knMaskOff ends K ω) x := by
  ext y
  simp only [mem_knCluster]
  exact knConn_eq_maskOff_of_clusterSet_eq hK hx y

lemma knClusterSet_eq_maskOff_of_disjoint {ends : E → V × V} {ω : E → Bool} {S T K : Finset V}
    (hK : knClusterSet ends ω S = K) (hdisj : Disjoint T K) :
    knClusterSet ends ω T = knClusterSet ends (knMaskOff ends K ω) T := by
  ext y
  simp only [mem_knClusterSet, knConnSet]
  constructor
  · rintro ⟨t, ht, hyt⟩
    have htK : t ∉ K := Finset.disjoint_left.mp hdisj ht
    exact ⟨t, ht, knConn_symm ((knConn_eq_maskOff_of_clusterSet_eq hK htK y).mp (knConn_symm hyt))⟩
  · rintro ⟨t, ht, hyt⟩
    exact ⟨t, ht, knConn_mono (knMaskOff_le ends K ω) hyt⟩

lemma knClusterSet_maskOff_eq_dependsOn_touches (ends : E → V × V) (K A L : Finset V) :
    knDependsOn (knEdgeTouches ends L)
      (fun ω => open scoped Classical in
        if knClusterSet ends (knMaskOff ends K ω) A = L then (1 : ℝ) else 0) := by
  classical
  intro ω₁ ω₂ hEq
  dsimp only
  have hEq' : ∀ e, knEdgeTouches ends L e →
      knMaskOff ends K ω₁ e = knMaskOff ends K ω₂ e := by
    intro e he
    dsimp only [knMaskOff]
    by_cases hK : knEdgeTouches ends K e
    · rw [ite_eq_left hK, ite_eq_left hK]
    · rw [ite_eq_right hK, ite_eq_right hK, hEq e he]
  by_cases h1 : knClusterSet ends (knMaskOff ends K ω₁) A = L
  · rw [ite_eq_left h1, ite_eq_left ((knClusterSet_eq_iff_of_agree_touches hEq').mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt (knClusterSet_eq_iff_of_agree_touches hEq').mpr h1)]

lemma knCluster_maskOff_subset_maskOff_clusterSet (ends : E → V × V) (K A : Finset V)
    (b : V) (ω : E → Bool) (hb : b ∉ knClusterSet ends (knMaskOff ends K ω) A) :
    knCluster ends (knMaskOff ends K ω) b ⊆
      knCluster ends (knMaskOff ends (knClusterSet ends (knMaskOff ends K ω) A) ω) b := by
  classical
  intro y hy
  rw [mem_knCluster] at hy ⊢
  set L := knClusterSet ends (knMaskOff ends K ω) A
  have h1 := (knConn_eq_maskOff_of_clusterSet_eq (S := A) (K := L) rfl hb y).mp hy
  refine knConn_mono ?_ h1
  intro e he
  dsimp only [knMaskOff] at he ⊢
  by_cases hL : knEdgeTouches ends L e
  · rw [ite_eq_left hL] at he; simp at he
  · rw [ite_eq_right hL] at he ⊢
    by_cases hK : knEdgeTouches ends K e
    · rw [ite_eq_left hK] at he; simp at he
    · rw [ite_eq_right hK] at he; exact he

variable [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Aizenman's off method:** if `f` depends only on edges touching `K`, then
`𝔼_p[1_{C_S = K} · f · (X ∘ maskOff K)] = 𝔼_p[1_{C_S = K} · f] · 𝔼_{off K}[X]`. -/
theorem knExp_clusterSet_eq_mul_maskOff (ends : E → V × V) (p : E → ℝ) (S K : Finset V)
    (f X : (E → Bool) → ℝ) (hf : knDependsOn (knEdgeTouches ends K) f) :
    knExp p (fun ω =>
      (if knClusterSet ends ω S = K then f ω else 0) * X (knMaskOff ends K ω)) =
    knExp p (fun ω => if knClusterSet ends ω S = K then f ω else 0) *
      knOffExp ends p K X := by
  apply knExp_mul_of_disjoint_dep p (knEdgeTouches ends K)
  · intro ω₁ ω₂ hEq
    dsimp only
    by_cases h1 : knClusterSet ends ω₁ S = K
    · rw [ite_eq_left h1, ite_eq_left ((knClusterSet_eq_iff_of_agree_touches hEq).mp h1),
        hf ω₁ ω₂ hEq]
    · rw [ite_eq_right h1, ite_eq_right (mt (knClusterSet_eq_iff_of_agree_touches hEq).mpr h1)]
  · exact knMaskOff_dependsOn_not_touches ends K X

/-- Shared decomposition over `K = C_A(ω)` with `b ∉ K`. -/
lemma knExp_avoid_split_clusterSet (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (g : Finset V → (E → Bool) → ℝ) :
    knExp p (fun ω => open scoped Classical in
      if ¬ knConnSet ends ω b A then g (knClusterSet ends ω A) ω else 0) =
    ∑ K ∈ (Finset.univ : Finset (Finset V)).filter (fun K => b ∉ K),
      knExp p (fun ω => if knClusterSet ends ω A = K then g K ω else 0) := by
  classical
  rw [← knExp_sum]
  congr 1; funext ω
  by_cases hA : knConnSet ends ω b A
  · have hbK : b ∈ knClusterSet ends ω A := mem_knClusterSet.mpr hA
    rw [ite_eq_right (not_not.mpr hA)]
    symm
    refine Finset.sum_eq_zero fun K hK => ?_
    have hne : knClusterSet ends ω A ≠ K := fun h =>
      (Finset.mem_filter.mp hK).2 (h ▸ hbK)
    exact ite_eq_right hne
  · have hbK : b ∉ knClusterSet ends ω A := fun h => hA (mem_knClusterSet.mp h)
    rw [ite_eq_left hA, Finset.sum_eq_single (knClusterSet ends ω A)]
    · rw [ite_eq_left rfl]
    · intro K _ hKne; exact ite_eq_right (Ne.symm hKne)
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (knClusterSet ends ω A), hbK⟩) hnot

/-- Shared decomposition over `C = C_b(ω)` with `Disjoint C A`. -/
lemma knExp_avoid_split_cluster_b (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (g : Finset V → (E → Bool) → ℝ) :
    knExp p (fun ω => open scoped Classical in
      if ¬ knConnSet ends ω b A then g (knCluster ends ω b) ω else 0) =
    ∑ C ∈ (Finset.univ : Finset (Finset V)).filter (fun C => Disjoint C A),
      knExp p (fun ω => if knClusterSet ends ω {b} = C then g C ω else 0) := by
  classical
  rw [← knExp_sum]
  congr 1; funext ω
  by_cases hA : knConnSet ends ω b A
  · have hnd : ¬ Disjoint (knClusterSet ends ω {b}) A := by
      rw [Finset.not_disjoint_iff]
      rcases hA with ⟨a, ha, hba⟩
      exact ⟨a, by rw [knClusterSet_singleton, mem_knCluster]; exact hba, ha⟩
    rw [ite_eq_right (not_not.mpr hA)]
    symm
    refine Finset.sum_eq_zero fun C hC => ?_
    have hne : knClusterSet ends ω {b} ≠ C := fun h =>
      hnd (h ▸ (Finset.mem_filter.mp hC).2)
    exact ite_eq_right hne
  · have hdisj : Disjoint (knClusterSet ends ω {b}) A := by
      rw [Finset.disjoint_left]
      intro z hzC hzA
      rw [knClusterSet_singleton, mem_knCluster] at hzC
      exact hA ⟨z, hzA, hzC⟩
    rw [ite_eq_left hA, Finset.sum_eq_single (knClusterSet ends ω {b})]
    · rw [ite_eq_left rfl, knClusterSet_singleton]
    · intro C _ hCne; exact ite_eq_right (Ne.symm hCne)
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (knClusterSet ends ω {b}), hdisj⟩) hnot

end GraphClusters

/-! ## C. Operators `π_{A, ℬ}`, `κ_{b, A}`, and `κ_{a, b, A}` -/

section Operators

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- `ℙ_p(b ↮ A)`. -/
noncomputable def knProbAvoid (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V) : ℝ :=
  knProb p (fun ω => ¬ knConnSet ends ω b A)

/-- `ℙ_p(x ↔ b ∧ b ↮ A)`. -/
noncomputable def knProbConnAvoid (ends : E → V × V) (p : E → ℝ)
    (x b : V) (A : Finset V) : ℝ :=
  knProb p (fun ω => knConn ends ω x b ∧ ¬ knConnSet ends ω b A)

lemma knProbAvoid_pos (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hb : b ∉ A) :
    0 < knProbAvoid ends p b A := by
  refine knProb_pos_of_witness hp (ω₀ := fun _ => false) ?_
  rintro ⟨a, ha, hconn⟩
  rw [knConn_false_iff] at hconn
  exact hb (hconn ▸ ha)

/-- Conditional expectation `𝔼_p[X | b ↮ A]`. -/
noncomputable def knCondExp (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (X : (E → Bool) → ℝ) : ℝ :=
  (open scoped Classical in knExp p (fun ω => if ¬ knConnSet ends ω b A then X ω else 0)) /
    knProbAvoid ends p b A

/-- Conditional covariance `Cov_p(X, Y | b ↮ A)`. -/
noncomputable def knCondCov (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (X Y : (E → Bool) → ℝ) : ℝ :=
  knCondExp ends p b A (fun ω =>
    (X ω - knCondExp ends p b A X) * (Y ω - knCondExp ends p b A Y))

/-- Off-covariance `Cov_{off K}(X, Y)`. -/
noncomputable def knOffCov (ends : E → V × V) (p : E → ℝ) (K : Finset V)
    (X Y : (E → Bool) → ℝ) : ℝ :=
  knOffExp ends p K (fun ω => (X ω - knOffExp ends p K X) * (Y ω - knOffExp ends p K Y))

lemma knCondExp_const (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hb : b ∉ A) (c : ℝ) :
    knCondExp ends p b A (fun _ => c) = c := by
  classical
  have hpos : knProbAvoid ends p b A ≠ 0 := (knProbAvoid_pos ends hp hb).ne'
  unfold knCondExp
  have hnum : (knExp p fun ω => if ¬ knConnSet ends ω b A then c else 0) =
      c * knProbAvoid ends p b A := by
    rw [knProbAvoid, knProb_eq_knExp, ← knExp_smul]
    congr 1; funext ω; split_ifs <;> ring
  rw [hnum, mul_div_cancel_right₀ _ hpos]

lemma knCondExp_add (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (X Y : (E → Bool) → ℝ) :
    knCondExp ends p b A (fun ω => X ω + Y ω) =
      knCondExp ends p b A X + knCondExp ends p b A Y := by
  classical
  unfold knCondExp
  have heq : (fun ω => if ¬ knConnSet ends ω b A then X ω + Y ω else 0) =
      fun ω => (if ¬ knConnSet ends ω b A then X ω else 0) +
        (if ¬ knConnSet ends ω b A then Y ω else 0) := by
    funext ω; split_ifs <;> ring
  rw [heq, knExp_add, add_div]

lemma knCondExp_sub (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (X Y : (E → Bool) → ℝ) :
    knCondExp ends p b A (fun ω => X ω - Y ω) =
      knCondExp ends p b A X - knCondExp ends p b A Y := by
  classical
  unfold knCondExp
  have heq : (fun ω => if ¬ knConnSet ends ω b A then X ω - Y ω else 0) =
      fun ω => (if ¬ knConnSet ends ω b A then X ω else 0) -
        (if ¬ knConnSet ends ω b A then Y ω else 0) := by
    funext ω; split_ifs <;> ring
  rw [heq, knExp_sub, sub_div]

lemma knCondExp_smul (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (c : ℝ) (X : (E → Bool) → ℝ) :
    knCondExp ends p b A (fun ω => c * X ω) = c * knCondExp ends p b A X := by
  classical
  unfold knCondExp
  have heq : (fun ω => if ¬ knConnSet ends ω b A then c * X ω else 0) =
      fun ω => c * (if ¬ knConnSet ends ω b A then X ω else 0) := by
    funext ω; split_ifs <;> ring
  rw [heq, knExp_smul, mul_div_assoc]

lemma knCondCov_eq_centered_right (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hb : b ∉ A) (X Y : (E → Bool) → ℝ) :
    knCondCov ends p b A X Y =
      knCondExp ends p b A (fun ω => X ω * (Y ω - knCondExp ends p b A Y)) := by
  unfold knCondCov
  have hsplit : (fun ω => (X ω - knCondExp ends p b A X) * (Y ω - knCondExp ends p b A Y)) =
      fun ω => X ω * (Y ω - knCondExp ends p b A Y) -
        knCondExp ends p b A X * (Y ω - knCondExp ends p b A Y) := by
    funext ω; ring
  rw [hsplit, knCondExp_sub, knCondExp_smul, knCondExp_sub, knCondExp_const ends hp hb]
  ring

lemma knCondCov_eq_centered_left (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hb : b ∉ A) (X Y : (E → Bool) → ℝ) :
    knCondCov ends p b A X Y =
      knCondExp ends p b A (fun ω => (X ω - knCondExp ends p b A X) * Y ω) := by
  unfold knCondCov
  have hsplit : (fun ω => (X ω - knCondExp ends p b A X) * (Y ω - knCondExp ends p b A Y)) =
      fun ω => (X ω - knCondExp ends p b A X) * Y ω -
        knCondExp ends p b A Y * (X ω - knCondExp ends p b A X) := by
    funext ω; ring
  rw [hsplit, knCondExp_sub, knCondExp_smul, knCondExp_sub, knCondExp_const ends hp hb]
  ring

lemma knCondCov_eq_mul_sub (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hb : b ∉ A) (X Y : (E → Bool) → ℝ) :
    knCondCov ends p b A X Y =
      knCondExp ends p b A (fun ω => X ω * Y ω) -
        knCondExp ends p b A X * knCondExp ends p b A Y := by
  rw [knCondCov_eq_centered_right ends hp hb]
  have h : (fun ω => X ω * (Y ω - knCondExp ends p b A Y)) =
      fun ω => X ω * Y ω - knCondExp ends p b A Y * X ω := by
    funext ω; ring
  rw [h, knCondExp_sub, knCondExp_smul]
  ring

lemma knOffCov_eq_mul_sub (ends : E → V × V) (p : E → ℝ) (K : Finset V)
    (X Y : (E → Bool) → ℝ) :
    knOffCov ends p K X Y =
      knOffExp ends p K (fun ω => X ω * Y ω) - knOffExp ends p K X * knOffExp ends p K Y := by
  unfold knOffCov knOffExp
  set mX := knExp p (fun ω => X (knMaskOff ends K ω))
  set mY := knExp p (fun ω => Y (knMaskOff ends K ω))
  have h : (fun ω => (X (knMaskOff ends K ω) - mX) * (Y (knMaskOff ends K ω) - mY)) =
      fun ω => (X (knMaskOff ends K ω) * Y (knMaskOff ends K ω) -
        mX * Y (knMaskOff ends K ω)) - (mY * X (knMaskOff ends K ω) - mX * mY) := by
    funext ω; ring
  rw [h, knExp_sub, knExp_sub, knExp_sub, knExp_smul, knExp_smul, knExp_const]
  ring

lemma knOffCov_eq_centered_left (ends : E → V × V) (p : E → ℝ) (K : Finset V)
    (X Y : (E → Bool) → ℝ) :
    knOffCov ends p K X Y =
      knOffExp ends p K (fun ω => (X ω - knOffExp ends p K X) * Y ω) := by
  rw [knOffCov_eq_mul_sub]
  unfold knOffExp
  have h : (fun ω => (X (knMaskOff ends K ω) - knExp p (fun ω' => X (knMaskOff ends K ω'))) *
      Y (knMaskOff ends K ω)) =
      fun ω => X (knMaskOff ends K ω) * Y (knMaskOff ends K ω) -
        knExp p (fun ω' => X (knMaskOff ends K ω')) * Y (knMaskOff ends K ω) := by
    funext ω; ring
  rw [h, knExp_sub, knExp_smul]

/-- Single vertex-removal projection `π_{A, b} f (x) = f(x) - f(b) ℙ(x ↔ b | b ↮ A)`. -/
noncomputable def knPiStep (ends : E → V × V) (p : E → ℝ) (A : Finset V) (b : V)
    (f : V → ℝ) (x : V) : ℝ :=
  f x - f b * (knProbConnAvoid ends p x b A / knProbAvoid ends p b A)

lemma knPiStep_add (ends : E → V × V) (p : E → ℝ) (A : Finset V) (b : V) (f g : V → ℝ) :
    knPiStep ends p A b (fun x => f x + g x) =
      fun x => knPiStep ends p A b f x + knPiStep ends p A b g x := by
  funext x; unfold knPiStep; ring

lemma knPiStep_sub (ends : E → V × V) (p : E → ℝ) (A : Finset V) (b : V) (f g : V → ℝ) :
    knPiStep ends p A b (fun x => f x - g x) =
      fun x => knPiStep ends p A b f x - knPiStep ends p A b g x := by
  funext x; unfold knPiStep; ring

lemma knPiStep_smul (ends : E → V × V) (p : E → ℝ) (A : Finset V) (b : V) (c : ℝ) (f : V → ℝ) :
    knPiStep ends p A b (fun x => c * f x) = fun x => c * knPiStep ends p A b f x := by
  funext x; unfold knPiStep; ring

lemma knPiStep_sum {ι : Type*} (ends : E → V × V) (p : E → ℝ) (A : Finset V) (b : V)
    (I : Finset ι) (f : ι → V → ℝ) :
    knPiStep ends p A b (fun x => ∑ i ∈ I, f i x) =
      fun x => ∑ i ∈ I, knPiStep ends p A b (f i) x := by
  funext x
  unfold knPiStep
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]

/-- Iterated vertex-removal projection `π_{A, ℬ}` along a list `ℬ`. -/
noncomputable def knPiList [DecidableEq V] (ends : E → V × V) (p : E → ℝ) :
    Finset V → List V → (V → ℝ) → (V → ℝ)
  | _, [], f => f
  | A, b :: bs, f => knPiList ends p (insert b A) bs (knPiStep ends p A b f)

lemma knPiList_add [DecidableEq V] (ends : E → V × V) (p : E → ℝ) (A : Finset V) (bs : List V)
    (f g : V → ℝ) :
    knPiList ends p A bs (fun x => f x + g x) =
      fun x => knPiList ends p A bs f x + knPiList ends p A bs g x := by
  induction bs generalizing A f g with
  | nil => rfl
  | cons b bs ih => simp only [knPiList, knPiStep_add]; exact ih (insert b A) _ _

lemma knPiList_sub [DecidableEq V] (ends : E → V × V) (p : E → ℝ) (A : Finset V) (bs : List V)
    (f g : V → ℝ) :
    knPiList ends p A bs (fun x => f x - g x) =
      fun x => knPiList ends p A bs f x - knPiList ends p A bs g x := by
  induction bs generalizing A f g with
  | nil => rfl
  | cons b bs ih => simp only [knPiList, knPiStep_sub]; exact ih (insert b A) _ _

lemma knPiList_smul [DecidableEq V] (ends : E → V × V) (p : E → ℝ) (A : Finset V) (bs : List V)
    (c : ℝ) (f : V → ℝ) :
    knPiList ends p A bs (fun x => c * f x) = fun x => c * knPiList ends p A bs f x := by
  induction bs generalizing A f with
  | nil => rfl
  | cons b bs ih => simp only [knPiList, knPiStep_smul]; exact ih (insert b A) _

lemma knPiList_sum [DecidableEq V] {ι : Type*} (ends : E → V × V) (p : E → ℝ) (A : Finset V)
    (bs : List V) (I : Finset ι) (f : ι → V → ℝ) :
    knPiList ends p A bs (fun x => ∑ i ∈ I, f i x) =
      fun x => ∑ i ∈ I, knPiList ends p A bs (f i) x := by
  induction bs generalizing A f with
  | nil => rfl
  | cons b bs ih => simp only [knPiList, knPiStep_sum]; exact ih (insert b A) _

lemma knPiList_congr_on [DecidableEq V] (ends : E → V × V) (p : E → ℝ) (A : Finset V) (bs : List V)
    (f g : V → ℝ) (x : V) (hfg : ∀ y, y = x ∨ y ∈ bs → f y = g y) :
    knPiList ends p A bs f x = knPiList ends p A bs g x := by
  induction bs generalizing A f g with
  | nil => exact hfg x (Or.inl rfl)
  | cons b bs ih =>
    simp only [knPiList]
    apply ih (insert b A)
    intro y hy
    unfold knPiStep
    have hy' : y = x ∨ y ∈ b :: bs := hy.elim (fun h => Or.inl h)
      (fun h => Or.inr (List.mem_cons_of_mem b h))
    rw [hfg y hy', hfg b (Or.inr List.mem_cons_self)]

/-- A cluster functional `F : Finset V → ℝ` is monotone if `C₁ ⊆ C₂ → F C₁ ≤ F C₂`. -/
def knClusterMono (F : Finset V → ℝ) : Prop :=
  ∀ C₁ C₂ : Finset V, C₁ ⊆ C₂ → F C₁ ≤ F C₂

variable [Fintype V]

/-- `[κ_{b, A} F](x) = Cov(F(C_b), 1_{x ↔ b} | b ↮ A)`. -/
noncomputable def knKappa (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (F : Finset V → ℝ) (x : V) : ℝ :=
  open scoped Classical in
  knCondCov ends p b A (fun ω => F (knCluster ends ω b))
    (fun ω => if knConn ends ω x b then 1 else 0)

/-- `[κ_{a, b, A} F](x) = Cov(F(C_a), 1_{x ↔ b} | b ↮ A)`. -/
noncomputable def knKappaCross (ends : E → V × V) (p : E → ℝ) (a b : V) (A : Finset V)
    (F : Finset V → ℝ) (x : V) : ℝ :=
  open scoped Classical in
  knCondCov ends p b A (fun ω => F (knCluster ends ω a))
    (fun ω => if knConn ends ω x b then 1 else 0)

lemma knKappa_eq_sub (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hb : b ∉ A) (F : Finset V → ℝ) (x : V) :
    knKappa ends p b A F x =
      knCondExp ends p b A
        (fun ω => (F (knCluster ends ω b) -
            knCondExp ends p b A (fun ω' => F (knCluster ends ω' b))) *
          (open scoped Classical in if knConn ends ω x b then 1 else 0)) :=
  knCondCov_eq_centered_left ends hp hb _ _

/-- `knKappaCross` reduces to `knKappa` via Aizenman's off method (used for Corollary 4). -/
lemma knKappaCross_eq_knKappa_off (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1) {a b : V} {A : Finset V}
    (ha : a ∈ A) (hb : b ∉ A) (F : Finset V → ℝ) (x : V) :
    knKappaCross ends p a b A F x =
      knKappa ends p b A (fun C => knOffExp ends p C (fun ω => F (knCluster ends ω a))) x := by
  classical
  unfold knKappaCross knKappa
  rw [knCondCov_eq_centered_right ends hp hb, knCondCov_eq_centered_right ends hp hb]
  set q := knCondExp ends p b A (fun ω => if knConn ends ω x b then 1 else 0)
  unfold knCondExp
  congr 1
  have hrew : ∀ (Y : (E → Bool) → ℝ),
      knExp p (fun ω => if ¬ knConnSet ends ω b A then
          Y ω * ((if knConn ends ω x b then 1 else 0) - q) else 0) =
      ∑ C ∈ (Finset.univ : Finset (Finset V)).filter (fun C => Disjoint C A),
        knExp p (fun ω =>
          (if knClusterSet ends ω {b} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
            Y ω) := by
    intro Y
    have h1 := knExp_avoid_split_cluster_b ends p b A
      (fun C ω => ((if x ∈ C then (1 : ℝ) else 0) - q) * Y ω)
    have hL :
        knExp p (fun ω => if ¬ knConnSet ends ω b A then
            Y ω * ((if knConn ends ω x b then 1 else 0) - q) else 0) =
        knExp p (fun ω => if ¬ knConnSet ends ω b A then
            ((if x ∈ knCluster ends ω b then (1 : ℝ) else 0) - q) * Y ω else 0) := by
      congr 1; funext ω
      have hxb : knConn ends ω x b ↔ x ∈ knCluster ends ω b := by
        rw [mem_knCluster]; exact ⟨knConn_symm, knConn_symm⟩
      by_cases hA : ¬ knConnSet ends ω b A
      · rw [ite_eq_left hA, ite_eq_left hA]
        by_cases h : knConn ends ω x b
        · rw [ite_eq_left h, ite_eq_left (hxb.mp h)]; ring
        · rw [ite_eq_right h, ite_eq_right (mt hxb.mpr h)]; ring
      · rw [ite_eq_right hA, ite_eq_right hA]
    rw [hL, h1]
    refine Finset.sum_congr rfl fun C _ => ?_
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω {b} = C
    · rw [ite_eq_left hEq, ite_eq_left hEq]
    · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
  dsimp only
  rw [hrew (fun ω => F (knCluster ends ω a)),
    hrew (fun ω => knOffExp ends p (knCluster ends ω b) (fun ω' => F (knCluster ends ω' a)))]
  refine Finset.sum_congr rfl fun C hC => ?_
  have haC : a ∉ C := Finset.disjoint_right.mp (Finset.mem_filter.mp hC).2 ha
  have hL :
      knExp p (fun ω =>
        (if knClusterSet ends ω {b} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
          F (knCluster ends ω a)) =
      knExp p (fun ω =>
        (if knClusterSet ends ω {b} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
          F (knCluster ends (knMaskOff ends C ω) a)) := by
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω {b} = C
    · rw [ite_eq_left hEq, knCluster_eq_maskOff_of_clusterSet_eq hEq haC]
    · rw [ite_eq_right hEq, zero_mul, zero_mul]
  have hR :
      knExp p (fun ω =>
        (if knClusterSet ends ω {b} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
          knOffExp ends p (knCluster ends ω b) (fun ω' => F (knCluster ends ω' a))) =
      knExp p (fun ω =>
        if knClusterSet ends ω {b} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
        knOffExp ends p C (fun ω' => F (knCluster ends ω' a)) := by
    rw [← knExp_mul_const]
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω {b} = C
    · have hCb : knCluster ends ω b = C := by rwa [knClusterSet_singleton] at hEq
      rw [ite_eq_left hEq, hCb]
    · rw [ite_eq_right hEq, zero_mul, zero_mul]
  rw [hL, hR]
  exact knExp_clusterSet_eq_mul_maskOff ends p {b} C
    (fun _ => (if x ∈ C then (1 : ℝ) else 0) - q)
    (fun ω => F (knCluster ends ω a))
    (fun _ _ _ => rfl)

end Operators

/-! ## D. Inductive proof of Theorem 3 (Blanc-Renaudie Section 3) -/

section Theorem3Proof

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Fluctuation `Θ(ω) = 1_{b ↮ A} · (F(C_b(ω)) - 𝔼_{off C_A(ω)}[F(C_b)])` (Lemma 6). -/
noncomputable def knTheta (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (F : Finset V → ℝ) (ω : E → Bool) : ℝ :=
  open scoped Classical in
  if ¬ knConnSet ends ω b A then
    F (knCluster ends ω b) -
      knOffExp ends p (knClusterSet ends ω A) (fun ω' => F (knCluster ends ω' b))
  else 0

/-- `𝒮_B(x) = 𝔼_p[Θ · 1_{x ↔ B}]` (generalizing `𝒮_0, 𝒮_1, …, 𝒮_k`). -/
noncomputable def knSFunc (ends : E → V × V) (p : E → ℝ) (b : V) (A B : Finset V)
    (F : Finset V → ℝ) (x : V) : ℝ :=
  open scoped Classical in
  knExp p (fun ω => knTheta ends p b A F ω * (if knConnSet ends ω x B then 1 else 0))

/-- `Φ(K) = -𝔼_{off K}[Θ]`. -/
noncomputable def knPhi (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (F : Finset V → ℝ) (K : Finset V) : ℝ :=
  -knOffExp ends p K (knTheta ends p b A F)

/-- **Lemma 7 (orthogonality of `Θ` to any function determined inside `C_A`):**
if for every `K` with `b ∉ K`, `g` agrees on `{C_A = K}` with a function depending only on
edges touching `K`, then `𝔼_p[Θ · g] = 0`. -/
lemma kn_lemma7_orth (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (F : Finset V → ℝ) (g : (E → Bool) → ℝ)
    (hg : ∀ K : Finset V, b ∉ K →
      ∀ ω₁ ω₂ : E → Bool, knClusterSet ends ω₁ A = K → knClusterSet ends ω₂ A = K →
        (∀ e, knEdgeTouches ends K e → ω₁ e = ω₂ e) → g ω₁ = g ω₂) :
    knExp p (fun ω => knTheta ends p b A F ω * g ω) = 0 := by
  classical
  have hrew : knExp p (fun ω => knTheta ends p b A F ω * g ω) =
      knExp p (fun ω => if ¬ knConnSet ends ω b A then
        g ω * (F (knCluster ends ω b) -
          knOffExp ends p (knClusterSet ends ω A) (fun ω' => F (knCluster ends ω' b))) else 0) := by
    congr 1; funext ω; unfold knTheta; split_ifs <;> ring
  rw [hrew, knExp_avoid_split_clusterSet ends p b A
    (fun K ω => g ω * (F (knCluster ends ω b) -
      knOffExp ends p K (fun ω' => F (knCluster ends ω' b))))]
  refine Finset.sum_eq_zero fun K hK => ?_
  have hbK : b ∉ K := (Finset.mem_filter.mp hK).2
  have hmask :
      knExp p (fun ω => if knClusterSet ends ω A = K then
          g ω * (F (knCluster ends ω b) -
            knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) else 0) =
      knExp p (fun ω => (if knClusterSet ends ω A = K then g ω else 0) *
          (F (knCluster ends (knMaskOff ends K ω) b) -
            knOffExp ends p K (fun ω' => F (knCluster ends ω' b)))) := by
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω A = K
    · rw [ite_eq_left hEq, ite_eq_left hEq, knCluster_eq_maskOff_of_clusterSet_eq hEq hbK]
    · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
  have hdep : knDependsOn (knEdgeTouches ends K)
      (fun ω => if knClusterSet ends ω A = K then g ω else 0) := by
    intro ω₁ ω₂ hEq
    dsimp only
    by_cases h1 : knClusterSet ends ω₁ A = K
    · have h2 : knClusterSet ends ω₂ A = K := (knClusterSet_eq_iff_of_agree_touches hEq).mp h1
      rw [ite_eq_left h1, ite_eq_left h2, hg K hbK ω₁ ω₂ h1 h2 hEq]
    · have h2 : knClusterSet ends ω₂ A ≠ K := fun h =>
        h1 ((knClusterSet_eq_iff_of_agree_touches hEq).mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
  rw [hmask, knExp_mul_of_disjoint_dep p (knEdgeTouches ends K) _ _ hdep
    (knMaskOff_dependsOn_not_touches ends K
      (fun ω' => F (knCluster ends ω' b) -
        knOffExp ends p K (fun ω'' => F (knCluster ends ω'' b))))]
  have hzero : knExp p (fun ω =>
      F (knCluster ends (knMaskOff ends K ω) b) -
        knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) = 0 := by
    rw [knExp_sub, knExp_const]; exact sub_self _
  rw [hzero, mul_zero]

lemma kn_lemma7_const (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (F : Finset V → ℝ) (c : ℝ) :
    knExp p (fun ω => knTheta ends p b A F ω * c) = 0 :=
  kn_lemma7_orth ends p b A F (fun _ => c) (fun _ _ _ _ _ _ _ => rfl)

/-- **Positivity of `𝒮_B(x)`** when `F` is monotone: `0 ≤ 𝔼_p[Θ · 1_{x ↔ B}]`. -/
lemma kn_SFunc_nonneg (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (b : V) (A B : Finset V) (F : Finset V → ℝ) (hF : knClusterMono F) (x : V) :
    0 ≤ knSFunc ends p b A B F x := by
  classical
  have hrew : knSFunc ends p b A B F x =
      knExp p (fun ω => if ¬ knConnSet ends ω b A then
        (F (knCluster ends ω b) -
          knOffExp ends p (knClusterSet ends ω A) (fun ω' => F (knCluster ends ω' b))) *
          (if knConnSet ends ω x B then 1 else 0) else 0) := by
    unfold knSFunc knTheta; congr 1; funext ω; split_ifs <;> ring
  rw [hrew, knExp_avoid_split_clusterSet ends p b A
    (g := fun K ω => (F (knCluster ends ω b) -
        knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
      (if knConnSet ends ω x B then 1 else 0))]
  refine Finset.sum_nonneg fun K hK => ?_
  have hbK : b ∉ K := (Finset.mem_filter.mp hK).2
  by_cases hxK : x ∈ K
  · have hmask :
        knExp p (fun ω => if knClusterSet ends ω A = K then
            (F (knCluster ends ω b) - knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
              (if knConnSet ends ω x B then 1 else 0) else 0) =
        knExp p (fun ω =>
            (if knClusterSet ends ω A = K then
              (if knConnSet ends ω x B then (1 : ℝ) else 0) else 0) *
            (F (knCluster ends (knMaskOff ends K ω) b) -
              knOffExp ends p K (fun ω' => F (knCluster ends ω' b)))) := by
      congr 1; funext ω
      by_cases hEq : knClusterSet ends ω A = K
      · rw [ite_eq_left hEq, ite_eq_left hEq, knCluster_eq_maskOff_of_clusterSet_eq hEq hbK]; ring
      · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
    have hdep : knDependsOn (knEdgeTouches ends K)
        (fun ω => if knClusterSet ends ω A = K then
          (if knConnSet ends ω x B then (1 : ℝ) else 0) else 0) := by
      intro ω₁ ω₂ hEq
      dsimp only
      by_cases h1 : knClusterSet ends ω₁ A = K
      · have h2 : knClusterSet ends ω₂ A = K := (knClusterSet_eq_iff_of_agree_touches hEq).mp h1
        rw [ite_eq_left h1, ite_eq_left h2]
        have hclosed : ∀ ω, knClusterSet ends ω A = K →
            ∀ u ∈ K, ∀ v, knAdj ends ω u v → v ∈ K := by
          intro ω hω u hu v huv
          rw [← hω, mem_knClusterSet] at hu ⊢
          rcases hu with ⟨a, ha, hua⟩
          exact ⟨a, ha, knConn_trans (knConn_symm (Relation.ReflTransGen.single huv)) hua⟩
        have hiff : knConnSet ends ω₁ x B ↔ knConnSet ends ω₂ x B := by
          constructor <;> rintro ⟨y, hyB, hxy⟩
          · exact ⟨y, hyB, (knConn_within_agree hEq hxy (hclosed ω₁ h1) hxK).1⟩
          · exact ⟨y, hyB, (knConn_within_agree (fun e he => (hEq e he).symm)
              hxy (hclosed ω₂ h2) hxK).1⟩
        by_cases hB : knConnSet ends ω₁ x B
        · rw [ite_eq_left hB, ite_eq_left (hiff.mp hB)]
        · rw [ite_eq_right hB, ite_eq_right (mt hiff.mpr hB)]
      · have h2 : knClusterSet ends ω₂ A ≠ K := fun h =>
          h1 ((knClusterSet_eq_iff_of_agree_touches hEq).mpr h)
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hmask, knExp_mul_of_disjoint_dep p (knEdgeTouches ends K) _ _ hdep
      (knMaskOff_dependsOn_not_touches ends K
        (fun ω' => F (knCluster ends ω' b) -
          knOffExp ends p K (fun ω'' => F (knCluster ends ω'' b))))]
    have hzero : knExp p (fun ω =>
        F (knCluster ends (knMaskOff ends K ω) b) -
          knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) = 0 := by
      rw [knExp_sub, knExp_const]; exact sub_self _
    rw [hzero, mul_zero]
  · have hmask :
        knExp p (fun ω => if knClusterSet ends ω A = K then
            (F (knCluster ends ω b) - knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
              (if knConnSet ends ω x B then 1 else 0) else 0) =
        knExp p (fun ω =>
            (if knClusterSet ends ω A = K then (1 : ℝ) else 0) *
            ((F (knCluster ends (knMaskOff ends K ω) b) -
              knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
              (if knConnSet ends (knMaskOff ends K ω) x B then 1 else 0))) := by
      congr 1; funext ω
      by_cases hEq : knClusterSet ends ω A = K
      · rw [ite_eq_left hEq, ite_eq_left hEq, one_mul,
          knCluster_eq_maskOff_of_clusterSet_eq hEq hbK]
        have hiff : knConnSet ends ω x B ↔ knConnSet ends (knMaskOff ends K ω) x B :=
          exists_congr fun y => and_congr_right fun _ =>
            knConn_eq_maskOff_of_clusterSet_eq hEq hxK y
        by_cases hB : knConnSet ends ω x B
        · rw [ite_eq_left hB, ite_eq_left (hiff.mp hB)]
        · rw [ite_eq_right hB, ite_eq_right (mt hiff.mpr hB)]
      · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
    rw [hmask, knExp_clusterSet_eq_mul_maskOff ends p A K (fun _ => 1)
      (fun ω' => (F (knCluster ends ω' b) -
          knOffExp ends p K (fun ω'' => F (knCluster ends ω'' b))) *
        (if knConnSet ends ω' x B then 1 else 0)) (fun _ _ _ => rfl)]
    rw [← knOffCov_eq_centered_left, knOffCov_eq_mul_sub]
    refine mul_nonneg (knExp_nonneg hp fun ω => by split_ifs <;> norm_num) (sub_nonneg.mpr ?_)
    exact knHarris_off_cov_nonneg ends hp K
      (fun ω => F (knCluster ends ω b))
      (fun ω => if knConnSet ends ω x B then 1 else 0)
      (fun _ _ h => hF _ _ (knCluster_mono h b))
      (fun ω₁ ω₂ h => by
        by_cases hc : knConnSet ends ω₁ x B
        · rw [ite_eq_left hc, ite_eq_left (knConnSet_mono h hc)]
        · rw [ite_eq_right hc]; split_ifs <;> norm_num)

/-- **Lemma 8 (single projection step on `𝒮_B`):**
for `b ∈ B`, `b' ∉ A ∪ B`,
`(π_{A ∪ B, b'} 𝒮_B)(x) = 𝒮_{insert b' B}(x) + ℙ(b' ↮ A ∪ B) · (κ_{b', A ∪ B} Φ)(x)`. -/
lemma kn_lemma8_step [DecidableEq V] (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b b' : V} {A B : Finset V} (hbB : b ∈ B) (hb' : b' ∉ A ∪ B)
    (F : Finset V → ℝ) (x : V) :
    knPiStep ends p (A ∪ B) b' (knSFunc ends p b A B F) x =
      knSFunc ends p b A (insert b' B) F x +
        knProbAvoid ends p b' (A ∪ B) * knKappa ends p b' (A ∪ B) (knPhi ends p b A F) x := by
  classical
  set q := knProbConnAvoid ends p x b' (A ∪ B) / knProbAvoid ends p b' (A ∪ B)
  -- Step 1: Eq. (2) algebraic identity
  have hpoint : ∀ ω : E → Bool,
      ((if knConnSet ends ω x B then (1 : ℝ) else 0) -
          (if knConnSet ends ω b' B then 1 else 0) * q) =
        (if knConnSet ends ω x (insert b' B) then 1 else 0) - q -
          (if ¬ knConnSet ends ω b' B then 1 else 0) *
            ((if knConn ends ω x b' then 1 else 0) - q) := by
    intro ω
    by_cases h1 : knConnSet ends ω b' B
    · have hiff : knConnSet ends ω x (insert b' B) ↔ knConnSet ends ω x B := by
        constructor
        · rintro ⟨y, hy, hxy⟩
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · rcases h1 with ⟨z, hzB, hb'z⟩
            exact ⟨z, hzB, knConn_trans hxy hb'z⟩
          · exact ⟨y, hyB, hxy⟩
        · rintro ⟨y, hyB, hxy⟩; exact ⟨y, Finset.mem_insert_of_mem hyB, hxy⟩
      by_cases hxB : knConnSet ends ω x B
      · rw [ite_eq_left hxB, ite_eq_left h1, ite_eq_left (hiff.mpr hxB),
          ite_eq_right (not_not.mpr h1)]; ring
      · rw [ite_eq_right hxB, ite_eq_left h1, ite_eq_right (mt hiff.mp hxB),
          ite_eq_right (not_not.mpr h1)]; ring
    · have hdisj : ¬ (knConnSet ends ω x B ∧ knConn ends ω x b') := by
        rintro ⟨⟨z, hzB, hxz⟩, hxb'⟩
        exact h1 ⟨z, hzB, knConn_trans (knConn_symm hxb') hxz⟩
      have hiff : knConnSet ends ω x (insert b' B) ↔
          knConnSet ends ω x B ∨ knConn ends ω x b' := by
        simp only [knConnSet, Finset.mem_insert]
        constructor
        · rintro ⟨y, rfl | hyB, hxy⟩
          · exact Or.inr hxy
          · exact Or.inl ⟨y, hyB, hxy⟩
        · rintro (⟨y, hyB, hxy⟩ | hxb')
          · exact ⟨y, Or.inr hyB, hxy⟩
          · exact ⟨b', Or.inl rfl, hxb'⟩
      by_cases hxB : knConnSet ends ω x B
      · have hxb' : ¬ knConn ends ω x b' := fun h => hdisj ⟨hxB, h⟩
        rw [ite_eq_left hxB, ite_eq_right h1, ite_eq_left (hiff.mpr (Or.inl hxB)),
          ite_eq_left h1, ite_eq_right hxb']; ring
      · by_cases hxb' : knConn ends ω x b'
        · rw [ite_eq_right hxB, ite_eq_right h1, ite_eq_left (hiff.mpr (Or.inr hxb')),
            ite_eq_left h1, ite_eq_left hxb']; ring
        · rw [ite_eq_right hxB, ite_eq_right h1, ite_eq_right (by tauto),
            ite_eq_left h1, ite_eq_right hxb']; ring
  have hLHS : knPiStep ends p (A ∪ B) b' (knSFunc ends p b A B F) x =
      knSFunc ends p b A (insert b' B) F x -
        knExp p (fun ω => knTheta ends p b A F ω *
          ((if ¬ knConnSet ends ω b' B then 1 else 0) *
            ((if knConn ends ω x b' then 1 else 0) - q))) := by
    unfold knPiStep knSFunc
    rw [← knExp_mul_const, ← knExp_sub]
    have heq : (fun ω => knTheta ends p b A F ω * (if knConnSet ends ω x B then 1 else 0) -
          knTheta ends p b A F ω * (if knConnSet ends ω b' B then 1 else 0) * q) =
        fun ω =>
          (knTheta ends p b A F ω * (if knConnSet ends ω x (insert b' B) then 1 else 0) -
            knTheta ends p b A F ω * q) -
          knTheta ends p b A F ω *
            ((if ¬ knConnSet ends ω b' B then 1 else 0) *
              ((if knConn ends ω x b' then 1 else 0) - q)) := by
      funext ω
      have hp' := congrArg (knTheta ends p b A F ω * ·) (hpoint ω)
      linarith
    rw [heq, knExp_sub, knExp_sub, kn_lemma7_const, sub_zero]
  rw [hLHS]
  -- Step 2: drop the `b' ↔ A` contribution using Lemma 7
  have hdrop :
      knExp p (fun ω => knTheta ends p b A F ω *
        ((if ¬ knConnSet ends ω b' B then 1 else 0) *
          ((if knConn ends ω x b' then 1 else 0) - q))) =
      knExp p (fun ω => knTheta ends p b A F ω *
        ((if ¬ knConnSet ends ω b' (A ∪ B) then 1 else 0) *
          ((if knConn ends ω x b' then 1 else 0) - q))) := by
    suffices h0 : knExp p (fun ω => knTheta ends p b A F ω *
        ((if knConnSet ends ω b' A ∧ ¬ knConnSet ends ω b' B then (1 : ℝ) else 0) *
          ((if knConn ends ω x b' then 1 else 0) - q))) = 0 by
      have hdiff :
          knExp p (fun ω => knTheta ends p b A F ω *
              ((if ¬ knConnSet ends ω b' B then 1 else 0) *
                ((if knConn ends ω x b' then 1 else 0) - q))) -
            knExp p (fun ω => knTheta ends p b A F ω *
              ((if ¬ knConnSet ends ω b' (A ∪ B) then 1 else 0) *
                ((if knConn ends ω x b' then 1 else 0) - q))) = 0 := by
        rw [← knExp_sub]
        refine Eq.trans ?_ h0
        congr 1; funext ω
        have hunion : knConnSet ends ω b' (A ∪ B) ↔
            knConnSet ends ω b' A ∨ knConnSet ends ω b' B := by
          simp [knConnSet, Finset.mem_union, or_and_right, exists_or]
        rw [hunion]
        by_cases h1 : knConnSet ends ω b' A <;> by_cases h2 : knConnSet ends ω b' B <;>
          simp only [h1, h2, not_true_eq_false, not_false_eq_true, true_and, false_and,
            true_or, or_true, false_or, ite_true, ite_false] <;> ring
      linarith
    apply kn_lemma7_orth
    intro K _ ω₁ ω₂ h1 h2 hEq
    have hclosed : ∀ ω, knClusterSet ends ω A = K →
        ∀ u ∈ K, ∀ v, knAdj ends ω u v → v ∈ K := by
      intro ω hω u hu v huv
      rw [← hω, mem_knClusterSet] at hu ⊢
      rcases hu with ⟨a, ha, hua⟩
      exact ⟨a, ha, knConn_trans (knConn_symm (Relation.ReflTransGen.single huv)) hua⟩
    by_cases hb'K : b' ∈ K
    · have hb'A1 : knConnSet ends ω₁ b' A := mem_knClusterSet.mp (h1.symm ▸ hb'K)
      have hb'A2 : knConnSet ends ω₂ b' A := mem_knClusterSet.mp (h2.symm ▸ hb'K)
      have hBiff : knConnSet ends ω₁ b' B ↔ knConnSet ends ω₂ b' B := by
        constructor <;> rintro ⟨y, hyB, hby⟩
        · exact ⟨y, hyB, (knConn_within_agree hEq hby (hclosed ω₁ h1) hb'K).1⟩
        · exact ⟨y, hyB, (knConn_within_agree (fun e he => (hEq e he).symm)
            hby (hclosed ω₂ h2) hb'K).1⟩
      have hxiff : knConn ends ω₁ x b' ↔ knConn ends ω₂ x b' := by
        constructor <;> intro hxb'
        · exact knConn_symm (knConn_within_agree hEq (knConn_symm hxb') (hclosed ω₁ h1) hb'K).1
        · exact knConn_symm (knConn_within_agree (fun e he => (hEq e he).symm)
            (knConn_symm hxb') (hclosed ω₂ h2) hb'K).1
      have h12 : (knConnSet ends ω₁ b' A ∧ ¬ knConnSet ends ω₁ b' B) ↔
          (knConnSet ends ω₂ b' A ∧ ¬ knConnSet ends ω₂ b' B) := by tauto
      by_cases hc1 : knConnSet ends ω₁ b' A ∧ ¬ knConnSet ends ω₁ b' B
      · rw [ite_eq_left hc1, ite_eq_left (h12.mp hc1)]
        by_cases hx1 : knConn ends ω₁ x b'
        · rw [ite_eq_left hx1, ite_eq_left (hxiff.mp hx1)]
        · rw [ite_eq_right hx1, ite_eq_right (mt hxiff.mpr hx1)]
      · rw [ite_eq_right hc1, ite_eq_right (mt h12.mpr hc1), zero_mul, zero_mul]
    · have hb'A1 : ¬ knConnSet ends ω₁ b' A := fun h => hb'K (h1 ▸ mem_knClusterSet.mpr h)
      have hb'A2 : ¬ knConnSet ends ω₂ b' A := fun h => hb'K (h2 ▸ mem_knClusterSet.mpr h)
      have hna1 : ¬ (knConnSet ends ω₁ b' A ∧ ¬ knConnSet ends ω₁ b' B) := fun h => hb'A1 h.1
      have hna2 : ¬ (knConnSet ends ω₂ b' A ∧ ¬ knConnSet ends ω₂ b' B) := fun h => hb'A2 h.1
      rw [ite_eq_right hna1, ite_eq_right hna2, zero_mul, zero_mul]
  rw [hdrop]
  -- Step 3: condition on `C := C_{b'}(ω)` disjoint from `A ∪ B` via Aizenman's off method
  suffices hneg :
      -knExp p (fun ω => knTheta ends p b A F ω *
        ((if ¬ knConnSet ends ω b' (A ∪ B) then 1 else 0) *
          ((if knConn ends ω x b' then 1 else 0) - q))) =
      knProbAvoid ends p b' (A ∪ B) * knKappa ends p b' (A ∪ B) (knPhi ends p b A F) x by
    linarith
  have hpos : knProbAvoid ends p b' (A ∪ B) ≠ 0 := (knProbAvoid_pos ends hp hb').ne'
  have hq_eq : q = knCondExp ends p b' (A ∪ B) (fun ω => if knConn ends ω x b' then 1 else 0) := by
    unfold q knCondExp knProbConnAvoid
    rw [knProb_eq_knExp]
    congr 1; congr 1; funext ω
    dsimp only
    by_cases h1 : knConn ends ω x b' <;> by_cases h2 : ¬ knConnSet ends ω b' (A ∪ B)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, ite_eq_left h1]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
  have hRHS : knProbAvoid ends p b' (A ∪ B) * knKappa ends p b' (A ∪ B) (knPhi ends p b A F) x =
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b' (A ∪ B) then
          knPhi ends p b A F (knCluster ends ω b') *
            ((if knConn ends ω x b' then 1 else 0) - q)
        else 0) := by
    unfold knKappa
    rw [knCondCov_eq_centered_right ends hp hb', ← hq_eq]
    unfold knCondExp
    rw [mul_div_cancel₀ _ hpos]
  rw [hRHS]
  have hsplit : ∀ (Y : (E → Bool) → ℝ),
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b' (A ∪ B) then
          Y ω * ((if knConn ends ω x b' then 1 else 0) - q)
        else 0) =
      ∑ C ∈ (Finset.univ : Finset (Finset V)).filter (fun C => Disjoint C (A ∪ B)),
        knExp p (fun ω =>
          (if knClusterSet ends ω {b'} = C then
            ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) * Y ω) := by
    intro Y
    have hL :
        knExp p (fun ω => if ¬ knConnSet ends ω b' (A ∪ B) then
            Y ω * ((if knConn ends ω x b' then 1 else 0) - q) else 0) =
        knExp p (fun ω => if ¬ knConnSet ends ω b' (A ∪ B) then
            ((if x ∈ knCluster ends ω b' then (1 : ℝ) else 0) - q) * Y ω else 0) := by
      congr 1; funext ω
      have hxb' : knConn ends ω x b' ↔ x ∈ knCluster ends ω b' := by
        rw [mem_knCluster]; exact ⟨knConn_symm, knConn_symm⟩
      by_cases hAB : ¬ knConnSet ends ω b' (A ∪ B)
      · rw [ite_eq_left hAB, ite_eq_left hAB]
        by_cases h : knConn ends ω x b'
        · rw [ite_eq_left h, ite_eq_left (hxb'.mp h)]; ring
        · rw [ite_eq_right h, ite_eq_right (mt hxb'.mpr h)]; ring
      · rw [ite_eq_right hAB, ite_eq_right hAB]
    rw [hL, knExp_avoid_split_cluster_b ends p b' (A ∪ B)
      (fun C ω => ((if x ∈ C then (1 : ℝ) else 0) - q) * Y ω)]
    refine Finset.sum_congr rfl fun C _ => ?_
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω {b'} = C
    · rw [ite_eq_left hEq, ite_eq_left hEq]
    · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
  have hL_rew :
      knExp p (fun ω => knTheta ends p b A F ω *
        ((if ¬ knConnSet ends ω b' (A ∪ B) then 1 else 0) *
          ((if knConn ends ω x b' then 1 else 0) - q))) =
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b' (A ∪ B) then
          knTheta ends p b A F ω * ((if knConn ends ω x b' then 1 else 0) - q)
        else 0) := by
    congr 1; funext ω; split_ifs <;> ring
  rw [hL_rew, hsplit (knTheta ends p b A F),
    hsplit (fun ω => knPhi ends p b A F (knCluster ends ω b')), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hdisj : Disjoint C (A ∪ B) := (Finset.mem_filter.mp hC).2
  have hbC : b ∉ C := Finset.disjoint_right.mp hdisj (Finset.mem_union_right A hbB)
  have hdisjA : Disjoint A C := (hdisj.mono_right Finset.subset_union_left).symm
  have hL :
      knExp p (fun ω =>
        (if knClusterSet ends ω {b'} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
          knTheta ends p b A F ω) =
      knExp p (fun ω =>
        (if knClusterSet ends ω {b'} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
          knTheta ends p b A F (knMaskOff ends C ω)) := by
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω {b'} = C
    · rw [ite_eq_left hEq]
      congr 1
      unfold knTheta
      have hCb := knCluster_eq_maskOff_of_clusterSet_eq hEq hbC
      have hCA := knClusterSet_eq_maskOff_of_disjoint hEq hdisjA
      have hbA : knConnSet ends ω b A ↔ knConnSet ends (knMaskOff ends C ω) b A := by
        rw [← mem_knClusterSet, ← mem_knClusterSet, hCA]
      by_cases h : ¬ knConnSet ends ω b A
      · rw [ite_eq_left h, ite_eq_left (mt hbA.mpr h), hCb, hCA]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (mt hbA.mp h'))]
    · rw [ite_eq_right hEq, zero_mul, zero_mul]
  have hR :
      knExp p (fun ω =>
        (if knClusterSet ends ω {b'} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
          knPhi ends p b A F (knCluster ends ω b')) =
      knExp p (fun ω =>
        if knClusterSet ends ω {b'} = C then ((if x ∈ C then (1 : ℝ) else 0) - q) else 0) *
        knPhi ends p b A F C := by
    rw [← knExp_mul_const]
    congr 1; funext ω
    by_cases hEq : knClusterSet ends ω {b'} = C
    · have hCb' : knCluster ends ω b' = C := by rwa [knClusterSet_singleton] at hEq
      rw [ite_eq_left hEq, hCb']
    · rw [ite_eq_right hEq, zero_mul, zero_mul]
  rw [hL, hR, knExp_clusterSet_eq_mul_maskOff ends p {b'} C
    (fun _ => (if x ∈ C then (1 : ℝ) else 0) - q) (knTheta ends p b A F) (fun _ _ _ => rfl)]
  unfold knPhi
  ring

/-- **Lemma 9:** `K ↦ Φ(K) = -𝔼_{off K}[Θ]` is monotone (`K₁ ⊆ K₂ → Φ(K₁) ≤ Φ(K₂)`)
whenever `F` is monotone. -/
lemma kn_lemma9_phi_mono (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (b : V) (A : Finset V) (F : Finset V → ℝ) (hF : knClusterMono F) :
    knClusterMono (knPhi ends p b A F) := by
  classical
  have hEq3 : ∀ K : Finset V,
      knPhi ends p b A F K =
        knExp p (fun ω =>
          if b ∉ knClusterSet ends (knMaskOff ends K ω) A then
            F (knCluster ends (knMaskOff ends (knClusterSet ends (knMaskOff ends K ω) A) ω) b) -
              F (knCluster ends (knMaskOff ends K ω) b)
          else 0) := by
    intro K
    unfold knPhi knOffExp knTheta
    have hneg :
        -knExp p (fun ω =>
          if ¬ knConnSet ends (knMaskOff ends K ω) b A then
            F (knCluster ends (knMaskOff ends K ω) b) -
              knOffExp ends p (knClusterSet ends (knMaskOff ends K ω) A)
                (fun ω' => F (knCluster ends ω' b))
          else 0) =
        knExp p (fun ω =>
          if b ∉ knClusterSet ends (knMaskOff ends K ω) A then
            knOffExp ends p (knClusterSet ends (knMaskOff ends K ω) A)
              (fun ω' => F (knCluster ends ω' b)) -
              F (knCluster ends (knMaskOff ends K ω) b)
          else 0) := by
      have hmul : ∀ X : (E → Bool) → ℝ, -knExp p X = knExp p (fun ω => -1 * X ω) := by
        intro X; rw [knExp_smul]; ring
      rw [hmul]
      congr 1; funext ω
      by_cases h : knConnSet ends (knMaskOff ends K ω) b A
      · have hmem : b ∈ knClusterSet ends (knMaskOff ends K ω) A := mem_knClusterSet.mpr h
        rw [ite_eq_right (not_not.mpr h), ite_eq_right (not_not.mpr hmem), mul_zero]
      · have hmem : b ∉ knClusterSet ends (knMaskOff ends K ω) A := fun hm =>
          h (mem_knClusterSet.mp hm)
        rw [ite_eq_left h, ite_eq_left hmem]; ring
    rw [hneg]
    have hfirst :
        knExp p (fun ω =>
          if b ∉ knClusterSet ends (knMaskOff ends K ω) A then
            knOffExp ends p (knClusterSet ends (knMaskOff ends K ω) A)
              (fun ω' => F (knCluster ends ω' b))
          else 0) =
        knExp p (fun ω =>
          if b ∉ knClusterSet ends (knMaskOff ends K ω) A then
            F (knCluster ends (knMaskOff ends (knClusterSet ends (knMaskOff ends K ω) A) ω) b)
          else 0) := by
      have hsplit : ∀ (H : Finset V → (E → Bool) → ℝ),
          knExp p (fun ω =>
            if b ∉ knClusterSet ends (knMaskOff ends K ω) A then
              H (knClusterSet ends (knMaskOff ends K ω) A) ω
            else 0) =
          ∑ L ∈ (Finset.univ : Finset (Finset V)).filter (fun L => b ∉ L),
            knExp p (fun ω =>
              (if knClusterSet ends (knMaskOff ends K ω) A = L then (1 : ℝ) else 0) * H L ω) := by
        intro H
        rw [← knExp_sum]
        congr 1; funext ω
        by_cases hbL : b ∉ knClusterSet ends (knMaskOff ends K ω) A
        · rw [ite_eq_left hbL, Finset.sum_eq_single (knClusterSet ends (knMaskOff ends K ω) A)]
          · rw [ite_eq_left rfl, one_mul]
          · intro L _ hLne; rw [ite_eq_right (Ne.symm hLne), zero_mul]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr
              ⟨Finset.mem_univ (knClusterSet ends (knMaskOff ends K ω) A), hbL⟩) hnot
        · rw [ite_eq_right hbL]
          symm
          refine Finset.sum_eq_zero fun L hL => ?_
          have hne : knClusterSet ends (knMaskOff ends K ω) A ≠ L := fun h =>
            hbL (h ▸ (Finset.mem_filter.mp hL).2)
          rw [ite_eq_right hne, zero_mul]
      rw [hsplit (fun L _ => knOffExp ends p L (fun ω' => F (knCluster ends ω' b))),
        hsplit (fun L ω => F (knCluster ends (knMaskOff ends L ω) b))]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [knExp_mul_const]
      symm
      exact knExp_mul_of_disjoint_dep p (knEdgeTouches ends L) _ _
        (knClusterSet_maskOff_eq_dependsOn_touches ends K A L)
        (knMaskOff_dependsOn_not_touches ends L (fun ω' => F (knCluster ends ω' b)))
    have hsplitSub : ∀ (X Y : (E → Bool) → ℝ),
        knExp p (fun ω => if b ∉ knClusterSet ends (knMaskOff ends K ω) A then X ω - Y ω else 0) =
        knExp p (fun ω => if b ∉ knClusterSet ends (knMaskOff ends K ω) A then X ω else 0) -
          knExp p (fun ω => if b ∉ knClusterSet ends (knMaskOff ends K ω) A then Y ω else 0) := by
      intro X Y; rw [← knExp_sub]; congr 1; funext ω; split_ifs <;> ring
    rw [hsplitSub, hsplitSub, hfirst]
  intro K₁ K₂ hK
  rw [hEq3 K₁, hEq3 K₂]
  refine knExp_mono hp fun ω => ?_
  have hCA : knClusterSet ends (knMaskOff ends K₂ ω) A ⊆
      knClusterSet ends (knMaskOff ends K₁ ω) A :=
    knClusterSet_mono (knMaskOff_antitone hK ω) A
  have hCb : knCluster ends (knMaskOff ends K₂ ω) b ⊆
      knCluster ends (knMaskOff ends K₁ ω) b :=
    knCluster_mono (knMaskOff_antitone hK ω) b
  by_cases h1 : b ∉ knClusterSet ends (knMaskOff ends K₁ ω) A
  · have h2 : b ∉ knClusterSet ends (knMaskOff ends K₂ ω) A := fun h => h1 (hCA h)
    rw [ite_eq_left h1, ite_eq_left h2]
    have hCbA : knCluster ends (knMaskOff ends (knClusterSet ends (knMaskOff ends K₁ ω) A) ω) b ⊆
        knCluster ends (knMaskOff ends (knClusterSet ends (knMaskOff ends K₂ ω) A) ω) b :=
      knCluster_mono (knMaskOff_antitone hCA ω) b
    linarith [hF _ _ hCbA, hF _ _ hCb]
  · rw [ite_eq_right h1]
    by_cases h2 : b ∉ knClusterSet ends (knMaskOff ends K₂ ω) A
    · rw [ite_eq_left h2]
      exact sub_nonneg.mpr (hF _ _ (knCluster_maskOff_subset_maskOff_clusterSet ends K₂ A b ω h2))
    · rw [ite_eq_right h2]

/-- **Theorem 5 (inductive step of Theorem 3):** assuming Theorem 3 holds for all lists strictly
shorter than `bs`, we have `0 ≤ (π_{insert b A, bs} 𝒮_{ {b} })(x)` for `x ∉ insert b A ∪ bs`. -/
lemma kn_theorem5_of_ih [DecidableEq V] (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} {bs : List V}
    (hIH : ∀ (bs' : List V), bs'.length < bs.length →
      bs'.Nodup → ∀ (A' : Finset V) (b' : V), Disjoint A' bs'.toFinset →
        b' ∉ A' → b' ∉ bs' → ∀ (G : Finset V → ℝ), knClusterMono G →
        ∀ x : V, x ∉ insert b' A' → x ∉ bs' →
          0 ≤ knPiList ends p (insert b' A') bs' (knKappa ends p b' A' G) x)
    (hnodup : bs.Nodup) (hdisj : Disjoint A bs.toFinset)
    (_hbA : b ∉ A) (hbbs : b ∉ bs)
    (F : Finset V → ℝ) (hF : knClusterMono F)
    {x : V} (hxA : x ∉ insert b A) (hxbs : x ∉ bs) :
    0 ≤ knPiList ends p (insert b A) bs (knSFunc ends p b A {b} F) x := by
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => ⟨(hp e).1.le, (hp e).2.le⟩
  suffices ∀ (bs₁ : List V) (B : Finset V),
      bs₁.length ≤ bs.length → bs₁.Nodup →
      b ∈ B → Disjoint A bs₁.toFinset → Disjoint B bs₁.toFinset →
      x ∉ A ∪ B → x ∉ bs₁ →
      0 ≤ knPiList ends p (A ∪ B) bs₁ (knSFunc ends p b A B F) x by
    have hAB : A ∪ ({b} : Finset V) = insert b A := by ext v; simp
    rw [← hAB]
    exact this bs {b} le_rfl hnodup (Finset.mem_singleton_self b) hdisj
      (by simp [hbbs]) (by rwa [hAB]) hxbs
  intro bs₁
  induction bs₁ with
  | nil =>
    intro B _ _ _ _ _ _ _
    simp only [knPiList]
    exact kn_SFunc_nonneg ends hp01 b A B F hF x
  | cons b₁ bs' ih =>
    intro B hlen hnd hbB hdisjA hdisjB hxAB hxbs₁
    rw [List.nodup_cons] at hnd
    have hb₁_not_bs' : b₁ ∉ bs' := hnd.1
    have hnd' : bs'.Nodup := hnd.2
    have hb₁_not_AB : b₁ ∉ A ∪ B := by
      rw [Finset.mem_union]
      rintro (hA | hB)
      · exact Finset.disjoint_left.mp hdisjA hA (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.disjoint_left.mp hdisjB hB (List.mem_toFinset.mpr List.mem_cons_self)
    have hsub_bs' : bs'.toFinset ⊆ (b₁ :: bs').toFinset := fun v hv =>
      List.mem_toFinset.mpr (List.mem_cons_of_mem b₁ (List.mem_toFinset.mp hv))
    simp only [knPiList]
    have hstep : knPiStep ends p (A ∪ B) b₁ (knSFunc ends p b A B F) =
        fun y => knSFunc ends p b A (insert b₁ B) F y +
          knProbAvoid ends p b₁ (A ∪ B) *
            knKappa ends p b₁ (A ∪ B) (knPhi ends p b A F) y :=
      funext fun y => kn_lemma8_step ends hp hbB hb₁_not_AB F y
    rw [hstep, knPiList_add, knPiList_smul]
    have hinsert_eq : insert b₁ (A ∪ B) = A ∪ insert b₁ B := by ext v; simp
    have hx_not_ins : x ∉ insert b₁ (A ∪ B) := by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact hxbs₁ List.mem_cons_self
      · exact hxAB h
    have hx_not_bs' : x ∉ bs' := fun h => hxbs₁ (List.mem_cons_of_mem b₁ h)
    have h1 : 0 ≤ knPiList ends p (insert b₁ (A ∪ B)) bs'
        (knSFunc ends p b A (insert b₁ B) F) x := by
      rw [hinsert_eq]
      apply ih (insert b₁ B) (by simp at hlen; omega) hnd' (Finset.mem_insert_of_mem hbB)
      · exact hdisjA.mono_right hsub_bs'
      · rw [Finset.disjoint_insert_left]
        exact ⟨by simpa [List.mem_toFinset] using hb₁_not_bs', hdisjB.mono_right hsub_bs'⟩
      · rwa [← hinsert_eq]
      · exact hx_not_bs'
    have h2 : 0 ≤ knProbAvoid ends p b₁ (A ∪ B) *
        knPiList ends p (insert b₁ (A ∪ B)) bs'
          (knKappa ends p b₁ (A ∪ B) (knPhi ends p b A F)) x := by
      refine mul_nonneg (knProbAvoid_pos ends hp hb₁_not_AB).le ?_
      apply hIH bs' (by simp at hlen; omega) hnd' (A ∪ B) b₁
      · rw [Finset.disjoint_union_left]
        exact ⟨hdisjA.mono_right hsub_bs', hdisjB.mono_right hsub_bs'⟩
      · exact hb₁_not_AB
      · exact hb₁_not_bs'
      · exact kn_lemma9_phi_mono ends hp01 b A F hF
      · exact hx_not_ins
      · exact hx_not_bs'
    exact add_nonneg h1 h2

/-- The Gibbs resampling operator `𝔗[F](C) = 𝔼_{off C}[𝔼_{off C_A}[F(C_b)]]` (Section 3.2). -/
noncomputable def knGibbsOp (ends : E → V × V) (p : E → ℝ) (b : V) (A : Finset V)
    (F : Finset V → ℝ) (C : Finset V) : ℝ :=
  knOffExp ends p C (fun ω =>
    knOffExp ends p (knClusterSet ends ω A) (fun ω' => F (knCluster ends ω' b)))

/-- **Lemma 11:** `𝔗` preserves monotonicity of cluster functionals. -/
lemma kn_lemma11_gibbs_mono (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (b : V) (A : Finset V) {F : Finset V → ℝ} (hF : knClusterMono F) :
    knClusterMono (knGibbsOp ends p b A F) := by
  intro C₁ C₂ hC
  unfold knGibbsOp knOffExp
  refine knExp_mono hp fun ω => ?_
  have hCA : knClusterSet ends (knMaskOff ends C₂ ω) A ⊆
      knClusterSet ends (knMaskOff ends C₁ ω) A :=
    knClusterSet_mono (knMaskOff_antitone hC ω) A
  refine knExp_mono hp fun ω' => ?_
  exact hF _ _ (knCluster_mono (knMaskOff_antitone hCA ω') b)

/-- **Uniform Doeblin oscillation contraction for `𝔗`:** with `δ = ∏ e, (1 - p e) ∈ (0, 1]`,
if `∀ C, m ≤ F C ∧ F C ≤ M`, then `∀ C₁ C₂, 𝔗 F C₁ - 𝔗 F C₂ ≤ (1 - δ) * (M - m)`. -/
lemma kn_gibbs_osc_step (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (b : V) (A : Finset V) (F : Finset V → ℝ) {m M : ℝ}
    (hm : ∀ C, m ≤ F C) (hM : ∀ C, F C ≤ M) :
    let δ := knWeight p (fun _ => false)
    ∀ C₁ C₂ : Finset V,
      knGibbsOp ends p b A F C₁ - knGibbsOp ends p b A F C₂ ≤ (1 - δ) * (M - m) := by
  classical
  intro δ C₁ C₂
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => ⟨(hp e).1.le, (hp e).2.le⟩
  have h0_mask : ∀ L : Finset V, knMaskOff ends L (fun _ => false) = fun _ => false := by
    intro L; funext e; dsimp only [knMaskOff]; split_ifs <;> rfl
  have hsum_erase :
      ∑ ω' ∈ Finset.univ.erase (fun _ : E => false), knWeight p ω' = 1 - δ := by
    have htot := knWeight_sum_eq_one p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : E => false))] at htot
    linarith
  have hinner_upper : ∀ L : Finset V,
      knOffExp ends p L (fun ω' => F (knCluster ends ω' b)) ≤ δ * F {b} + (1 - δ) * M := by
    intro L
    unfold knOffExp knExp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : E => false))]
    dsimp only
    rw [h0_mask L, knCluster_false]
    have hrest :
        ∑ ω' ∈ Finset.univ.erase (fun _ : E => false),
          knWeight p ω' * F (knCluster ends (knMaskOff ends L ω') b) ≤ (1 - δ) * M := by
      calc
        ∑ ω' ∈ Finset.univ.erase (fun _ : E => false),
            knWeight p ω' * F (knCluster ends (knMaskOff ends L ω') b)
          ≤ ∑ ω' ∈ Finset.univ.erase (fun _ : E => false), knWeight p ω' * M :=
              Finset.sum_le_sum fun ω' _ =>
                mul_le_mul_of_nonneg_left (hM _) (knWeight_nonneg hp01 ω')
        _ = (1 - δ) * M := by rw [← Finset.sum_mul, hsum_erase]
    linarith
  have hinner_lower : ∀ L : Finset V,
      δ * F {b} + (1 - δ) * m ≤ knOffExp ends p L (fun ω' => F (knCluster ends ω' b)) := by
    intro L
    unfold knOffExp knExp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : E => false))]
    dsimp only
    rw [h0_mask L, knCluster_false]
    have hrest :
        (1 - δ) * m ≤
        ∑ ω' ∈ Finset.univ.erase (fun _ : E => false),
          knWeight p ω' * F (knCluster ends (knMaskOff ends L ω') b) := by
      calc
        (1 - δ) * m = ∑ ω' ∈ Finset.univ.erase (fun _ : E => false), knWeight p ω' * m := by
            rw [← Finset.sum_mul, hsum_erase]
        _ ≤ ∑ ω' ∈ Finset.univ.erase (fun _ : E => false),
              knWeight p ω' * F (knCluster ends (knMaskOff ends L ω') b) :=
            Finset.sum_le_sum fun ω' _ =>
              mul_le_mul_of_nonneg_left (hm _) (knWeight_nonneg hp01 ω')
    linarith
  have hU : knGibbsOp ends p b A F C₁ ≤ δ * F {b} + (1 - δ) * M := by
    change knExp p (fun ω => knOffExp ends p (knClusterSet ends (knMaskOff ends C₁ ω) A)
        (fun ω' => F (knCluster ends ω' b))) ≤ δ * F {b} + (1 - δ) * M
    simpa only [knExp_const] using
      knExp_mono hp01 (Y := fun _ => δ * F {b} + (1 - δ) * M)
        fun ω => hinner_upper (knClusterSet ends (knMaskOff ends C₁ ω) A)
  have hL : δ * F {b} + (1 - δ) * m ≤ knGibbsOp ends p b A F C₂ := by
    change δ * F {b} + (1 - δ) * m ≤ knExp p (fun ω =>
        knOffExp ends p (knClusterSet ends (knMaskOff ends C₂ ω) A)
          (fun ω' => F (knCluster ends ω' b)))
    simpa only [knExp_const] using
      knExp_mono hp01 (X := fun _ => δ * F {b} + (1 - δ) * m)
        fun ω => hinner_lower (knClusterSet ends (knMaskOff ends C₂ ω) A)
  linarith

/-- Iterated oscillation decay `|𝔗^[n] F C₁ - 𝔗^[n] F C₂| ≤ (1 - δ)^n * osc(F)`. -/
lemma kn_gibbs_iter_osc_le (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (b : V) (A : Finset V) (F : Finset V → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ C₁ C₂ : Finset V,
      |(knGibbsOp ends p b A)^[n] F C₁ - (knGibbsOp ends p b A)^[n] F C₂| ≤
        (1 - knWeight p (fun _ => false)) ^ n * D := by
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  let M₀ := (Finset.univ : Finset (Finset V)).sup' hne F
  let m₀ := (Finset.univ : Finset (Finset V)).inf' hne F
  have hD0 : 0 ≤ M₀ - m₀ :=
    sub_nonneg.mpr ((Finset.inf'_le F (Finset.mem_univ ∅)).trans
      (Finset.le_sup' F (Finset.mem_univ ∅)))
  refine ⟨M₀ - m₀, hD0, ?_⟩
  intro n
  suffices ∀ C₁ C₂ : Finset V,
      (knGibbsOp ends p b A)^[n] F C₁ - (knGibbsOp ends p b A)^[n] F C₂ ≤
        (1 - knWeight p (fun _ => false)) ^ n * (M₀ - m₀) from
    fun C₁ C₂ => abs_sub_le_iff.mpr ⟨this C₁ C₂, this C₂ C₁⟩
  induction n with
  | zero =>
    intro C₁ C₂
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    linarith [Finset.le_sup' F (Finset.mem_univ C₁), Finset.inf'_le F (Finset.mem_univ C₂)]
  | succ k ih =>
    intro C₁ C₂
    set G := (knGibbsOp ends p b A)^[k] F
    let Mk := (Finset.univ : Finset (Finset V)).sup' hne G
    let mk := (Finset.univ : Finset (Finset V)).inf' hne G
    obtain ⟨cMax, _, hcMax⟩ := Finset.exists_mem_eq_sup' hne G
    obtain ⟨cMin, _, hcMin⟩ := Finset.exists_mem_eq_inf' hne G
    have hosc_k : Mk - mk ≤ (1 - knWeight p (fun _ => false)) ^ k * (M₀ - m₀) := by
      dsimp only [Mk, mk]
      rw [hcMax, hcMin]
      exact ih cMax cMin
    have hstep := kn_gibbs_osc_step ends hp b A G (m := mk) (M := Mk)
      (fun C => Finset.inf'_le G (Finset.mem_univ C))
      (fun C => Finset.le_sup' G (Finset.mem_univ C)) C₁ C₂
    have h1δ : 0 ≤ 1 - knWeight p (fun _ => false) := by
      have hle : knWeight p (fun _ => false) ≤ 1 := by
        simpa [knWeight_sum_eq_one p] using
          (Finset.single_le_sum (f := knWeight p)
            (fun ω _ => (knWeight_pos hp ω).le) (Finset.mem_univ (fun _ : E => false)))
      linarith
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left hosc_k h1δ)

/-- Helper expressing `(π_{insert b A, bs} (κ_{b, A} G)) x = Cov₀(G(C_b), H_x(C_b))`. -/
lemma knPiList_kappa_eq_condCov [DecidableEq V] (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} (hbA : b ∉ A) (bs : List V) (G : Finset V → ℝ) (x : V) :
    knPiList ends p (insert b A) bs (knKappa ends p b A G) x =
      knCondCov ends p b A (fun ω => G (knCluster ends ω b))
        (fun ω => knPiList ends p (insert b A) bs
          (fun y => if y ∈ knCluster ends ω b then 1 else 0) x) := by
  classical
  set mG := knCondExp ends p b A (fun ω' => G (knCluster ends ω' b))
  have hk_eq : knKappa ends p b A G =
      fun y => ∑ ω : E → Bool,
        (if ¬ knConnSet ends ω b A then
          knWeight p ω * (G (knCluster ends ω b) - mG) / knProbAvoid ends p b A
        else 0) * (if y ∈ knCluster ends ω b then 1 else 0) := by
    funext y
    rw [knKappa_eq_sub ends hp hbA]
    change (∑ ω : E → Bool, knWeight p ω *
        (if ¬ knConnSet ends ω b A then
          (G (knCluster ends ω b) - mG) * (if knConn ends ω y b then 1 else 0) else 0)) /
        knProbAvoid ends p b A = _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hy : knConn ends ω y b ↔ y ∈ knCluster ends ω b := by
      rw [mem_knCluster]; exact ⟨knConn_symm, knConn_symm⟩
    by_cases hA : ¬ knConnSet ends ω b A
    · rw [ite_eq_left hA, ite_eq_left hA]
      by_cases hc : knConn ends ω y b
      · rw [ite_eq_left hc, ite_eq_left (hy.mp hc)]; ring
      · rw [ite_eq_right hc, ite_eq_right (mt hy.mpr hc)]; ring
    · rw [ite_eq_right hA, ite_eq_right hA]; ring
  rw [hk_eq, knPiList_sum]
  simp_rw [knPiList_smul]
  rw [knCondCov_eq_centered_left ends hp hbA]
  change _ = (∑ ω : E → Bool, knWeight p ω *
      (if ¬ knConnSet ends ω b A then
        (G (knCluster ends ω b) - mG) *
          knPiList ends p (insert b A) bs (fun y => if y ∈ knCluster ends ω b then 1 else 0) x
      else 0)) / knProbAvoid ends p b A
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ¬ knConnSet ends ω b A
  · rw [ite_eq_left hA, ite_eq_left hA]; ring
  · rw [ite_eq_right hA, ite_eq_right hA]; ring

/-- **Proposition 10 (Gibbs step of Section 3.2):** assuming Theorem 5 holds for `(A, b, bs, x)`,
`∀ F` monotone, `(π_{insert b A, bs} (κ_{b, A} F)) x ≥ (π_{insert b A, bs} (κ_{b, A} (𝔗 F))) x`. -/
lemma kn_prop10_gibbs_step [DecidableEq V] (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    {b : V} {A : Finset V} {bs : List V} (hbA : b ∉ A) {x : V}
    (hT5 : ∀ F : Finset V → ℝ, knClusterMono F →
      0 ≤ knPiList ends p (insert b A) bs (knSFunc ends p b A {b} F) x)
    (F : Finset V → ℝ) (hF : knClusterMono F) :
    knPiList ends p (insert b A) bs (knKappa ends p b A (knGibbsOp ends p b A F)) x ≤
      knPiList ends p (insert b A) bs (knKappa ends p b A F) x := by
  classical
  let Hx : Finset V → ℝ := fun C =>
    knPiList ends p (insert b A) bs (fun y => if y ∈ C then 1 else 0) x
  have hS_eq :
      knPiList ends p (insert b A) bs (knSFunc ends p b A {b} F) x =
        knExp p (fun ω =>
          if ¬ knConnSet ends ω b A then
            knOffCov ends p (knClusterSet ends ω A)
              (fun ω' => F (knCluster ends ω' b)) (fun ω' => Hx (knCluster ends ω' b))
          else 0) := by
    have hS_sum : knSFunc ends p b A {b} F =
        fun y => ∑ ω : E → Bool,
          (knWeight p ω * knTheta ends p b A F ω) * (if y ∈ knCluster ends ω b then 1 else 0) := by
      funext y
      unfold knSFunc knExp
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only
      have hy : knConnSet ends ω y {b} ↔ y ∈ knCluster ends ω b := by
        simp only [knConnSet, Finset.mem_singleton, exists_eq_left, mem_knCluster]
        exact ⟨knConn_symm, knConn_symm⟩
      by_cases h : knConnSet ends ω y {b}
      · rw [ite_eq_left h, ite_eq_left (hy.mp h)]; ring
      · rw [ite_eq_right h, ite_eq_right (mt hy.mpr h)]; ring
    rw [hS_sum, knPiList_sum]
    simp_rw [knPiList_smul]
    have hL :
        (∑ ω : E → Bool, knWeight p ω * knTheta ends p b A F ω * Hx (knCluster ends ω b)) =
        knExp p (fun ω => if ¬ knConnSet ends ω b A then
          (F (knCluster ends ω b) -
            knOffExp ends p (knClusterSet ends ω A) (fun ω' => F (knCluster ends ω' b))) *
            Hx (knCluster ends ω b) else 0) := by
      unfold knExp knTheta
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only
      by_cases hA : ¬ knConnSet ends ω b A
      · rw [ite_eq_left hA, ite_eq_left hA]; ring
      · rw [ite_eq_right hA, ite_eq_right hA]; ring
    rw [hL,
      knExp_avoid_split_clusterSet ends p b A
        (g := fun K ω => (F (knCluster ends ω b) -
            knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
          Hx (knCluster ends ω b)),
      knExp_avoid_split_clusterSet ends p b A
        (g := fun K _ => knOffCov ends p K
          (fun ω' => F (knCluster ends ω' b)) (fun ω' => Hx (knCluster ends ω' b)))]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hbK : b ∉ K := (Finset.mem_filter.mp hK).2
    have hmaskL :
        knExp p (fun ω => if knClusterSet ends ω A = K then
          (F (knCluster ends ω b) - knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
            Hx (knCluster ends ω b) else 0) =
        knExp p (fun ω => (if knClusterSet ends ω A = K then (1 : ℝ) else 0) *
          ((F (knCluster ends (knMaskOff ends K ω) b) -
            knOffExp ends p K (fun ω' => F (knCluster ends ω' b))) *
            Hx (knCluster ends (knMaskOff ends K ω) b))) := by
      congr 1; funext ω
      by_cases hEq : knClusterSet ends ω A = K
      · rw [ite_eq_left hEq, ite_eq_left hEq, one_mul,
          knCluster_eq_maskOff_of_clusterSet_eq hEq hbK]
      · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
    have hmaskR :
        knExp p (fun ω => if knClusterSet ends ω A = K then
          knOffCov ends p K (fun ω' => F (knCluster ends ω' b))
            (fun ω' => Hx (knCluster ends ω' b)) else 0) =
        knExp p (fun ω => if knClusterSet ends ω A = K then (1 : ℝ) else 0) *
          knOffCov ends p K (fun ω' => F (knCluster ends ω' b))
            (fun ω' => Hx (knCluster ends ω' b)) := by
      rw [← knExp_mul_const]
      congr 1; funext ω; split_ifs <;> ring
    rw [hmaskL, hmaskR, knOffCov_eq_centered_left]
    exact knExp_clusterSet_eq_mul_maskOff ends p A K (fun _ => 1)
      (fun ω' => (F (knCluster ends ω' b) -
          knOffExp ends p K (fun ω'' => F (knCluster ends ω'' b))) *
        Hx (knCluster ends ω' b))
      (fun _ _ _ => rfl)
  let mF : Finset V → ℝ := fun K => knOffExp ends p K (fun ω => F (knCluster ends ω b))
  let mH : Finset V → ℝ := fun K => knOffExp ends p K (fun ω => Hx (knCluster ends ω b))
  have hP0_pos : 0 < knProbAvoid ends p b A := knProbAvoid_pos ends hp hbA
  have hcond_A_eq : ∀ (U W : Finset V → ℝ),
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b A then U (knClusterSet ends ω A) * W (knCluster ends ω b) else 0) =
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b A then
          U (knClusterSet ends ω A) *
            knOffExp ends p (knClusterSet ends ω A) (fun ω' => W (knCluster ends ω' b))
        else 0) := by
    intro U W
    rw [knExp_avoid_split_clusterSet ends p b A (g := fun K ω => U K * W (knCluster ends ω b)),
      knExp_avoid_split_clusterSet ends p b A
        (g := fun K _ => U K * knOffExp ends p K (fun ω' => W (knCluster ends ω' b)))]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hbK : b ∉ K := (Finset.mem_filter.mp hK).2
    have hL :
        knExp p (fun ω => if knClusterSet ends ω A = K then U K * W (knCluster ends ω b) else 0) =
        knExp p (fun ω => (if knClusterSet ends ω A = K then U K else 0) *
          W (knCluster ends (knMaskOff ends K ω) b)) := by
      congr 1; funext ω
      by_cases hEq : knClusterSet ends ω A = K
      · rw [ite_eq_left hEq, ite_eq_left hEq, knCluster_eq_maskOff_of_clusterSet_eq hEq hbK]
      · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
    have hR :
        knExp p (fun ω => if knClusterSet ends ω A = K then
          U K * knOffExp ends p K (fun ω' => W (knCluster ends ω' b)) else 0) =
        knExp p (fun ω => if knClusterSet ends ω A = K then U K else 0) *
          knOffExp ends p K (fun ω' => W (knCluster ends ω' b)) := by
      rw [← knExp_mul_const]; congr 1; funext ω; split_ifs <;> ring
    rw [hL, hR]
    exact knExp_clusterSet_eq_mul_maskOff ends p A K (fun _ => U K)
      (fun ω' => W (knCluster ends ω' b)) (fun _ _ _ => rfl)
  have hcond_b_eq : ∀ (U W : Finset V → ℝ),
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b A then U (knClusterSet ends ω A) * W (knCluster ends ω b) else 0) =
      knExp p (fun ω =>
        if ¬ knConnSet ends ω b A then
          knOffExp ends p (knCluster ends ω b) (fun ω' => U (knClusterSet ends ω' A)) *
            W (knCluster ends ω b) else 0) := by
    intro U W
    rw [knExp_avoid_split_cluster_b ends p b A (fun C ω => U (knClusterSet ends ω A) * W C),
      knExp_avoid_split_cluster_b ends p b A
        (fun C _ => knOffExp ends p C (fun ω' => U (knClusterSet ends ω' A)) * W C)]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hdisj : Disjoint A C := (Finset.mem_filter.mp hC).2.symm
    have hL :
        knExp p (fun ω => if knClusterSet ends ω {b} = C then
            U (knClusterSet ends ω A) * W C else 0) =
        knExp p (fun ω => (if knClusterSet ends ω {b} = C then W C else 0) *
            U (knClusterSet ends (knMaskOff ends C ω) A)) := by
      congr 1; funext ω
      by_cases hEq : knClusterSet ends ω {b} = C
      · rw [ite_eq_left hEq, ite_eq_left hEq, knClusterSet_eq_maskOff_of_disjoint hEq hdisj]; ring
      · rw [ite_eq_right hEq, ite_eq_right hEq, zero_mul]
    have hR :
        knExp p (fun ω => if knClusterSet ends ω {b} = C then
            knOffExp ends p C (fun ω' => U (knClusterSet ends ω' A)) * W C else 0) =
        knExp p (fun ω => if knClusterSet ends ω {b} = C then W C else 0) *
            knOffExp ends p C (fun ω' => U (knClusterSet ends ω' A)) := by
      rw [← knExp_mul_const]; congr 1; funext ω; split_ifs <;> ring
    rw [hL, hR]
    exact knExp_clusterSet_eq_mul_maskOff ends p {b} C (fun _ => W C)
      (fun ω' => U (knClusterSet ends ω' A)) (fun _ _ _ => rfl)
  have hcov_decomp :
      knCondCov ends p b A (fun ω => F (knCluster ends ω b)) (fun ω => Hx (knCluster ends ω b)) =
        knPiList ends p (insert b A) bs (knSFunc ends p b A {b} F) x /
          knProbAvoid ends p b A +
        knCondCov ends p b A (fun ω => knGibbsOp ends p b A F (knCluster ends ω b))
          (fun ω => Hx (knCluster ends ω b)) := by
    rw [hS_eq, knCondCov_eq_mul_sub ends hp hbA, knCondCov_eq_mul_sub ends hp hbA]
    have hmean_F :
        knCondExp ends p b A (fun ω => F (knCluster ends ω b)) =
          knCondExp ends p b A (fun ω => knGibbsOp ends p b A F (knCluster ends ω b)) := by
      unfold knCondExp
      congr 1
      have h1 := hcond_A_eq (fun _ => 1) F
      have h2 := hcond_b_eq mF (fun _ => 1)
      simp only [one_mul] at h1
      simp only [mul_one] at h2
      exact h1.trans h2
    have hprod_eq :
        knExp p (fun ω => if ¬ knConnSet ends ω b A then
            F (knCluster ends ω b) * Hx (knCluster ends ω b) else 0) =
        knExp p (fun ω => if ¬ knConnSet ends ω b A then
            knOffCov ends p (knClusterSet ends ω A)
              (fun ω' => F (knCluster ends ω' b)) (fun ω' => Hx (knCluster ends ω' b)) else 0) +
        knExp p (fun ω => if ¬ knConnSet ends ω b A then
            knGibbsOp ends p b A F (knCluster ends ω b) * Hx (knCluster ends ω b) else 0) := by
      have h1 :
          knExp p (fun ω => if ¬ knConnSet ends ω b A then
              knOffCov ends p (knClusterSet ends ω A)
                (fun ω' => F (knCluster ends ω' b)) (fun ω' => Hx (knCluster ends ω' b)) else 0) =
          knExp p (fun ω => if ¬ knConnSet ends ω b A then
              knOffExp ends p (knClusterSet ends ω A)
                (fun ω' => F (knCluster ends ω' b) * Hx (knCluster ends ω' b)) else 0) -
          knExp p (fun ω => if ¬ knConnSet ends ω b A then
              mF (knClusterSet ends ω A) * mH (knClusterSet ends ω A) else 0) := by
        rw [← knExp_sub]
        congr 1; funext ω
        by_cases hA : ¬ knConnSet ends ω b A
        · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left hA, knOffCov_eq_mul_sub]
        · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA, sub_zero]
      have h2 := hcond_A_eq (fun _ => 1) (fun C => F C * Hx C)
      have h3 := hcond_A_eq mF Hx
      have h4 := hcond_b_eq mF Hx
      simp only [one_mul] at h2
      rw [h1, ← h2, ← h3, h4]
      unfold knGibbsOp
      simp only [mF]
      ring
    rw [hmean_F]
    unfold knCondExp
    rw [hprod_eq, add_div]
    ring
  rw [knPiList_kappa_eq_condCov ends hp hbA bs F x,
    knPiList_kappa_eq_condCov ends hp hbA bs (knGibbsOp ends p b A F) x]
  change knCondCov ends p b A (fun ω => knGibbsOp ends p b A F (knCluster ends ω b))
      (fun ω => Hx (knCluster ends ω b)) ≤
    knCondCov ends p b A (fun ω => F (knCluster ends ω b)) (fun ω => Hx (knCluster ends ω b))
  rw [hcov_decomp]
  have hnonneg : 0 ≤ knPiList ends p (insert b A) bs (knSFunc ends p b A {b} F) x /
      knProbAvoid ends p b A := div_nonneg (hT5 F hF) hP0_pos.le
  linarith

/-- **Theorem 3 (Blanc-Renaudie 2026):** for every `p_e ∈ (0, 1)`, nodup list `bs` disjoint
from `A`, vertex `b ∉ A ∪ bs`, monotone `F`, and `x ∉ insert b A ∪ bs`,
`(π_{insert b A, bs} (κ_{b, A} F)) x ≥ 0`. -/
theorem kozmaNitzan_theorem3 [DecidableEq V] (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1) :
    ∀ (bs : List V), bs.Nodup →
      ∀ (A : Finset V) (b : V), Disjoint A bs.toFinset → b ∉ A → b ∉ bs →
        ∀ (F : Finset V → ℝ), knClusterMono F →
          ∀ x : V, x ∉ insert b A → x ∉ bs →
            0 ≤ knPiList ends p (insert b A) bs (knKappa ends p b A F) x := by
  intro bs
  suffices ∀ n : ℕ, ∀ bs : List V, bs.length = n → bs.Nodup →
      ∀ (A : Finset V) (b : V), Disjoint A bs.toFinset → b ∉ A → b ∉ bs →
        ∀ (F : Finset V → ℝ), knClusterMono F →
          ∀ x : V, x ∉ insert b A → x ∉ bs →
            0 ≤ knPiList ends p (insert b A) bs (knKappa ends p b A F) x from
    this bs.length bs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro bs hlen hnd A b hdisj hbA hbbs F hF x hxA hxbs
    have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => ⟨(hp e).1.le, (hp e).2.le⟩
    have hT5 : ∀ G : Finset V → ℝ, knClusterMono G →
        0 ≤ knPiList ends p (insert b A) bs (knSFunc ends p b A {b} G) x :=
      fun G hG => kn_theorem5_of_ih ends hp
        (fun bs' hlt hnd' A' b' hdisj' hbA' hbbs' G' hG' x' hxA' hxbs' =>
          ih bs'.length (hlen ▸ hlt) bs' rfl hnd' A' b' hdisj' hbA' hbbs' G' hG' x' hxA' hxbs')
        hnd hdisj hbA hbbs G hG hxA hxbs
    have hiter : ∀ k : ℕ,
        knPiList ends p (insert b A) bs
          (knKappa ends p b A ((knGibbsOp ends p b A)^[k] F)) x ≤
        knPiList ends p (insert b A) bs (knKappa ends p b A F) x := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ihk =>
        have hmono_k : knClusterMono ((knGibbsOp ends p b A)^[k] F) := by
          clear ihk
          induction k with
          | zero => exact hF
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact kn_lemma11_gibbs_mono ends hp01 b A ihm
        rw [Function.iterate_succ_apply']
        exact (kn_prop10_gibbs_step ends hp hbA hT5 _ hmono_k).trans ihk
    let Hx : Finset V → ℝ := fun C =>
      knPiList ends p (insert b A) bs (fun y => if y ∈ C then 1 else 0) x
    obtain ⟨D, hD0, hosc⟩ := kn_gibbs_iter_osc_le ends hp b A F
    set δ := knWeight p (fun _ => false)
    have hδ_pos : 0 < δ := knWeight_pos hp _
    have hδ_le : δ ≤ 1 := by
      simpa [knWeight_sum_eq_one p] using
        (Finset.single_le_sum (f := knWeight p)
          (fun ω _ => (knWeight_pos hp ω).le) (Finset.mem_univ (fun _ : E => false)))
    have h1δ_nonneg : 0 ≤ 1 - δ := by linarith
    have h1δ_lt : 1 - δ < 1 := by linarith
    set C_H := knCondExp ends p b A (fun ω =>
      |Hx (knCluster ends ω b) - knCondExp ends p b A (fun ω' => Hx (knCluster ends ω' b))|)
    have hcov_bound : ∀ k : ℕ,
        |knCondCov ends p b A (fun ω => (knGibbsOp ends p b A)^[k] F (knCluster ends ω b))
          (fun ω => Hx (knCluster ends ω b))| ≤ (1 - δ) ^ k * D * C_H := by
      intro k
      classical
      set G := (knGibbsOp ends p b A)^[k] F
      have hG_dev : ∀ C : Finset V,
          |G C - knCondExp ends p b A (fun ω' => G (knCluster ends ω' b))| ≤ (1 - δ) ^ k * D := by
        intro C
        have hconst := knCondExp_const ends hp hbA (G C)
        rw [← hconst, ← knCondExp_sub]
        unfold knCondExp knExp
        rw [abs_div, abs_of_pos (knProbAvoid_pos ends hp hbA),
          div_le_iff₀ (knProbAvoid_pos ends hp hbA)]
        calc
          |∑ ω : E → Bool, knWeight p ω *
              (if ¬ knConnSet ends ω b A then G C - G (knCluster ends ω b) else 0)|
            ≤ ∑ ω : E → Bool, |knWeight p ω *
                (if ¬ knConnSet ends ω b A then G C - G (knCluster ends ω b) else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ω : E → Bool, knWeight p ω *
                (if ¬ knConnSet ends ω b A then (1 - δ) ^ k * D else 0) := by
              refine Finset.sum_le_sum fun ω _ => ?_
              rw [abs_mul, abs_of_pos (knWeight_pos hp ω)]
              refine mul_le_mul_of_nonneg_left ?_ (knWeight_pos hp ω).le
              by_cases hA : ¬ knConnSet ends ω b A
              · simpa [hA] using hosc k C (knCluster ends ω b)
              · simp [hA]
          _ = (1 - δ) ^ k * D * knProbAvoid ends p b A := by
              rw [knProbAvoid, knProb_eq_knExp]
              unfold knExp
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => ?_
              dsimp only
              by_cases hA : ¬ knConnSet ends ω b A
              · rw [ite_eq_left hA, ite_eq_left hA]; ring
              · rw [ite_eq_right hA, ite_eq_right hA]; ring
      unfold knCondCov knCondExp knExp
      rw [abs_div, abs_of_pos (knProbAvoid_pos ends hp hbA)]
      rw [show (1 - δ) ^ k * D * C_H =
          ((1 - δ) ^ k * D * knExp p (fun ω => if ¬ knConnSet ends ω b A then
            |Hx (knCluster ends ω b) - knCondExp ends p b A (fun ω' => Hx (knCluster ends ω' b))|
            else 0)) / knProbAvoid ends p b A by
        unfold C_H knCondExp; ring]
      refine div_le_div_of_nonneg_right ?_ (knProbAvoid_pos ends hp hbA).le
      unfold knExp
      rw [Finset.mul_sum]
      let mG := knCondExp ends p b A (fun ω' => G (knCluster ends ω' b))
      let mH := knCondExp ends p b A (fun ω' => Hx (knCluster ends ω' b))
      calc
        |∑ ω : E → Bool, knWeight p ω *
            (if ¬ knConnSet ends ω b A then
              (G (knCluster ends ω b) - mG) * (Hx (knCluster ends ω b) - mH)
            else 0)|
          ≤ ∑ ω : E → Bool, |knWeight p ω *
              (if ¬ knConnSet ends ω b A then
                (G (knCluster ends ω b) - mG) * (Hx (knCluster ends ω b) - mH)
              else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω : E → Bool, (1 - δ) ^ k * D * (knWeight p ω *
              (if ¬ knConnSet ends ω b A then
                |Hx (knCluster ends ω b) - mH|
              else 0)) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [abs_mul, abs_of_pos (knWeight_pos hp ω)]
            by_cases hA : ¬ knConnSet ends ω b A
            · rw [ite_eq_left hA, ite_eq_left hA, abs_mul]
              have hmul := mul_le_mul_of_nonneg_right (hG_dev (knCluster ends ω b))
                (abs_nonneg (Hx (knCluster ends ω b) - mH))
              have hmul' := mul_le_mul_of_nonneg_left hmul (knWeight_pos hp ω).le
              linarith
            · rw [ite_eq_right hA, ite_eq_right hA]; simp
    have htendsto : Tendsto (fun k : ℕ => -((1 - δ) ^ k * D * C_H)) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ => (1 - δ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one h1δ_nonneg h1δ_lt
      simpa using ((hpow.mul_const D).mul_const C_H).neg
    refine le_of_tendsto htendsto (Eventually.of_forall fun k => ?_)
    have h1 := hiter k
    rw [knPiList_kappa_eq_condCov ends hp hbA bs] at h1
    have h2 := neg_le_of_abs_le (hcov_bound k)
    linarith

/-- **Corollary 4 (Blanc-Renaudie 2026):** for `a ∈ A`, `b ∉ A ∪ bs`, monotone `F`, and
`x ∉ insert b A ∪ bs`, `(π_{insert b A, bs} (κ_{a, b, A} F)) x ≤ 0`. -/
theorem kozmaNitzan_corollary4 [DecidableEq V] (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 < p e ∧ p e < 1)
    {bs : List V} (hnd : bs.Nodup) {A : Finset V} {a b : V}
    (ha : a ∈ A) (hdisj : Disjoint A bs.toFinset) (hbA : b ∉ A) (hbbs : b ∉ bs)
    (F : Finset V → ℝ) (hF : knClusterMono F)
    {x : V} (hxA : x ∉ insert b A) (hxbs : x ∉ bs) :
    knPiList ends p (insert b A) bs (knKappaCross ends p a b A F) x ≤ 0 := by
  classical
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => ⟨(hp e).1.le, (hp e).2.le⟩
  let F' : Finset V → ℝ := fun C => -knOffExp ends p C (fun ω => F (knCluster ends ω a))
  have hF' : knClusterMono F' := by
    intro C₁ C₂ hC
    unfold F' knOffExp
    have hle : knExp p (fun ω => F (knCluster ends (knMaskOff ends C₂ ω) a)) ≤
        knExp p (fun ω => F (knCluster ends (knMaskOff ends C₁ ω) a)) :=
      knExp_mono hp01 fun ω => hF _ _ (knCluster_mono (knMaskOff_antitone hC ω) a)
    linarith
  have hpos := kozmaNitzan_theorem3 ends hp bs hnd A b hdisj hbA hbbs F' hF' x hxA hxbs
  have hrel : knKappa ends p b A F' = fun y => (-1 : ℝ) * knKappaCross ends p a b A F y := by
    funext y
    rw [knKappaCross_eq_knKappa_off ends hp ha hbA]
    unfold knKappa F'
    rw [knCondCov_eq_centered_right ends hp hbA, knCondCov_eq_centered_right ends hp hbA]
    have h : (fun ω => -knOffExp ends p (knCluster ends ω b) (fun ω' => F (knCluster ends ω' a)) *
        ((if knConn ends ω y b then (1 : ℝ) else 0) -
          knCondExp ends p b A (fun ω' => if knConn ends ω' y b then 1 else 0))) =
      fun ω => (-1 : ℝ) *
        (knOffExp ends p (knCluster ends ω b) (fun ω' => F (knCluster ends ω' a)) *
          ((if knConn ends ω y b then (1 : ℝ) else 0) -
            knCondExp ends p b A (fun ω' => if knConn ends ω' y b then 1 else 0))) := by
      funext ω; ring
    rw [h, knCondExp_smul]
  rw [hrel, knPiList_smul] at hpos
  linarith

end Theorem3Proof

/-! ## E. Theorems 2 & 1 and Conjectures 1, 2, 3, 4 (Blanc-Renaudie Section 2) -/

section MainTheorems

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- `Δ_{A, a, F}(x) = 𝔼_p[(F(C_x) - F(C_a)) · 1_{x ↔ A}]`. -/
noncomputable def knDelta (ends : E → V × V) (p : E → ℝ) (A : Finset V) (a : V)
    (F : Finset V → ℝ) (x : V) : ℝ :=
  open scoped Classical in
  knExp p (fun ω =>
    if knConnSet ends ω x A then F (knCluster ends ω x) - F (knCluster ends ω a) else 0)

/-- **Theorem 2 (Blanc-Renaudie 2026):** for `p_e ∈ (0, 1)`, `a ∈ A` minimizing `𝔼[F(C_a)]`
over `A`, nodup list `bs` disjoint from `A`, monotone `F`, and `x ∉ A ∪ bs`,
`(π_{A, bs} Δ_{A, a, F}) x ≥ 0`. -/
theorem kozmaNitzan_theorem2 (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (F : Finset V → ℝ) (hF : knClusterMono F) :
    ∀ (A : Finset V) (a : V), a ∈ A →
      (∀ v ∈ A, knExp p (fun ω => F (knCluster ends ω a)) ≤
        knExp p (fun ω => F (knCluster ends ω v))) →
      ∀ (bs : List V), bs.Nodup → Disjoint A bs.toFinset →
        ∀ x : V, x ∉ A → x ∉ bs →
          0 ≤ knPiList ends p A bs (knDelta ends p A a F) x := by
  suffices ∀ n : ℕ, ∀ (A : Finset V), A.card = n → ∀ a ∈ A,
      (∀ v ∈ A, knExp p (fun ω => F (knCluster ends ω a)) ≤
        knExp p (fun ω => F (knCluster ends ω v))) →
      ∀ (bs : List V), bs.Nodup → Disjoint A bs.toFinset →
        ∀ x : V, x ∉ A → x ∉ bs →
          0 ≤ knPiList ends p A bs (knDelta ends p A a F) x from
    fun A a ha hmin bs hnd hdisj x hxA hxbs =>
      this A.card A rfl a ha hmin bs hnd hdisj x hxA hxbs
  intro n
  induction n with
  | zero =>
    intro A hcard a ha
    exact absurd ha (Finset.card_eq_zero.mp hcard ▸ Finset.notMem_empty a)
  | succ m ih =>
    intro A hcard a ha hmin bs hnd hdisj x hxA hxbs
    classical
    by_cases hm0 : m = 0
    · have hcard1 : A.card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      have hAsing : A = {a} := by
        have : a = y := Finset.mem_singleton.mp (hy ▸ ha)
        exact this ▸ hy
      have hzero : knDelta ends p A a F = fun _ => 0 := by
        funext z
        unfold knDelta
        have : (fun ω => if knConnSet ends ω z A then
            F (knCluster ends ω z) - F (knCluster ends ω a) else 0) = fun _ => 0 := by
          funext ω
          by_cases h : knConnSet ends ω z A
          · rw [ite_eq_left h]
            rw [hAsing] at h
            rcases h with ⟨w, hw, hzw⟩
            rw [Finset.mem_singleton.mp hw] at hzw
            rw [knCluster_eq_of_conn hzw, sub_self]
          · rw [ite_eq_right h]
        rw [this, knExp_const]
      have hpi0 : knPiList ends p A bs (fun _ => 0) x = 0 := by
        simpa using congrFun (knPiList_smul ends p A bs 0 (fun _ => 1)) x
      rw [hzero, hpi0]
    · have herase_ne : (A.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha, hcard]; omega
      obtain ⟨b, hb_er⟩ := herase_ne
      have hbA : b ∈ A := Finset.mem_of_mem_erase hb_er
      have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
      let A' := A.erase b
      have hcard' : A'.card = m := by rw [Finset.card_erase_of_mem hbA, hcard]; omega
      have haA' : a ∈ A' := Finset.mem_erase.mpr ⟨hba.symm, ha⟩
      have hbA' : b ∉ A' := Finset.notMem_erase b A
      have hA_eq : insert b A' = A := Finset.insert_erase hbA
      have hmin' : ∀ v ∈ A', knExp p (fun ω => F (knCluster ends ω a)) ≤
          knExp p (fun ω => F (knCluster ends ω v)) :=
        fun v hv => hmin v (Finset.mem_of_mem_erase hv)
      have hP0_pos : 0 < knProbAvoid ends p b A' := knProbAvoid_pos ends hp hbA'
      set c₀ := knExp p (fun ω => if ¬ knConnSet ends ω b A' then
        F (knCluster ends ω b) - F (knCluster ends ω a) else 0)
      have hdecomp : ∀ y : V,
          knDelta ends p A a F y =
            knDelta ends p A' a F y +
              knProbAvoid ends p b A' * (knKappa ends p b A' F y - knKappaCross ends p a b A' F y) +
              c₀ * (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') := by
        intro y
        have hstep1 : knDelta ends p A a F y =
            knDelta ends p A' a F y +
              knExp p (fun ω =>
                if knConn ends ω y b ∧ ¬ knConnSet ends ω b A' then
                  F (knCluster ends ω b) - F (knCluster ends ω a)
                else 0) := by
          unfold knDelta
          rw [← knExp_add]
          congr 1; funext ω
          have hunion : knConnSet ends ω y A ↔ knConnSet ends ω y A' ∨ knConn ends ω y b := by
            rw [← hA_eq]
            simp only [knConnSet, Finset.mem_insert]
            constructor
            · rintro ⟨z, rfl | hzA', hyz⟩
              · exact Or.inr hyz
              · exact Or.inl ⟨z, hzA', hyz⟩
            · rintro (⟨z, hzA', hyz⟩ | hyb)
              · exact ⟨z, Or.inr hzA', hyz⟩
              · exact ⟨b, Or.inl rfl, hyb⟩
          by_cases hyA' : knConnSet ends ω y A'
          · have hnot : ¬ (knConn ends ω y b ∧ ¬ knConnSet ends ω b A') := by
              rintro ⟨hyb, hnb⟩
              rcases hyA' with ⟨z, hzA', hyz⟩
              exact hnb ⟨z, hzA', knConn_trans (knConn_symm hyb) hyz⟩
            rw [ite_eq_left (hunion.mpr (Or.inl hyA')), ite_eq_left hyA', ite_eq_right hnot,
              add_zero]
          · by_cases hyb : knConn ends ω y b
            · have hnb : ¬ knConnSet ends ω b A' := by
                rintro ⟨z, hzA', hbz⟩
                exact hyA' ⟨z, hzA', knConn_trans hyb hbz⟩
              rw [ite_eq_left (hunion.mpr (Or.inr hyb)), ite_eq_right hyA', ite_eq_left ⟨hyb, hnb⟩,
                knCluster_eq_of_conn hyb, zero_add]
            · rw [ite_eq_right (by tauto), ite_eq_right hyA', ite_eq_right (fun h => hyb h.1),
                add_zero]
        rw [hstep1]
        have hcov :
            knProbAvoid ends p b A' * (knKappa ends p b A' F y - knKappaCross ends p a b A' F y) +
              c₀ * (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') =
            knExp p (fun ω =>
              if knConn ends ω y b ∧ ¬ knConnSet ends ω b A' then
                F (knCluster ends ω b) - F (knCluster ends ω a)
              else 0) := by
          unfold knKappa knKappaCross
          rw [knCondCov_eq_mul_sub ends hp hbA', knCondCov_eq_mul_sub ends hp hbA']
          have hprob_eq : knCondExp ends p b A' (fun ω => if knConn ends ω y b then 1 else 0) =
              knProbConnAvoid ends p y b A' / knProbAvoid ends p b A' := by
            unfold knCondExp knProbConnAvoid
            rw [knProb_eq_knExp]
            congr 1; congr 1; funext ω
            dsimp only
            by_cases h1 : knConn ends ω y b <;> by_cases h2 : ¬ knConnSet ends ω b A'
            · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
            · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
          have hc₀_eq : c₀ / knProbAvoid ends p b A' =
              knCondExp ends p b A' (fun ω => F (knCluster ends ω b)) -
                knCondExp ends p b A' (fun ω => F (knCluster ends ω a)) := by
            rw [← knCondExp_sub]; rfl
          rw [hprob_eq]
          have hP0_ne : knProbAvoid ends p b A' ≠ 0 := hP0_pos.ne'
          have hmul :
              knProbAvoid ends p b A' *
                (knCondExp ends p b A' (fun ω => F (knCluster ends ω b) *
                    (if knConn ends ω y b then 1 else 0)) -
                  knCondExp ends p b A' (fun ω => F (knCluster ends ω a) *
                    (if knConn ends ω y b then 1 else 0))) =
              knExp p (fun ω =>
                if knConn ends ω y b ∧ ¬ knConnSet ends ω b A' then
                  F (knCluster ends ω b) - F (knCluster ends ω a)
                else 0) := by
            rw [← knCondExp_sub]
            unfold knCondExp
            rw [mul_div_cancel₀ _ hP0_ne]
            congr 1; funext ω
            dsimp only
            by_cases h1 : knConn ends ω y b <;> by_cases h2 : ¬ knConnSet ends ω b A'
            · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]; ring
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
            · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]; ring
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
          have hcancel :
              knProbAvoid ends p b A' *
                ((knCondExp ends p b A' (fun ω => F (knCluster ends ω b)) -
                  knCondExp ends p b A' (fun ω => F (knCluster ends ω a))) *
                  (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A')) =
              c₀ * (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') := by
            rw [← hc₀_eq]; field_simp [hP0_ne]
          linarith
        linarith
      have hc₀_ge : -knDelta ends p A' a F b ≤ c₀ := by
        have htot : knDelta ends p A' a F b + c₀ =
            knExp p (fun ω => F (knCluster ends ω b)) -
              knExp p (fun ω => F (knCluster ends ω a)) := by
          unfold knDelta c₀
          rw [← knExp_add, ← knExp_sub]
          congr 1; funext ω
          by_cases h : knConnSet ends ω b A' <;> simp [h]
        linarith [hmin b hbA]
      have hdisj' : Disjoint A' bs.toFinset := hdisj.mono_left (Finset.erase_subset b A)
      have hbbs : b ∉ bs := fun h =>
        Finset.disjoint_left.mp hdisj hbA (List.mem_toFinset.mpr h)
      have hprob_pi_nonneg :
          0 ≤ knPiList ends p A bs
            (fun y => knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') x := by
        let G : Finset V → ℝ := fun C => if 2 ≤ C.card then 1 else 0
        have hG_mono : knClusterMono G := by
          intro C₁ C₂ hC
          unfold G
          have hcard_le : C₁.card ≤ C₂.card := Finset.card_le_card hC
          by_cases h1 : 2 ≤ C₁.card
          · rw [ite_eq_left h1, ite_eq_left (le_trans h1 hcard_le)]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num
        have hT3_G := kozmaNitzan_theorem3 ends hp bs hnd A' b hdisj' hbA' hbbs G hG_mono x
          (by rwa [hA_eq]) hxbs
        rw [hA_eq] at hT3_G
        set c1 := knCondExp ends p b A' (fun ω => if (knCluster ends ω b).card < 2 then 1 else 0)
        have hc1_pos : 0 < c1 := by
          unfold c1 knCondExp
          refine div_pos ?_ hP0_pos
          have hEq : knExp p (fun ω => if ¬ knConnSet ends ω b A' then
              (if (knCluster ends ω b).card < 2 then (1 : ℝ) else 0) else 0) =
            knProb p (fun ω => ¬ knConnSet ends ω b A' ∧ (knCluster ends ω b).card < 2) := by
            rw [knProb_eq_knExp]
            congr 1; funext ω
            by_cases h1 : ¬ knConnSet ends ω b A' <;>
              by_cases h2 : (knCluster ends ω b).card < 2 <;> simp [h1, h2]
          rw [hEq]
          refine knProb_pos_of_witness hp (ω₀ := fun _ => false) ⟨?_, ?_⟩
          · rintro ⟨z, hzA', hbz⟩
            rw [knConn_false_iff] at hbz
            exact hbA' (hbz ▸ hzA')
          · rw [knCluster_false, Finset.card_singleton]; norm_num
        have hcongr :
            knPiList ends p A bs (knKappa ends p b A' G) x =
              knPiList ends p A bs
                (fun y => c1 * (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A')) x := by
          apply knPiList_congr_on
          intro y hy
          have hyb : y ≠ b := by
            rintro rfl
            rcases hy with rfl | hybs
            · exact hxA hbA
            · exact hbbs hybs
          unfold knKappa
          rw [knCondCov_eq_mul_sub ends hp hbA']
          have hprod : (fun ω => G (knCluster ends ω b) * (if knConn ends ω y b then 1 else 0)) =
              fun ω => if knConn ends ω y b then 1 else 0 := by
            funext ω
            by_cases h : knConn ends ω y b
            · have hy_mem : y ∈ knCluster ends ω b := mem_knCluster.mpr (knConn_symm h)
              have hb_mem : b ∈ knCluster ends ω b := self_mem_knCluster ends ω b
              have hcard2 : 2 ≤ (knCluster ends ω b).card := by
                have hsub : ({y, b} : Finset V) ⊆ knCluster ends ω b := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact hy_mem
                  · exact Finset.mem_singleton.mp hz' ▸ hb_mem
                calc 2 = ({y, b} : Finset V).card := (Finset.card_pair hyb).symm
                  _ ≤ (knCluster ends ω b).card := Finset.card_le_card hsub
              simp [G, h, hcard2]
            · simp [h]
          have hc1_eq : 1 - knCondExp ends p b A' (fun ω => G (knCluster ends ω b)) = c1 := by
            rw [← knCondExp_const ends hp hbA' 1, ← knCondExp_sub]
            unfold c1 G
            congr 1; funext ω
            by_cases h2 : 2 ≤ (knCluster ends ω b).card
            · have hlt : ¬ (knCluster ends ω b).card < 2 := by omega
              simp [h2, hlt]
            · have hlt : (knCluster ends ω b).card < 2 := by omega
              simp [h2, hlt]
          have hprob_eq : knCondExp ends p b A' (fun ω => if knConn ends ω y b then 1 else 0) =
              knProbConnAvoid ends p y b A' / knProbAvoid ends p b A' := by
            unfold knCondExp knProbConnAvoid
            rw [knProb_eq_knExp]
            congr 1; congr 1; funext ω
            dsimp only
            by_cases h1 : knConn ends ω y b <;> by_cases h2 : ¬ knConnSet ends ω b A'
            · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
            · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
          rw [hprod, hprob_eq]
          calc
            knProbConnAvoid ends p y b A' / knProbAvoid ends p b A' -
                knCondExp ends p b A' (fun ω => G (knCluster ends ω b)) *
                  (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A')
              = (1 - knCondExp ends p b A' (fun ω => G (knCluster ends ω b))) *
                  (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') := by ring
            _ = c1 * (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') := by rw [hc1_eq]
        rw [hcongr, knPiList_smul] at hT3_G
        exact nonneg_of_mul_nonneg_right hT3_G hc1_pos
      have hkappa_nonneg :
          0 ≤ knPiList ends p A bs
            (fun y => knKappa ends p b A' F y - knKappaCross ends p a b A' F y) x := by
        rw [knPiList_sub, ← hA_eq]
        have hT3 := kozmaNitzan_theorem3 ends hp bs hnd A' b hdisj' hbA' hbbs F hF x
          (by rwa [hA_eq]) hxbs
        have hC4 := kozmaNitzan_corollary4 ends hp hnd haA' hdisj' hbA' hbbs F hF
          (by rwa [hA_eq]) hxbs
        linarith
      have hIH_step :
          0 ≤ knPiList ends p A' (b :: bs) (knDelta ends p A' a F) x := by
        apply ih A' hcard' a haA' hmin' (b :: bs) (List.nodup_cons.mpr ⟨hbbs, hnd⟩)
        · rw [List.toFinset_cons, Finset.disjoint_insert_right]
          exact ⟨hbA', hdisj'⟩
        · exact fun h => hxA (Finset.mem_of_mem_erase h)
        · rw [List.mem_cons]
          rintro (rfl | h)
          · exact hxA hbA
          · exact hxbs h
      have hIH_rew :
          knPiList ends p A' (b :: bs) (knDelta ends p A' a F) x =
            knPiList ends p A bs (knDelta ends p A' a F) x -
              knDelta ends p A' a F b *
                knPiList ends p A bs
                  (fun y => knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') x := by
        simp only [knPiList, hA_eq]
        unfold knPiStep
        rw [knPiList_sub, knPiList_smul]
      rw [show knDelta ends p A a F = fun y =>
          (knDelta ends p A' a F y +
            knProbAvoid ends p b A' * (knKappa ends p b A' F y - knKappaCross ends p a b A' F y)) +
          c₀ * (knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') from funext hdecomp]
      rw [knPiList_add, knPiList_add, knPiList_smul, knPiList_smul]
      have h3 : (-knDelta ends p A' a F b) *
          knPiList ends p A bs
            (fun y => knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') x ≤
          c₀ * knPiList ends p A bs
            (fun y => knProbConnAvoid ends p y b A' / knProbAvoid ends p b A') x :=
        mul_le_mul_of_nonneg_right hc₀_ge hprob_pi_nonneg
      have h2 : 0 ≤ knProbAvoid ends p b A' *
          knPiList ends p A bs
            (fun y => knKappa ends p b A' F y - knKappaCross ends p a b A' F y) x :=
        mul_nonneg hP0_pos.le hkappa_nonneg
      linarith

omit [DecidableEq V] in
/-- **Theorem 1 (interior weights `p_e ∈ (0, 1)`):** for any `v₀ : V`, `a ∈ A` minimizing
`𝔼[F(C_a)]` over `A`, and monotone `F`, `𝔼[F(C_{v₀}); v₀ ↔ A] ≥ 𝔼[F(C_a); v₀ ↔ A]`. -/
theorem kozmaNitzan_theorem1_open (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (v₀ : V) (A : Finset V) (a : V) (ha : a ∈ A)
    (F : Finset V → ℝ) (hF : knClusterMono F)
    (hmin : ∀ v ∈ A, knExp p (fun ω => F (knCluster ends ω a)) ≤
      knExp p (fun ω => F (knCluster ends ω v))) :
    knExp p (fun ω => open scoped Classical in
        if knConnSet ends ω v₀ A then F (knCluster ends ω a) else 0) ≤
      knExp p (fun ω => open scoped Classical in
        if knConnSet ends ω v₀ A then F (knCluster ends ω v₀) else 0) := by
  classical
  by_cases hv₀ : v₀ ∈ A
  · have htrue : ∀ ω, knConnSet ends ω v₀ A := fun ω => ⟨v₀, hv₀, knConn_refl ends ω v₀⟩
    simpa [htrue] using hmin v₀ hv₀
  · have hT2 := kozmaNitzan_theorem2 ends hp F hF A a ha hmin [] List.nodup_nil
      (by simp) v₀ hv₀ (by simp)
    simp only [knPiList, knDelta] at hT2
    have hsplit : knExp p (fun ω =>
        if knConnSet ends ω v₀ A then F (knCluster ends ω v₀) - F (knCluster ends ω a) else 0) =
      knExp p (fun ω => if knConnSet ends ω v₀ A then F (knCluster ends ω v₀) else 0) -
        knExp p (fun ω => if knConnSet ends ω v₀ A then F (knCluster ends ω a) else 0) := by
      rw [← knExp_sub]; congr 1; funext ω; split_ifs <;> ring
    linarith

/-- Continuity of `p ↦ knExp p X` on `(E → ℝ)`. -/
lemma continuous_knExp (X : (E → Bool) → ℝ) :
    Continuous (fun p : E → ℝ => knExp p X) := by
  have hsum : ∀ (S : Finset (E → Bool)) (f : (E → Bool) → (E → ℝ) → ℝ),
      (∀ ω ∈ S, Continuous (f ω)) → Continuous (fun p => ∑ ω ∈ S, f ω p) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert ω s hω ih =>
      have heq : (fun p => ∑ ω' ∈ insert ω s, f ω' p) =
          fun p => f ω p + ∑ ω' ∈ s, f ω' p := by
        funext p; exact Finset.sum_insert hω
      rw [heq]
      exact (hf ω (Finset.mem_insert_self ω s)).add
        (ih fun ω' hω' => hf ω' (Finset.mem_insert_of_mem hω'))
  have hprod : ∀ (S : Finset E) (f : E → (E → ℝ) → ℝ),
      (∀ e ∈ S, Continuous (f e)) → Continuous (fun p => ∏ e ∈ S, f e p) := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert e s he ih =>
      have heq : (fun p => ∏ e' ∈ insert e s, f e' p) =
          fun p => f e p * ∏ e' ∈ s, f e' p := by
        funext p; exact Finset.prod_insert he
      rw [heq]
      exact (hf e (Finset.mem_insert_self e s)).mul
        (ih fun e' he' => hf e' (Finset.mem_insert_of_mem he'))
  unfold knExp knWeight
  refine hsum Finset.univ _ fun ω _ => Continuous.mul ?_ continuous_const
  refine hprod Finset.univ _ fun e _ => ?_
  cases ω e
  · simp only [Bool.false_eq_true, ite_false]
    exact Continuous.sub continuous_const (continuous_apply e)
  · simp only [ite_true]
    exact continuous_apply e

omit [DecidableEq V] in
/-- **Kozma–Nitzan Theorem 1 / Conjecture 4 (arbitrary weights `p : E → [0, 1]`):**
for every finite graph `(V, E, ends)`, edge weights `p : E → [0, 1]`, vertex `v₀`, nonempty
`A : Finset V`, and monotone cluster functional `F : Finset V → ℝ`, there exists `a ∈ A`
(minimizing `𝔼[F(C_a)]` over `A`) such that
`𝔼[F(C_{v₀}); v₀ ↔ A] ≥ 𝔼[F(C_a); v₀ ↔ A]`. -/
theorem kozmaNitzan_theorem1 (ends : E → V × V) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (v₀ : V) {A : Finset V} (hA : A.Nonempty) (F : Finset V → ℝ) (hF : knClusterMono F) :
    ∃ a ∈ A,
      (∀ v ∈ A, knExp p (fun ω => F (knCluster ends ω a)) ≤
        knExp p (fun ω => F (knCluster ends ω v))) ∧
      knExp p (fun ω => open scoped Classical in
          if knConnSet ends ω v₀ A then F (knCluster ends ω a) else 0) ≤
        knExp p (fun ω => open scoped Classical in
          if knConnSet ends ω v₀ A then F (knCluster ends ω v₀) else 0) := by
  classical
  let pn : ℕ → E → ℝ := fun n e =>
    (1 - 1 / ((n : ℝ) + 2)) * p e + 1 / (2 * ((n : ℝ) + 2))
  have hpn_open : ∀ n e, 0 < pn n e ∧ pn n e < 1 := by
    intro n e
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hden]; linarith
    have h2 : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
    have hpe0 : 0 ≤ p e := (hp e).1
    have hpe1 : p e ≤ 1 := (hp e).2
    constructor
    · dsimp only [pn]; nlinarith
    · dsimp only [pn]
      have hsub : 1 - 1 / ((n : ℝ) + 2) + 1 / (2 * ((n : ℝ) + 2)) =
          1 - 1 / (2 * ((n : ℝ) + 2)) := by field_simp; ring
      nlinarith
  have hpn_tendsto : Tendsto pn atTop (nhds p) := by
    rw [tendsto_pi_nhds]
    intro e
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
          (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun n : ℕ => n + 1) := by
        funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rwa [heq]
    have hhalf : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 2))) atTop (nhds 0) := by
      have : (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 2))) =
          fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) := by
        funext n; field_simp
      rw [this]
      simpa using hinv.const_mul (1 / 2 : ℝ)
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa [pn] using (hsub.mul_const (p e)).add hhalf
  let an : ℕ → V := fun n =>
    (Finset.exists_min_image A (fun v => knExp (pn n) (fun ω => F (knCluster ends ω v))) hA).choose
  have han_mem : ∀ n, an n ∈ A := fun n =>
    (Finset.exists_min_image A (fun v => knExp (pn n) (fun ω => F (knCluster ends ω v)))
      hA).choose_spec.1
  have han_min : ∀ n, ∀ v ∈ A,
      knExp (pn n) (fun ω => F (knCluster ends ω (an n))) ≤
        knExp (pn n) (fun ω => F (knCluster ends ω v)) := fun n =>
    (Finset.exists_min_image A (fun v => knExp (pn n) (fun ω => F (knCluster ends ω v)))
      hA).choose_spec.2
  have hinf : ∃ a ∈ A, {n : ℕ | an n = a}.Infinite := by
    by_contra hfin
    push Not at hfin
    have hU : (Set.univ : Set ℕ) = ⋃ a ∈ A, {n : ℕ | an n = a} := by
      ext n; simp [han_mem n]
    have hfinU : (Set.univ : Set ℕ).Finite := by
      rw [hU]
      exact A.finite_toSet.biUnion hfin
    exact Set.infinite_univ hfinU
  obtain ⟨a, haA, haInf⟩ := hinf
  have hfreq : ∃ᶠ n in atTop, an n = a := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnS, hngt⟩ := haInf.exists_gt N
    exact ⟨n, hngt.le, hnS⟩
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hpn_sub : Tendsto (pn ∘ φ) atTop (nhds p) :=
    hpn_tendsto.comp hφ_mono.tendsto_atTop
  refine ⟨a, haA, ?_, ?_⟩
  · intro v hv
    have hlimL := ((continuous_knExp (fun ω => F (knCluster ends ω a))).tendsto p).comp hpn_sub
    have hlimR := ((continuous_knExp (fun ω => F (knCluster ends ω v))).tendsto p).comp hpn_sub
    exact le_of_tendsto_of_tendsto' hlimL hlimR fun k => by
      simpa [Function.comp_apply, hφ_eq k] using han_min (φ k) v hv
  · have hlimL := ((continuous_knExp (fun ω =>
        if knConnSet ends ω v₀ A then F (knCluster ends ω a) else 0)).tendsto p).comp hpn_sub
    have hlimR := ((continuous_knExp (fun ω =>
        if knConnSet ends ω v₀ A then F (knCluster ends ω v₀) else 0)).tendsto p).comp hpn_sub
    exact le_of_tendsto_of_tendsto' hlimL hlimR fun k => by
      have hmin_k : ∀ v ∈ A, knExp (pn (φ k)) (fun ω => F (knCluster ends ω a)) ≤
          knExp (pn (φ k)) (fun ω => F (knCluster ends ω v)) := by
        simpa [hφ_eq k] using han_min (φ k)
      exact kozmaNitzan_theorem1_open ends (hpn_open (φ k)) v₀ A a haA F hF hmin_k

end MainTheorems

section Conjectures

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]

/-- **Kozma–Nitzan strong Conjecture 2 (2024):**
for any finite graph `(V, E, ends)`, edge weights `p : E → [0, 1]`, vertices `v₀, b : V`, and
nonempty `A : Finset V`, there exists `a ∈ A` (minimizing `ℙ(a ↔ b)`) such that
`ℙ(a ↔ b, v₀ ↔ A) ≤ ℙ(v₀ ↔ b, v₀ ↔ A)`. -/
theorem kozmaNitzan_conjecture2_strong (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (v₀ b : V) {A : Finset V} (hA : A.Nonempty) :
    ∃ a ∈ A,
      (∀ v ∈ A, knProb p (fun ω => knConn ends ω a b) ≤ knProb p (fun ω => knConn ends ω v b)) ∧
      knProb p (fun ω => knConn ends ω a b ∧ knConnSet ends ω v₀ A) ≤
        knProb p (fun ω => knConn ends ω v₀ b ∧ knConnSet ends ω v₀ A) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let F : Finset V → ℝ := fun C => if b ∈ C then 1 else 0
  have hF : knClusterMono F := by
    intro C₁ C₂ hC
    unfold F
    by_cases hb : b ∈ C₁
    · rw [ite_eq_left hb, ite_eq_left (hC hb)]
    · rw [ite_eq_right hb]; split_ifs <;> norm_num
  obtain ⟨a, haA, hmin, hineq⟩ := kozmaNitzan_theorem1 ends hp v₀ hA F hF
  refine ⟨a, haA, ?_, ?_⟩
  · intro v hv
    rw [knProb_eq_knExp, knProb_eq_knExp]
    have hF_eq : ∀ u : V,
        knExp p (fun ω => F (knCluster ends ω u)) =
          knExp p (fun ω => if knConn ends ω u b then 1 else 0) := by
      intro u; congr 1; funext ω; unfold F
      by_cases hc : knConn ends ω u b
      · rw [ite_eq_left hc, ite_eq_left (mem_knCluster.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt mem_knCluster.mp hc)]
    rw [← hF_eq a, ← hF_eq v]
    exact hmin v hv
  · rw [knProb_eq_knExp, knProb_eq_knExp]
    have hEq : ∀ u : V,
        knExp p (fun ω => if knConnSet ends ω v₀ A then F (knCluster ends ω u) else 0) =
          knExp p (fun ω => if knConn ends ω u b ∧ knConnSet ends ω v₀ A then 1 else 0) := by
      intro u; congr 1; funext ω; unfold F
      by_cases h1 : knConn ends ω u b <;> by_cases h2 : knConnSet ends ω v₀ A
      · rw [ite_eq_left h2, ite_eq_left (mem_knCluster.mpr h1), ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
      · rw [ite_eq_left h2, ite_eq_right (mt mem_knCluster.mp h1), ite_eq_right (fun h => h1 h.1)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
    rwa [hEq a, hEq v₀] at hineq

/-- **Kozma–Nitzan Conjecture 1 (2024):**
for any finite graph `(V, E, ends)`, edge weights `p : E → [0, 1]`, vertices `v₀, b : V`, and
nonempty `A : Finset V`, there exists `a ∈ A` such that
`ℙ(v₀ ↔ A) · ℙ(a ↔ b) ≤ ℙ(v₀ ↔ b, v₀ ↔ A) ≤ ℙ(v₀ ↔ b)`. -/
theorem kozmaNitzan_conjecture1 (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (v₀ b : V) {A : Finset V} (hA : A.Nonempty) :
    ∃ a ∈ A,
      knProb p (fun ω => knConnSet ends ω v₀ A) * knProb p (fun ω => knConn ends ω a b) ≤
        knProb p (fun ω => knConn ends ω v₀ b ∧ knConnSet ends ω v₀ A) ∧
      knProb p (fun ω => knConnSet ends ω v₀ A) * knProb p (fun ω => knConn ends ω a b) ≤
        knProb p (fun ω => knConn ends ω v₀ b) := by
  classical
  obtain ⟨a, haA, _, hstrong⟩ := kozmaNitzan_conjecture2_strong ends hp v₀ b hA
  have hfkg :
      knProb p (fun ω => knConnSet ends ω v₀ A) * knProb p (fun ω => knConn ends ω a b) ≤
      knProb p (fun ω => knConn ends ω a b ∧ knConnSet ends ω v₀ A) := by
    rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp]
    have h := knHarris_fkg p hp
      (fun ω => if knConnSet ends ω v₀ A then (1 : ℝ) else 0)
      (fun ω => if knConn ends ω a b then (1 : ℝ) else 0)
      (fun ω₁ ω₂ hω => by
        by_cases hc : knConnSet ends ω₁ v₀ A
        · rw [ite_eq_left hc, ite_eq_left (knConnSet_mono hω hc)]
        · rw [ite_eq_right hc]; split_ifs <;> norm_num)
      (fun ω₁ ω₂ hω => by
        by_cases hc : knConn ends ω₁ a b
        · rw [ite_eq_left hc, ite_eq_left (knConn_mono hω hc)]
        · rw [ite_eq_right hc]; split_ifs <;> norm_num)
    refine h.trans (le_of_eq ?_)
    congr 1; funext ω
    by_cases h1 : knConn ends ω a b <;> by_cases h2 : knConnSet ends ω v₀ A
    · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, one_mul]
    · rw [ite_eq_right h2, zero_mul, ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_left h2, ite_eq_right h1, mul_zero, ite_eq_right (fun h => h1 h.1)]
    · rw [ite_eq_right h2, zero_mul, ite_eq_right (fun h => h2 h.2)]
  have h1 := hfkg.trans hstrong
  have h2 := knProb_mono hp (P := fun ω => knConn ends ω v₀ b ∧ knConnSet ends ω v₀ A)
    (Q := fun ω => knConn ends ω v₀ b) fun _ h => h.1
  exact ⟨a, haA, h1, h1.trans h2⟩

/-- **Failure comparison (gluing corollary of Theorem 1):**
for any finite graph `(V, E, ends)`, edge weights `p : E → [0, 1]`, vertex `v₀`, nonempty
`A : Finset V`, and target set `T : Finset V`, there exists `a ∈ A` (minimizing `ℙ(a ↔ T)`) such
that `ℙ(v₀ ↔ A ∧ v₀ ↮ T) ≤ ℙ(a ↮ T)`. In particular, if `∀ a ∈ A, 1 - ε ≤ ℙ(a ↔ T)`, then
`ℙ(v₀ ↔ A ∧ v₀ ↮ T) ≤ ε`. -/
theorem kozmaNitzan_failure_comparison (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (v₀ : V) {A : Finset V} (hA : A.Nonempty) (T : Finset V) :
    ∃ a ∈ A,
      (∀ v ∈ A, knProb p (fun ω => knConnSet ends ω a T) ≤
        knProb p (fun ω => knConnSet ends ω v T)) ∧
      knProb p (fun ω => knConnSet ends ω v₀ A ∧ ¬ knConnSet ends ω v₀ T) ≤
        knProb p (fun ω => ¬ knConnSet ends ω a T) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let F : Finset V → ℝ := fun C => if ¬ Disjoint C T then 1 else 0
  have hF : knClusterMono F := by
    intro C₁ C₂ hC
    unfold F
    by_cases h1 : ¬ Disjoint C₁ T
    · have h2 : ¬ Disjoint C₂ T := fun hd => h1 (hd.mono_left hC)
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  have hF_iff : ∀ ω u, ¬ Disjoint (knCluster ends ω u) T ↔ knConnSet ends ω u T := by
    intro ω u
    rw [Finset.not_disjoint_iff]
    constructor
    · rintro ⟨t, htC, htT⟩
      exact ⟨t, htT, mem_knCluster.mp htC⟩
    · rintro ⟨t, htT, hut⟩
      exact ⟨t, mem_knCluster.mpr hut, htT⟩
  obtain ⟨a, haA, hmin, hineq⟩ := kozmaNitzan_theorem1 ends hp v₀ hA F hF
  refine ⟨a, haA, ?_, ?_⟩
  · intro v hv
    rw [knProb_eq_knExp, knProb_eq_knExp]
    have hF_eq : ∀ u : V,
        knExp p (fun ω => F (knCluster ends ω u)) =
          knExp p (fun ω => if knConnSet ends ω u T then 1 else 0) := by
      intro u; congr 1; funext ω; unfold F
      by_cases hc : knConnSet ends ω u T
      · rw [ite_eq_left hc, ite_eq_left ((hF_iff ω u).mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt (hF_iff ω u).mp hc)]
    rw [← hF_eq a, ← hF_eq v]
    exact hmin v hv
  · have hEq : ∀ u : V,
        knExp p (fun ω => if knConnSet ends ω v₀ A then F (knCluster ends ω u) else 0) =
          knProb p (fun ω => knConnSet ends ω v₀ A ∧ knConnSet ends ω u T) := by
      intro u
      rw [knProb_eq_knExp]
      congr 1; funext ω; unfold F
      by_cases h1 : knConnSet ends ω v₀ A <;> by_cases h2 : knConnSet ends ω u T
      · rw [ite_eq_left h1, ite_eq_left ((hF_iff ω u).mpr h2), ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right (mt (hF_iff ω u).mp h2),
          ite_eq_right (fun h => h2 h.2)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    rw [hEq a, hEq v₀] at hineq
    have hsplit : ∀ u : V,
        knProb p (fun ω => knConnSet ends ω v₀ A ∧ ¬ knConnSet ends ω u T) =
          knProb p (fun ω => knConnSet ends ω v₀ A) -
            knProb p (fun ω => knConnSet ends ω v₀ A ∧ knConnSet ends ω u T) := by
      intro u
      rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp, ← knExp_sub]
      congr 1; funext ω
      by_cases h1 : knConnSet ends ω v₀ A <;> by_cases h2 : knConnSet ends ω u T
      · rw [ite_eq_right (fun h => h.2 h2), ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, sub_self]
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_right (fun h => h2 h.2), sub_zero]
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right (fun h => h1 h.1),
          sub_zero]
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right (fun h => h1 h.1),
          sub_zero]
    have hmono :
        knProb p (fun ω => knConnSet ends ω v₀ A ∧ ¬ knConnSet ends ω a T) ≤
          knProb p (fun ω => ¬ knConnSet ends ω a T) :=
      knProb_mono hp fun _ h => h.2
    linarith [hsplit v₀, hsplit a]

/-- **Uniform-bound failure comparison:** if `∀ a ∈ A, 1 - ε ≤ ℙ(a ↔ T)`, then
`ℙ(v₀ ↔ A ∧ v₀ ↮ T) ≤ ε`. -/
theorem kozmaNitzan_failure_comparison_of_le (ends : E → V × V) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (v₀ : V) {A : Finset V} (hA : A.Nonempty) (T : Finset V)
    {ε : ℝ} (hε : ∀ a ∈ A, 1 - ε ≤ knProb p (fun ω => knConnSet ends ω a T)) :
    knProb p (fun ω => knConnSet ends ω v₀ A ∧ ¬ knConnSet ends ω v₀ T) ≤ ε := by
  classical
  obtain ⟨a, haA, _, hle⟩ := kozmaNitzan_failure_comparison ends hp v₀ hA T
  have hcompl : knProb p (fun ω => ¬ knConnSet ends ω a T) =
      1 - knProb p (fun ω => knConnSet ends ω a T) := by
    calc knProb p (fun ω => ¬ knConnSet ends ω a T)
        = knExp p (fun ω => (1 : ℝ) - if knConnSet ends ω a T then 1 else 0) := by
          rw [knProb_eq_knExp]
          congr 1; funext ω
          by_cases h : knConnSet ends ω a T
          · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, sub_self]
          · rw [ite_eq_left h, ite_eq_right h, sub_zero]
      _ = 1 - knProb p (fun ω => knConnSet ends ω a T) := by
          rw [knExp_sub, knExp_const, knProb_eq_knExp]
  linarith [hε a haA]

end Conjectures

end Percolation
end StatMech
