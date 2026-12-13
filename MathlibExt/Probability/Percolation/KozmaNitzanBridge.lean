/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.KozmaNitzanInequality
public import MathlibExt.Probability.Percolation.GrimmettMarstrandFaceGrowth
public import MathlibExt.Probability.Percolation.BarskyGrimmettNewman
public import MathlibExt.Probability.Percolation.ConnectionsInsideSet

/-!
# Finite-graph Bernoulli bridge and orthant-face seed reach for Kozma–Nitzan renormalization

This module connects the finite-graph Bernoulli expectation/probability API of
`KozmaNitzanInequality.lean` (`knProb`, `knExp`, `knConn`, `knConnSet`) to the infinite-volume
hypercubic bond percolation measure (`bernoulliProductMeasure`, `withinConnEvent`) and proves the
orthant-face seed-reach and two-scale continuity-drop lemmas needed by the Kozma–Nitzan
renormalization proof of `θ_d(p_c(d)) = 0`.

## Main results

* **Section A (Conditioning, Markov, and Binomial Chebyshev for `knProb`):**
  * `StatMech.Percolation.knFix`, `knSubWeight`, `knExp_eq_sum_fix`, `knProb_eq_sum_fix`:
    exact disintegration of `knExp`/`knProb` over any finite subset of edges `S`.
  * `StatMech.Percolation.knProb_cond_le`: bounding a joint probability by a conditional bound
    across all realizations on `S`.
  * `StatMech.Percolation.knProb_sub_markov_fix`: Markov bound for the event that a conditional
    probability given `S` exceeds a threshold `τ`.
  * `StatMech.Percolation.knProb_binomial_chebyshev`: Chebyshev lower-tail bound `≤ 4 / (|I| c)`
    for a sum of independent equal-probability events on pairwise disjoint edge supports.
  * `StatMech.Percolation.knProb_comp_embedding`: invariance of `knProb` under edge embeddings
    preserving edge weights.
* **Section B (Hypercubic lattice finite-graph bridge):**
  * `StatMech.Percolation.latEdges`, `latEnds`, `knConn_latEnds_iff_withinConn`: exact
    identification between finite-graph `knConn` and `withinConnEvent` on any finite `V ⊆ ℤ^d`.
  * `StatMech.Percolation.realProb_eq_knProb_of_dependsOn`: exact identity between
    `bernoulliProductMeasure.real` of a cylinder event on `F` and `knProb`.
* **Section C (Orthant-face seed reach and two-scale continuity drop):**
  * `StatMech.Percolation.orthantFace`, `orthantAut`, `orthantReachEvent`: hyperoctahedral
    symmetry of the `d · 2^{d+1}` orthant-faces of `∂B(ℓ)`.
  * `StatMech.Percolation.exists_seed_orthantFace_reach`: when `θ_d(p₀) > 0`, a single seed box
    `B(m)` reaches every orthant-face of `∂B(ℓ)` (for all `ℓ ≥ m`) with probability `> 1 - γ / 2`.
  * `StatMech.Percolation.exists_lt_two_scale_orthantFace_reach`: polynomial cylinder continuity
    drops `p₀` to a single `q ∈ [p₀ / 2, p₀)` simultaneously for scales `{r, 2 * r}` and all
    orthant-faces `(i, s, σ)`.
  * `StatMech.Percolation.knProb_translated_orthantReach_ge`: lower bound for shifted
    orthant-face connectivity inside any finite lattice subgraph `(V, F)` with fresh weights `q`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace

/-! ## A. Conditioning, Markov, embedding invariance, and Binomial Chebyshev for `knProb` -/

section FiniteProductTools

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma knProb_compl (p : E → ℝ) (P : (E → Bool) → Prop) :
    knProb p (fun ω => ¬ P ω) = 1 - knProb p P := by
  classical
  rw [knProb_eq_knExp, knProb_eq_knExp]
  calc knExp p (fun ω => if ¬ P ω then (1 : ℝ) else 0)
      = knExp p (fun ω => (1 : ℝ) - if P ω then 1 else 0) := by
          congr 1; funext ω; by_cases h : P ω <;> simp [h]
    _ = 1 - knExp p (fun ω => if P ω then (1 : ℝ) else 0) := by
          rw [knExp_sub, knExp_const]

lemma knProb_or_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (P Q : (E → Bool) → Prop) :
    knProb p (fun ω => P ω ∨ Q ω) ≤ knProb p P + knProb p Q := by
  classical
  rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp, ← knExp_add]
  refine knExp_mono hp fun ω => ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

lemma knProb_bexists_le {ι : Type*} {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (I : Finset ι) (P : ι → (E → Bool) → Prop) :
    knProb p (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, knProb p (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, knProb_eq_knExp]
    have h0 : (fun ω : E → Bool => if ∃ i ∈ (∅ : Finset ι), P i ω then (1 : ℝ) else 0) =
        fun _ => 0 := by funext ω; simp
    rw [h0, knExp_const]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : knProb p (fun ω => ∃ i ∈ insert a s, P i ω) ≤
        knProb p (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) :=
      knProb_mono hp fun ω ⟨i, hi, hPi⟩ => by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hPi
        · exact Or.inr ⟨i, his, hPi⟩
    have hor := knProb_or_le hp (P a) (fun ω => ∃ i ∈ s, P i ω)
    linarith

lemma knProb_and_of_disjoint_dep (p : E → ℝ) (Q : E → Prop)
    (P₁ P₂ : (E → Bool) → Prop)
    (h1 : ∀ ω₁ ω₂, (∀ e, Q e → ω₁ e = ω₂ e) → (P₁ ω₁ ↔ P₁ ω₂))
    (h2 : ∀ ω₁ ω₂, (∀ e, ¬ Q e → ω₁ e = ω₂ e) → (P₂ ω₁ ↔ P₂ ω₂)) :
    knProb p (fun ω => P₁ ω ∧ P₂ ω) = knProb p P₁ * knProb p P₂ := by
  classical
  rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp]
  have hprod :
      (fun ω => if P₁ ω ∧ P₂ ω then (1 : ℝ) else 0) =
        (fun ω => (if P₁ ω then (1 : ℝ) else 0) * (if P₂ ω then 1 else 0)) := by
    funext ω
    by_cases hp1 : P₁ ω <;> by_cases hp2 : P₂ ω <;> simp [hp1, hp2]
  rw [hprod]
  refine knExp_mul_of_disjoint_dep p Q _ _ ?_ ?_
  · intro ω₁ ω₂ hEq; simp only [h1 ω₁ ω₂ hEq]
  · intro ω₁ ω₂ hEq; simp only [h2 ω₁ ω₂ hEq]

lemma knProb_single_true (p : E → ℝ) (e₀ : E) :
    knProb p (fun ω => ω e₀ = true) = p e₀ := by
  classical
  rw [knProb_eq_knExp]
  let E' := {e : E // e ≠ e₀}
  let eSplit : (E → Bool) ≃ Bool × (E' → Bool) :=
    { toFun := fun ω => (ω e₀, fun e => ω e.1)
      invFun := fun pair e => if h : e = e₀ then pair.1 else pair.2 ⟨e, h⟩
      left_inv := fun ω => by funext e; by_cases h : e = e₀ <;> simp [h]
      right_inv := fun ⟨b, ω'⟩ => by
        ext
        · simp
        · rename_i e; simp [e.2] }
  let p' : E' → ℝ := fun e => p e.1
  have hw : ∀ b ω', knWeight p (eSplit.symm (b, ω')) =
      (if b then p e₀ else 1 - p e₀) * knWeight p' ω' := by
    intro b ω'
    unfold knWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have h1 : (if eSplit.symm (b, ω') e₀ then p e₀ else 1 - p e₀) =
        (if b then p e₀ else 1 - p e₀) := by simp [eSplit]
    rw [h1]
    congr 1
    refine Finset.prod_bij (fun e he => ⟨e, (Finset.mem_erase.mp he).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩, rfl⟩)
      (fun e he => ?_)
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    simp [eSplit, hne, p']
  unfold knExp
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have ht : ∀ ω', (if eSplit.symm (true, ω') e₀ = true then (1 : ℝ) else 0) = 1 := by
    intro ω'; simp [eSplit]
  have hf : ∀ ω', (if eSplit.symm (false, ω') e₀ = true then (1 : ℝ) else 0) = 0 := by
    intro ω'; simp [eSplit]
  simp_rw [hw, ht, hf, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum, knWeight_sum_eq_one, mul_one]

lemma knProb_single_false (p : E → ℝ) (e₀ : E) :
    knProb p (fun ω => ω e₀ = false) = 1 - p e₀ := by
  have heq : (fun ω : E → Bool => ω e₀ = false) = (fun ω => ¬ ω e₀ = true) := by
    funext ω; cases ω e₀ <;> simp
  rw [heq, knProb_compl, knProb_single_true]

lemma knProb_allOpen (p : E → ℝ) (S : Finset E) :
    knProb p (fun ω => ∀ e ∈ S, ω e = true) = ∏ e ∈ S, p e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, knProb_eq_knExp]
    have h1 : (fun ω : E → Bool => if ∀ e ∈ (∅ : Finset E), ω e = true then (1 : ℝ) else 0) =
        fun _ => 1 := by funext ω; simp
    rw [h1, knExp_const]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have heq : (fun ω : E → Bool => ∀ e ∈ insert a s, ω e = true) =
        (fun ω => ω a = true ∧ ∀ e ∈ s, ω e = true) := by
      funext ω; simp
    rw [heq, knProb_and_of_disjoint_dep p (· = a) _ _
      (fun ω₁ ω₂ h => by rw [h a rfl])
      (fun ω₁ ω₂ h => forall₂_congr fun e he => by
        have hne : e ≠ a := fun hEq => ha (hEq ▸ he)
        rw [h e hne]),
      knProb_single_true, ih]

lemma knProb_allClosed (p : E → ℝ) (S : Finset E) :
    knProb p (fun ω => ∀ e ∈ S, ω e = false) = ∏ e ∈ S, (1 - p e) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, knProb_eq_knExp]
    have h1 : (fun ω : E → Bool => if ∀ e ∈ (∅ : Finset E), ω e = false then (1 : ℝ) else 0) =
        fun _ => 1 := by funext ω; simp
    rw [h1, knExp_const]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have heq : (fun ω : E → Bool => ∀ e ∈ insert a s, ω e = false) =
        (fun ω => ω a = false ∧ ∀ e ∈ s, ω e = false) := by
      funext ω; simp
    rw [heq, knProb_and_of_disjoint_dep p (· = a) _ _
      (fun ω₁ ω₂ h => by rw [h a rfl])
      (fun ω₁ ω₂ h => forall₂_congr fun e he => by
        have hne : e ≠ a := fun hEq => ha (hEq ▸ he)
        rw [h e hne]),
      knProb_single_false, ih]

end FiniteProductTools

section FixSubWeight

variable {E : Type*}

/-- Product Bernoulli weight of a partial configuration `η` on a subset of edges `S`. -/
def knSubWeight (S : Finset E) (p : E → ℝ) (η : ↥S → Bool) : ℝ :=
  ∏ e : ↥S, if η e then p e.1 else 1 - p e.1

lemma knSubWeight_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (S : Finset E) (η : ↥S → Bool) :
    0 ≤ knSubWeight S p η := by
  apply Finset.prod_nonneg
  intro e _
  cases η e <;> simp [(hp e.1).1, sub_nonneg.mpr (hp e.1).2]

variable [DecidableEq E]

/-- Edge-probability vector obtained by fixing the edges in `S` to deterministic states `η`. -/
def knFix (S : Finset E) (η : ↥S → Bool) (p : E → ℝ) : E → ℝ :=
  fun e => if h : e ∈ S then (if η ⟨e, h⟩ then 1 else 0) else p e

/-- Configuration equal to `η` on `S` and `ω` outside `S`. -/
def knExtend (S : Finset E) (η : ↥S → Bool) (ω : E → Bool) : E → Bool :=
  fun e => if h : e ∈ S then η ⟨e, h⟩ else ω e

lemma knFix_bounds {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (S : Finset E) (η : ↥S → Bool) :
    ∀ e, 0 ≤ knFix S η p e ∧ knFix S η p e ≤ 1 := by
  intro e
  unfold knFix
  by_cases h : e ∈ S
  · simp only [h, ↓reduceDIte]
    cases η ⟨e, h⟩ <;> norm_num
  · simp only [h, ↓reduceDIte]
    exact hp e

lemma knSubWeight_sum_eq_one (S : Finset E) (p : E → ℝ) :
    ∑ η : ↥S → Bool, knSubWeight S p η = 1 := by
  simpa [knSubWeight, knWeight] using knWeight_sum_eq_one (fun e : ↥S => p e.1)

end FixSubWeight

section ConditioningAndChebyshev

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma knProd_split_finset (S : Finset E) (f : E → ℝ) :
    (∏ e : E, f e) = (∏ e : ↥S, f e.1) * (∏ e : {e : E // e ∉ S}, f e.1) := by
  classical
  have h1 : (∏ e : ↥S, f e.1) = ∏ e ∈ S, f e := Finset.prod_coe_sort S f
  have h2 : (∏ e : {e : E // e ∉ S}, f e.1) = ∏ e ∈ Sᶜ, f e := by
    rw [← Finset.prod_subtype (s := Sᶜ) (p := fun e => e ∉ S) (fun _ => Finset.mem_compl) f]
  rw [h1, h2, Finset.prod_mul_prod_compl]

lemma knWeight_fix_eq_zero_of_ne (S : Finset E) (η : ↥S → Bool) (p : E → ℝ)
    {ω : E → Bool} {e₀ : ↥S} (hne : ω e₀.1 ≠ η e₀) :
    knWeight (knFix S η p) ω = 0 := by
  unfold knWeight
  apply Finset.prod_eq_zero (Finset.mem_univ e₀.1)
  unfold knFix
  simp only [e₀.2, ↓reduceDIte]
  cases h1 : ω e₀.1 <;> cases h2 : η e₀ <;> simp [h1, h2] at hne ⊢

lemma knExp_fix_congr (S : Finset E) (η : ↥S → Bool) (p : E → ℝ)
    {X Y : (E → Bool) → ℝ}
    (hXY : ∀ ω, (∀ e : ↥S, ω e.1 = η e) → X ω = Y ω) :
    knExp (knFix S η p) X = knExp (knFix S η p) Y := by
  unfold knExp
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hmatch : ∀ e : ↥S, ω e.1 = η e
  · rw [hXY ω hmatch]
  · push Not at hmatch
    rcases hmatch with ⟨e₀, hne⟩
    rw [knWeight_fix_eq_zero_of_ne S η p hne, zero_mul, zero_mul]

lemma knProb_fix_congr (S : Finset E) (η : ↥S → Bool) (p : E → ℝ)
    {P Q : (E → Bool) → Prop}
    (hPQ : ∀ ω, (∀ e : ↥S, ω e.1 = η e) → (P ω ↔ Q ω)) :
    knProb (knFix S η p) P = knProb (knFix S η p) Q := by
  classical
  rw [knProb_eq_knExp, knProb_eq_knExp]
  refine knExp_fix_congr S η p fun ω hω => ?_
  simp only [hPQ ω hω]

/-- Exact disintegration of `knExp p X` over the edges in `S`. -/
theorem knExp_eq_sum_fix (S : Finset E) (p : E → ℝ) (X : (E → Bool) → ℝ) :
    knExp p X = ∑ η : ↥S → Bool, knSubWeight S p η * knExp (knFix S η p) X := by
  classical
  let eSplit : (E → Bool) ≃ (↥S → Bool) × ({e : E // e ∉ S} → Bool) :=
    { toFun := fun ω => (fun e => ω e.1, fun e => ω e.1)
      invFun := fun pair e => if h : e ∈ S then pair.1 ⟨e, h⟩ else pair.2 ⟨e, h⟩
      left_inv := fun ω => by funext e; by_cases h : e ∈ S <;> simp [h]
      right_inv := fun ⟨η, ζ⟩ => by ext ⟨e, h⟩ <;> simp [h] }
  let wCompl : ({e : E // e ∉ S} → Bool) → ℝ :=
    fun ζ => ∏ e : {e : E // e ∉ S}, if ζ e then p e.1 else 1 - p e.1
  have hw_full : ∀ η ζ, knWeight p (eSplit.symm (η, ζ)) = knSubWeight S p η * wCompl ζ := by
    intro η ζ
    unfold knWeight knSubWeight wCompl
    rw [knProd_split_finset S]
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_; simp [eSplit, e.2]
    · refine Finset.prod_congr rfl fun e _ => ?_; simp [eSplit, e.2]
  have hexp_fix : ∀ η : ↥S → Bool,
      knExp (knFix S η p) X = ∑ ζ : {e : E // e ∉ S} → Bool, wCompl ζ * X (eSplit.symm (η, ζ)) := by
    intro η
    unfold knExp
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hzero : ∀ η' : ↥S → Bool, η' ≠ η →
        ∑ ζ : {e : E // e ∉ S} → Bool,
          knWeight (knFix S η p) (eSplit.symm (η', ζ)) * X (eSplit.symm (η', ζ)) = 0 := by
      intro η' hne
      have hex : ∃ e : ↥S, η' e ≠ η e := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨e₀, he₀⟩
      refine Finset.sum_eq_zero fun ζ _ => ?_
      have hne' : eSplit.symm (η', ζ) e₀.1 ≠ η e₀ := by simpa [eSplit, e₀.2] using he₀
      rw [knWeight_fix_eq_zero_of_ne S η p hne', zero_mul]
    rw [Finset.sum_eq_single η (fun η' _ hne => hzero η' hne)
      (fun h => (h (Finset.mem_univ _)).elim)]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    congr 1
    unfold knWeight wCompl
    rw [knProd_split_finset S]
    have h1 :
        (∏ e : ↥S, if eSplit.symm (η, ζ) e.1 then knFix S η p e.1
          else 1 - knFix S η p e.1) = 1 := by
      apply Finset.prod_eq_one
      intro e _
      simp only [eSplit, Equiv.coe_fn_symm_mk, e.2, ↓reduceDIte, knFix]
      cases η e <;> norm_num
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [eSplit, e.2, knFix]
  calc knExp p X
      = ∑ ω : E → Bool, knWeight p ω * X ω := rfl
    _ = ∑ η : ↥S → Bool, ∑ ζ : {e : E // e ∉ S} → Bool,
          knWeight p (eSplit.symm (η, ζ)) * X (eSplit.symm (η, ζ)) := by
          rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    _ = ∑ η : ↥S → Bool, knSubWeight S p η * knExp (knFix S η p) X := by
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [hexp_fix η, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ζ _ => ?_
          rw [hw_full η ζ, mul_assoc]

/-- Exact disintegration of `knProb p P` over the edges in `S`. -/
theorem knProb_eq_sum_fix (S : Finset E) (p : E → ℝ) (P : (E → Bool) → Prop) :
    knProb p P = ∑ η : ↥S → Bool, knSubWeight S p η * knProb (knFix S η p) P := by
  classical
  simp_rw [knProb_eq_knExp]
  exact knExp_eq_sum_fix S p _

lemma knProb_and_fix_eq_sum (S : Finset E) (p : E → ℝ)
    (A : (↥S → Bool) → Prop) [DecidablePred A] (B : (E → Bool) → Prop) :
    knProb p (fun ω => A (fun e => ω e.1) ∧ B ω) =
      ∑ η : ↥S → Bool, if A η then knSubWeight S p η * knProb (knFix S η p) B else 0 := by
  classical
  rw [knProb_eq_sum_fix S p]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hA : A η
  · rw [ite_eq_left hA]
    congr 1
    exact knProb_fix_congr S η p fun ω hω => by
      have hfun : (fun e : ↥S => ω e.1) = η := funext hω
      rw [hfun]; exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
  · rw [ite_eq_right hA]
    have hzero : knProb (knFix S η p) (fun ω => A (fun e => ω e.1) ∧ B ω) = 0 := by
      have hfalse := knProb_fix_congr S η p
        (P := fun ω => A (fun e => ω e.1) ∧ B ω) (Q := fun _ => False) fun ω hω => by
          have hfun : (fun e : ↥S => ω e.1) = η := funext hω
          rw [hfun]; exact ⟨fun h => hA h.1, False.elim⟩
      rw [hfalse, knProb_eq_knExp]
      simp [knExp_const]
    rw [hzero, mul_zero]

lemma knProb_of_sub_eq_sum (S : Finset E) (p : E → ℝ)
    (A : (↥S → Bool) → Prop) [DecidablePred A] :
    knProb p (fun ω => A (fun e => ω e.1)) =
      ∑ η : ↥S → Bool, if A η then knSubWeight S p η else 0 := by
  classical
  have h := knProb_and_fix_eq_sum S p A (fun _ => True)
  have htriv : (fun ω : E → Bool => A (fun e => ω e.1) ∧ True) =
      (fun ω => A (fun e => ω e.1)) := by funext ω; simp
  have h1 : ∀ η : ↥S → Bool, knProb (knFix S η p) (fun _ => True) = 1 := fun η => by
    rw [knProb_eq_knExp]; simp [knExp_const]
  simpa only [htriv, h1, mul_one] using h

/-- Conditioning bound: if `knProb (knFix S η p) B ≤ c` whenever `A η`, then
`knProb p (A ∧ B) ≤ c * knProb p A` (and hence `≤ c` when `0 ≤ c`). -/
theorem knProb_cond_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (S : Finset E) (A : (↥S → Bool) → Prop) (B : (E → Bool) → Prop) (c : ℝ)
    (hB : ∀ η : ↥S → Bool, A η → knProb (knFix S η p) B ≤ c) :
    knProb p (fun ω => A (fun e => ω e.1) ∧ B ω) ≤
      c * knProb p (fun ω => A (fun e => ω e.1)) := by
  classical
  rw [knProb_and_fix_eq_sum S p A B, knProb_of_sub_eq_sum S p A, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hA : A η
  · rw [ite_eq_left hA, ite_eq_left hA, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hB η hA) (knSubWeight_nonneg hp S η)
  · rw [ite_eq_right hA, ite_eq_right hA, mul_zero]

/-- Markov inequality for a conditional probability given edges `S`. -/
theorem knProb_sub_markov_fix {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (S : Finset E) (A : (↥S → Bool) → Prop) (B : (E → Bool) → Prop) {τ : ℝ} :
    τ * knProb p (fun ω => A (fun e => ω e.1) ∧ τ < knProb (knFix S (fun e => ω e.1) p) B) ≤
      knProb p (fun ω => A (fun e => ω e.1) ∧ B ω) := by
  classical
  rw [knProb_of_sub_eq_sum S p (fun η => A η ∧ τ < knProb (knFix S η p) B),
    knProb_and_fix_eq_sum S p A B, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hA : A η
  · rw [ite_eq_left hA]
    by_cases hgt : τ < knProb (knFix S η p) B
    · rw [ite_eq_left ⟨hA, hgt⟩, mul_comm τ]
      exact mul_le_mul_of_nonneg_left hgt.le (knSubWeight_nonneg hp S η)
    · rw [ite_eq_right (fun h => hgt h.2), mul_zero]
      exact mul_nonneg (knSubWeight_nonneg hp S η) (knProb_nonneg (knFix_bounds hp S η) B)
  · rw [ite_eq_right (fun h => hA h.1), ite_eq_right hA, mul_zero]

lemma knProb_fix_of_dependsOn_compl (S : Finset E) (η : ↥S → Bool) (p : E → ℝ)
    (P : (E → Bool) → Prop)
    (hP : ∀ ω₁ ω₂, (∀ e, e ∉ S → ω₁ e = ω₂ e) → (P ω₁ ↔ P ω₂)) :
    knProb (knFix S η p) P = knProb p P := by
  classical
  have hconst : ∀ η' : ↥S → Bool, knProb (knFix S η' p) P = knProb (knFix S η p) P := by
    intro η'
    let eSplit : (E → Bool) ≃ (↥S → Bool) × ({e : E // e ∉ S} → Bool) :=
      { toFun := fun ω => (fun e => ω e.1, fun e => ω e.1)
        invFun := fun pair e => if h : e ∈ S then pair.1 ⟨e, h⟩ else pair.2 ⟨e, h⟩
        left_inv := fun ω => by funext e; by_cases h : e ∈ S <;> simp [h]
        right_inv := fun ⟨a, b⟩ => by ext ⟨e, h⟩ <;> simp [h] }
    have hcalc : ∀ η₀ : ↥S → Bool, knProb (knFix S η₀ p) P =
        ∑ ζ : {e : E // e ∉ S} → Bool,
          (∏ e : {e : E // e ∉ S}, if ζ e then p e.1 else 1 - p e.1) *
            (if P (eSplit.symm (η, ζ)) then (1 : ℝ) else 0) := by
      intro η₀
      rw [knProb_eq_knExp]
      unfold knExp
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single η₀]
      · refine Finset.sum_congr rfl fun ζ _ => ?_
        have hPeq : P (eSplit.symm (η₀, ζ)) ↔ P (eSplit.symm (η, ζ)) :=
          hP _ _ fun e he => by simp [eSplit, he]
        simp only [hPeq]
        congr 1
        unfold knWeight
        rw [knProd_split_finset S]
        have h1 : (∏ e : ↥S, if eSplit.symm (η₀, ζ) e.1 then knFix S η₀ p e.1
            else 1 - knFix S η₀ p e.1) = 1 := by
          apply Finset.prod_eq_one; intro e _
          simp only [eSplit, Equiv.coe_fn_symm_mk, e.2, ↓reduceDIte, knFix]
          cases η₀ e <;> norm_num
        rw [h1, one_mul]
        refine Finset.prod_congr rfl fun e _ => ?_; simp [eSplit, e.2, knFix]
      · intro η₁ _ hne
        have hex : ∃ e : ↥S, η₁ e ≠ η₀ e := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨e₀, he₀⟩
        refine Finset.sum_eq_zero fun ζ _ => ?_
        have hne' : eSplit.symm (η₁, ζ) e₀.1 ≠ η₀ e₀ := by simpa [eSplit, e₀.2] using he₀
        rw [knWeight_fix_eq_zero_of_ne S η₀ p hne', zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcalc η', hcalc η]
  rw [knProb_eq_sum_fix S p P]
  simp_rw [hconst, ← Finset.sum_mul, knSubWeight_sum_eq_one, one_mul]

/-- Markov inequality for nonnegative random variables under `knExp`. -/
theorem knMarkov {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (X : (E → Bool) → ℝ) (hX : ∀ ω, 0 ≤ X ω) (t : ℝ) :
    t * knProb p (fun ω => t ≤ X ω) ≤ knExp p X := by
  classical
  rw [knProb_eq_knExp, ← knExp_smul]
  refine knExp_mono hp fun ω => ?_
  by_cases h : t ≤ X ω
  · simp [h]
  · simp [h, hX ω]

/-- **Binomial Chebyshev lower-tail inequality for `knProb`:**
if `A i` (`i ∈ I`) depend on pairwise disjoint finite edge sets `F i` and all have probability `c`,
then `ℙ(|{i ∈ I : A i}| < |I| c / 2) ≤ 4 / (|I| c)`. -/
theorem knProb_binomial_chebyshev {ι : Type*}
    {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (I : Finset ι) (F : ι → Finset E) (A : ι → (E → Bool) → Prop)
    [∀ i ω, Decidable (A i ω)] (c : ℝ)
    (hdisj : Set.Pairwise (I : Set ι) fun i j => Disjoint (F i) (F j))
    (hdep : ∀ i ∈ I, ∀ ω₁ ω₂, (∀ e ∈ F i, ω₁ e = ω₂ e) → (A i ω₁ ↔ A i ω₂))
    (hprob : ∀ i ∈ I, knProb p (A i) = c)
    (hcpos : 0 < c) (hIpos : 0 < I.card) :
    knProb p (fun ω => ((I.filter fun i => A i ω).card : ℝ) < ((I.card : ℝ) * c) / 2) ≤
      4 / ((I.card : ℝ) * c) := by
  classical
  set μ : ℝ := (I.card : ℝ) * c
  have hμpos : 0 < μ := mul_pos (Nat.cast_pos.mpr hIpos) hcpos
  have hc_le_one : c ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hIpos
    rw [← hprob i₀ hi₀]
    exact knProb_le_one hp _
  let X : ι → (E → Bool) → ℝ := fun i ω => (if A i ω then (1 : ℝ) else 0) - c
  let S : (E → Bool) → ℝ := fun ω => ∑ i ∈ I, X i ω
  have hS_eq : ∀ ω, S ω = ((I.filter fun i => A i ω).card : ℝ) - μ := by
    intro ω
    dsimp only [S, X, μ]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  have hEX0 : ∀ i ∈ I, knExp p (X i) = 0 := by
    intro i hi
    dsimp only [X]
    rw [knExp_sub, knExp_const, ← knProb_eq_knExp, hprob i hi, sub_self]
  have hEXsq : ∀ i ∈ I, knExp p (fun ω => X i ω * X i ω) = c * (1 - c) := by
    intro i hi
    have hpt : ∀ ω, X i ω * X i ω =
        (1 - 2 * c) * (if A i ω then (1 : ℝ) else 0) + c ^ 2 := by
      intro ω; dsimp only [X]
      by_cases h : A i ω <;> simp [h] <;> ring
    simp_rw [hpt]
    rw [knExp_add, knExp_smul, knExp_const, ← knProb_eq_knExp, hprob i hi]
    ring
  have hEXcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → knExp p (fun ω => X i ω * X j ω) = 0 := by
    intro i hi j hj hij
    have hd : Disjoint (F i) (F j) := hdisj hi hj hij
    have hmul := knExp_mul_of_disjoint_dep p (fun e => e ∈ F i) (X i) (X j)
      (fun ω₁ ω₂ h => by
        dsimp only [X]; simp only [hdep i hi ω₁ ω₂ h])
      (fun ω₁ ω₂ h => by
        dsimp only [X]
        have hFj : ∀ e ∈ F j, ω₁ e = ω₂ e := fun e he => h e (Finset.disjoint_right.mp hd he)
        simp only [hdep j hj ω₁ ω₂ hFj])
    rw [hmul, hEX0 i hi, zero_mul]
  have hVar : knExp p (fun ω => (S ω) ^ 2) = μ * (1 - c) := by
    have hsq : ∀ ω, (S ω) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, X i ω * X j ω := by
      intro ω; dsimp only [S]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [knExp_sum]
    calc ∑ i ∈ I, knExp p (fun ω => ∑ j ∈ I, X i ω * X j ω)
        = ∑ i ∈ I, ∑ j ∈ I, knExp p (fun ω => X i ω * X j ω) :=
            Finset.sum_congr rfl fun i _ => knExp_sum p I _
      _ = ∑ i ∈ I, knExp p (fun ω => X i ω * X i ω) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_eq_single i (fun j hj hne => hEXcross i hi j hj hne.symm)
              (fun h => (h hi).elim)]
      _ = ∑ _i ∈ I, c * (1 - c) := Finset.sum_congr rfl fun i hi => hEXsq i hi
      _ = μ * (1 - c) := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [μ]; ring
  have hVar_le : knExp p (fun ω => (S ω) ^ 2) ≤ μ := by
    rw [hVar]
    nlinarith
  have hmarkov := knMarkov hp (fun ω => (S ω) ^ 2) (fun ω => sq_nonneg _) ((μ / 2) ^ 2)
  have hmono : knProb p (fun ω => ((I.filter fun i => A i ω).card : ℝ) < μ / 2) ≤
      knProb p (fun ω => (μ / 2) ^ 2 ≤ (S ω) ^ 2) := by
    refine knProb_mono hp fun ω hlt => ?_
    rw [hS_eq ω]
    nlinarith
  have hbound : (μ / 2) ^ 2 *
      knProb p (fun ω => ((I.filter fun i => A i ω).card : ℝ) < μ / 2) ≤ μ := by
    have h1 := mul_le_mul_of_nonneg_left hmono (sq_nonneg (μ / 2))
    exact h1.trans (hmarkov.trans hVar_le)
  rw [le_div_iff₀ hμpos]
  nlinarith

/-- Invariance of `knProb` under an edge-set embedding preserving edge probabilities. -/
theorem knProb_comp_embedding {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    (ι : E₁ ↪ E₂) (p₁ : E₁ → ℝ) (p₂ : E₂ → ℝ) (hp : ∀ e₁, p₂ (ι e₁) = p₁ e₁)
    (P : (E₁ → Bool) → Prop) :
    knProb p₂ (fun ω₂ => P (fun e₁ => ω₂ (ι e₁))) = knProb p₁ P := by
  classical
  let S : Finset E₂ := Finset.univ.map ι
  let eqv : E₁ ≃ ↥S :=
    { toFun := fun e₁ => ⟨ι e₁, Finset.mem_map.mpr ⟨e₁, Finset.mem_univ _, rfl⟩⟩
      invFun := fun e₂ => (Finset.mem_map.mp e₂.2).choose
      left_inv := fun e₁ => by
        have hmem : ι e₁ ∈ S := Finset.mem_map.mpr ⟨e₁, Finset.mem_univ e₁, rfl⟩
        exact ι.injective (Finset.mem_map.mp hmem).choose_spec.2
      right_inv := fun e₂ => by
        ext
        exact (Finset.mem_map.mp e₂.2).choose_spec.2 }
  let eConf : (E₁ → Bool) ≃ (↥S → Bool) := Equiv.arrowCongr eqv (Equiv.refl Bool)
  have heConf_apply : ∀ (ω₁ : E₁ → Bool) (e₁ : E₁),
      eConf ω₁ (eqv e₁) = ω₁ e₁ := fun ω₁ e₁ => by
    simp [eConf]
  have hAeq : (fun ω₂ : E₂ → Bool => P (fun e₁ => ω₂ (ι e₁))) =
      (fun ω₂ => P (fun e₁ => (fun e : ↥S => ω₂ e.1) (eqv e₁))) := rfl
  rw [hAeq, knProb_of_sub_eq_sum S p₂ (fun η => P (fun e₁ => η (eqv e₁)))]
  rw [knProb_eq_knExp]
  unfold knExp
  rw [← Equiv.sum_comp eConf]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  have hPeq : P (fun e₁ => eConf ω₁ (eqv e₁)) ↔ P ω₁ := by
    simp_rw [heConf_apply]
  have hw : knSubWeight S p₂ (eConf ω₁) = knWeight p₁ ω₁ := by
    unfold knSubWeight knWeight
    rw [← Equiv.prod_comp eqv]
    refine Finset.prod_congr rfl fun e₁ _ => ?_
    rw [heConf_apply]
    change (if ω₁ e₁ then p₂ (ι e₁) else 1 - p₂ (ι e₁)) = _
    rw [hp e₁]
  dsimp only
  by_cases hP : P ω₁
  · rw [ite_eq_left (hPeq.mpr hP), ite_eq_left hP, mul_one, hw]
  · rw [ite_eq_right (mt hPeq.mp hP), ite_eq_right hP, mul_zero]

end ConditioningAndChebyshev

/-! ## B. Bridge between hypercubic lattice percolation and finite-graph `knProb` -/

section LatticeFiniteGraphBridge

/-- All nearest-neighbor hypercubic lattice edges with both endpoints in a finite vertex set `V`. -/
noncomputable def latEdges {d : ℕ} (V : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  open scoped Classical in
  (edgesWithinFinset V).filter fun e =>
    ∃ x ∈ V, ∃ y ∈ V, (hypercubicLattice d).Adj x y ∧ e = s(x, y)

lemma mem_latEdges_iff {d : ℕ} {V : Finset (Site d)} {e : Sym2 (Site d)} :
    e ∈ latEdges V ↔ ∃ x ∈ V, ∃ y ∈ V, (hypercubicLattice d).Adj x y ∧ e = s(x, y) := by
  classical
  simp only [latEdges, Finset.mem_filter, mem_edgesWithinFinset]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, y, hy, hadj, rfl⟩
    exact ⟨⟨x, hx, y, hy, rfl⟩, x, hx, y, hy, hadj, rfl⟩

lemma latEdges_mono {d : ℕ} {V₁ V₂ : Finset (Site d)} (hV : V₁ ⊆ V₂) :
    latEdges V₁ ⊆ latEdges V₂ := by
  intro e he
  rcases mem_latEdges_iff.mp he with ⟨x, hx, y, hy, hadj, rfl⟩
  exact mem_latEdges_iff.mpr ⟨x, hV hx, y, hV hy, hadj, rfl⟩

lemma latEdges_subset_edgesWithinFinset {d : ℕ} (V : Finset (Site d)) :
    latEdges V ⊆ edgesWithinFinset V := by
  intro e he
  rcases mem_latEdges_iff.mp he with ⟨x, hx, y, hy, _, rfl⟩
  exact mem_edgesWithinFinset.mpr ⟨x, hx, y, hy, rfl⟩

lemma latEdges_mem_of_adj {d : ℕ} {V : Finset (Site d)} {x y : Site d}
    (hx : x ∈ V) (hy : y ∈ V) (hadj : (hypercubicLattice d).Adj x y) :
    s(x, y) ∈ latEdges V :=
  mem_latEdges_iff.mpr ⟨x, hx, y, hy, hadj, rfl⟩

/-- Arbitrary ordered endpoint map for any subset `F ⊆ latEdges V` of lattice edges inside `V`. -/
noncomputable def latEnds {d : ℕ} (V : Finset (Site d)) (F : Finset (Sym2 (Site d)))
    (hF : F ⊆ latEdges V) (e : ↥F) : ↥V × ↥V :=
  let h := mem_latEdges_iff.mp (hF e.2)
  let x := h.choose
  let hx := h.choose_spec.1
  let h2 := h.choose_spec.2
  let y := h2.choose
  let hy := h2.choose_spec.1
  (⟨x, hx⟩, ⟨y, hy⟩)

lemma latEnds_spec {d : ℕ} (V : Finset (Site d)) (F : Finset (Sym2 (Site d)))
    (hF : F ⊆ latEdges V) (e : ↥F) :
    (hypercubicLattice d).Adj (latEnds V F hF e).1.1 (latEnds V F hF e).2.1 ∧
      e.1 = s((latEnds V F hF e).1.1, (latEnds V F hF e).2.1) := by
  unfold latEnds
  dsimp only
  exact (mem_latEdges_iff.mp (hF e.2)).choose_spec.2.choose_spec.2

lemma knAdj_latEnds_iff {d : ℕ} (V : Finset (Site d)) (F : Finset (Sym2 (Site d)))
    (hF : F ⊆ latEdges V) (ω : ↥F → Bool) (u v : ↥V) :
    knAdj (latEnds V F hF) ω u v ↔
      (hypercubicLattice d).Adj u.1 v.1 ∧ ∃ h : s(u.1, v.1) ∈ F, ω ⟨s(u.1, v.1), h⟩ = true := by
  constructor
  · rintro ⟨e, hopen, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨hadj, heq⟩ := latEnds_spec V F hF e
      rw [h1, h2] at hadj heq
      have hmem : s(u.1, v.1) ∈ F := heq ▸ e.2
      refine ⟨hadj, hmem, ?_⟩
      have hsub : (⟨s(u.1, v.1), hmem⟩ : ↥F) = e := Subtype.ext heq.symm
      rw [hsub]; exact hopen
    · obtain ⟨hadj, heq⟩ := latEnds_spec V F hF e
      rw [h1, h2] at hadj heq
      have heq' : e.1 = s(u.1, v.1) := heq.trans (Sym2.eq_swap)
      have hmem : s(u.1, v.1) ∈ F := heq' ▸ e.2
      refine ⟨hadj.symm, hmem, ?_⟩
      have hsub : (⟨s(u.1, v.1), hmem⟩ : ↥F) = e := Subtype.ext heq'.symm
      rw [hsub]; exact hopen
  · rintro ⟨_, hmem, hopen⟩
    let e : ↥F := ⟨s(u.1, v.1), hmem⟩
    obtain ⟨_, heq⟩ := latEnds_spec V F hF e
    have hsym : s(u.1, v.1) = s((latEnds V F hF e).1.1, (latEnds V F hF e).2.1) := heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, hopen, Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩⟩
    · exact ⟨e, hopen, Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩⟩

/-- Exact equivalence between `knConn` on `(V, latEdges V)` and `withinConnEvent` inside `V`. -/
theorem knConn_latEnds_iff_withinConn {d : ℕ} (V : Finset (Site d))
    (ω : ConfigSpace (Sym2 (Site d))) (u v : ↥V) :
    knConn (latEnds V (latEdges V) Finset.Subset.rfl) (fun e => ω e.1) u v ↔
      ω ∈ withinConnEvent d (V : Set (Site d)) u.1 v.1 := by
  constructor
  · intro h
    refine ⟨u.2, v.2, ?_⟩
    induction h with
    | refl => exact connectedWithin_refl ω _ _
    | @tail b c _ hstep ih =>
      rw [knAdj_latEnds_iff] at hstep
      rcases hstep with ⟨hadj, _, hopen⟩
      have hadj' : (openSubgraphInduce d ω (V : Set (Site d))).Adj
          ⟨b.1, b.2⟩ ⟨c.1, c.2⟩ := ⟨hadj, hopen⟩
      exact ih.trans (SimpleGraph.Adj.reachable hadj')
  · rintro ⟨_, _, ⟨γ⟩⟩
    have hwalk : ∀ {a b : ↥(V : Set (Site d))},
        (openSubgraphInduce d ω (V : Set (Site d))).Walk a b →
        knConn (latEnds V (latEdges V) Finset.Subset.rfl) (fun e => ω e.1)
          ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
      intro a b p
      induction p with
      | nil => exact knConn_refl _ _ _
      | @cons a b c hab _ ih =>
        rw [openSubgraphInduce_adj] at hab
        have hstep : knAdj (latEnds V (latEdges V) Finset.Subset.rfl) (fun e => ω e.1)
            ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
          rw [knAdj_latEnds_iff]
          exact ⟨hab.1, latEdges_mem_of_adj a.2 b.2 hab.1, hab.2⟩
        exact Relation.ReflTransGen.head hstep ih
    exact hwalk γ

/-- Monotonicity of `knConn` when enlarging both the vertex set and edge set. -/
lemma knConn_latEnds_mono {d : ℕ} {V₁ V₂ : Finset (Site d)} {F₁ F₂ : Finset (Sym2 (Site d))}
    (hF₁ : F₁ ⊆ latEdges V₁) (hF₂ : F₂ ⊆ latEdges V₂) (hV : V₁ ⊆ V₂) (hF : F₁ ⊆ F₂)
    {ω₁ : ↥F₁ → Bool} {ω₂ : ↥F₂ → Bool}
    (hω : ∀ (e : ↥F₁), ω₁ e = true → ω₂ ⟨e.1, hF e.2⟩ = true)
    {u v : ↥V₁} (hconn : knConn (latEnds V₁ F₁ hF₁) ω₁ u v) :
    knConn (latEnds V₂ F₂ hF₂) ω₂ ⟨u.1, hV u.2⟩ ⟨v.1, hV v.2⟩ := by
  induction hconn with
  | refl => exact knConn_refl _ _ _
  | @tail b c _ hstep ih =>
    rw [knAdj_latEnds_iff] at hstep
    rcases hstep with ⟨hadj, hmem, hopen⟩
    have hstep₂ : knAdj (latEnds V₂ F₂ hF₂) ω₂ ⟨b.1, hV b.2⟩ ⟨c.1, hV c.2⟩ := by
      rw [knAdj_latEnds_iff]
      exact ⟨hadj, hF hmem, hω ⟨s(b.1, c.1), hmem⟩ hopen⟩
    exact Relation.ReflTransGen.tail ih hstep₂

/-- Exact identity between `bernoulliProductMeasure.real` of a finite-support cylinder event and
`knProb` on its finite edge support `F`. -/
theorem realProb_eq_knProb_of_dependsOn {E : Type*} [Countable E] [DecidableEq E]
    (p : ℝ≥0) (hp : p ≤ 1) (F : Finset E) (P : (↥F → Bool) → Prop) :
    (bernoulliProductMeasure (E := E) p hp).real {ω | P (fun e => ω e.1)} =
      knProb (fun _ : ↥F => (p : ℝ)) P := by
  classical
  let A : Set (ConfigSpace E) := {ω | P (fun e => ω e.1)}
  rw [realProb_cylinder_eq_prob p hp A F (by
    intro ω₁ ω₂ h
    have heq : (fun e : ↥F => ω₁ e.1) = (fun e : ↥F => ω₂ e.1) := funext fun e => h e.1 e.2
    have hiff : ω₁ ∈ A ↔ ω₂ ∈ A := by simp only [A, Set.mem_ofPred_eq, heq]
    by_cases h1 : ω₁ ∈ A
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)])]
  have himg : F.restrict '' A = {η : ConfigSpace ↥F | P η} := by
    ext η
    simp only [Set.mem_image, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ω, hP, rfl⟩; exact hP
    · intro hP
      refine ⟨extendOff F (fun _ => false) η, ?_, restrict_extendOff F _ η⟩
      have heq : (fun e : ↥F => extendOff F (fun _ => false) η e.1) = η :=
        funext fun e => by simp [extendOff, e.2]
      simpa only [heq] using hP
  rw [himg, knProb_eq_knExp]
  unfold prob knExp configWeight knWeight edgeWeight
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hP : P η
  · simp [hP]
  · simp [hP]

/-- Lattice translation preserves nearest-neighbor adjacency. -/
lemma hypercubicLattice_adj_add_left {d : ℕ} (a x y : Site d) :
    (hypercubicLattice d).Adj (a + x) (a + y) ↔ (hypercubicLattice d).Adj x y := by
  simp only [hypercubicLattice_adj, Pi.add_apply, add_sub_add_left_eq_sub]

/-- Translation of `latEdges V` by `a` equals `latEdges (V.image (a + ·))`. -/
lemma latEdges_image_add {d : ℕ} (a : Site d) (V : Finset (Site d)) :
    latEdges (V.image (a + ·)) = (latEdges V).image (Sym2.map (a + ·)) := by
  ext e
  simp only [mem_latEdges_iff, Finset.mem_image]
  constructor
  · rintro ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, hy, rfl⟩, hadj, rfl⟩
    refine ⟨s(x, y), ⟨x, hx, y, hy, (hypercubicLattice_adj_add_left a x y).mp hadj, rfl⟩, rfl⟩
  · rintro ⟨e', ⟨x, hx, y, hy, hadj, rfl⟩, rfl⟩
    exact ⟨a + x, ⟨x, hx, rfl⟩, a + y, ⟨y, hy, rfl⟩,
      (hypercubicLattice_adj_add_left a x y).mpr hadj, rfl⟩

lemma card_latEdges_image_add {d : ℕ} (a : Site d) (V : Finset (Site d)) :
    (latEdges (V.image (a + ·))).card = (latEdges V).card := by
  rw [latEdges_image_add]
  refine Finset.card_image_of_injective _ ?_
  intro e₁ e₂ h
  exact Sym2.map.injective (add_right_injective a) h

end LatticeFiniteGraphBridge

/-! ## C. Orthant-face seed reach and two-scale continuity drop -/

section OrthantFaceReach

/-- An orthant-face of `∂B(ℓ)`: sites `x ∈ B(ℓ)` with `x_i = ±ℓ` (selected by `s`) and
`stepSign (σ j) * x_j ≥ 0` for all `j ≠ i`. -/
noncomputable def orthantFace (d ℓ : ℕ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    Finset (Site d) :=
  (boxFinset d ℓ).filter fun x =>
    x i = stepSign s * (ℓ : ℤ) ∧ ∀ j : Fin d, j ≠ i → 0 ≤ stepSign (σ j) * x j

lemma mem_orthantFace_iff {d ℓ : ℕ} {i : Fin d} {s : Bool} {σ : Fin d → Bool} {x : Site d} :
    x ∈ orthantFace d ℓ i s σ ↔
      x ∈ box d ℓ ∧ x i = stepSign s * (ℓ : ℤ) ∧
        ∀ j : Fin d, j ≠ i → 0 ≤ stepSign (σ j) * x j := by
  simp only [orthantFace, Finset.mem_filter, mem_boxFinset]

lemma orthantFace_subset_boxBoundary (d ℓ : ℕ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    orthantFace d ℓ i s σ ⊆ boxBoundary d ℓ := by
  intro x hx
  rw [mem_orthantFace_iff] at hx
  rw [mem_boxBoundary_iff]
  refine ⟨hx.1, i, ?_⟩
  rw [hx.2.1]
  cases s <;> simp [stepSign]

lemma mem_boxBoundary_iff_exists_orthantFace {d ℓ : ℕ} {x : Site d} :
    x ∈ boxBoundary d ℓ ↔
      ∃ (i : Fin d) (s : Bool) (σ : Fin d → Bool), x ∈ orthantFace d ℓ i s σ := by
  constructor
  · intro hx
    obtain ⟨i, s, hface⟩ := mem_boxBoundary_iff_exists_boxFace.mp hx
    rw [mem_boxFace_iff] at hface
    refine ⟨i, s, fun j => decide (0 ≤ x j), mem_orthantFace_iff.mpr ⟨hface.1, ?_, ?_⟩⟩
    · rw [hface.2]; cases s <;> simp [stepSign]
    · intro j _
      by_cases hj : 0 ≤ x j
      · simp [hj, stepSign]
      · simp only [hj, decide_false, stepSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        omega
  · rintro ⟨i, s, σ, hx⟩
    exact orthantFace_subset_boxBoundary d ℓ i s σ hx

private lemma stepSign_mul_self (b : Bool) : stepSign b * stepSign b = 1 := by
  cases b <;> decide

private lemma natAbs_stepSign_mul (b : Bool) (z : ℤ) : (stepSign b * z).natAbs = z.natAbs := by
  cases b <;> simp [stepSign]

/-- Hyperoctahedral automorphism mapping the canonical positive orthant-face
`(⟨0, hd⟩, true, fun _ => true)` onto `(i, s, σ)`. -/
def orthantAut {d : ℕ} (hd : 0 < d) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    Site d ≃ Site d where
  toFun x j :=
    (if j = i then stepSign s else stepSign (σ j)) * x (Equiv.swap (⟨0, hd⟩ : Fin d) i j)
  invFun x j :=
    let k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
    (if k = i then stepSign s else stepSign (σ k)) * x k
  left_inv x := by
    funext j
    dsimp only
    set k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
    have hkk : Equiv.swap (⟨0, hd⟩ : Fin d) i k = j := Equiv.swap_apply_self _ _ _
    rw [hkk, ← mul_assoc]
    by_cases hki : k = i
    · rw [ite_eq_left hki, stepSign_mul_self, one_mul]
    · rw [ite_eq_right hki, stepSign_mul_self, one_mul]
  right_inv x := by
    funext j
    dsimp only
    set k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
    have hkk : Equiv.swap (⟨0, hd⟩ : Fin d) i k = j := Equiv.swap_apply_self _ _ _
    rw [hkk, ← mul_assoc]
    by_cases hji : j = i
    · rw [ite_eq_left hji, stepSign_mul_self, one_mul]
    · rw [ite_eq_right hji, stepSign_mul_self, one_mul]

lemma orthantAut_preserves_box {d n : ℕ} (hd : 0 < d) (i : Fin d) (s : Bool) (σ : Fin d → Bool)
    {x : Site d} :
    orthantAut hd i s σ x ∈ box d n ↔ x ∈ box d n := by
  constructor
  · intro hx j
    have h := hx (Equiv.swap (⟨0, hd⟩ : Fin d) i j)
    dsimp only [orthantAut, Equiv.coe_fn_mk] at h
    rw [Equiv.swap_apply_self] at h
    split_ifs at h <;> rwa [natAbs_stepSign_mul] at h
  · intro hx j
    dsimp only [orthantAut, Equiv.coe_fn_mk]
    split_ifs <;> rw [natAbs_stepSign_mul] <;> exact hx _

lemma orthantAut_preserves_adj {d : ℕ} (hd : 0 < d) (i : Fin d) (s : Bool) (σ : Fin d → Bool)
    {x y : Site d} :
    (hypercubicLattice d).Adj (orthantAut hd i s σ x) (orthantAut hd i s σ y) ↔
      (hypercubicLattice d).Adj x y := by
  rw [hypercubicLattice_adj, hypercubicLattice_adj]
  have hterm : ∀ j : Fin d,
      (orthantAut hd i s σ x j - orthantAut hd i s σ y j).natAbs =
        (x (Equiv.swap (⟨0, hd⟩ : Fin d) i j) - y (Equiv.swap (⟨0, hd⟩ : Fin d) i j)).natAbs := by
    intro j
    dsimp only [orthantAut, Equiv.coe_fn_mk]
    rw [← mul_sub]
    split_ifs <;> exact natAbs_stepSign_mul _ _
  simp_rw [hterm]
  rw [Equiv.sum_comp (Equiv.swap (⟨0, hd⟩ : Fin d) i) (fun k => (x k - y k).natAbs)]

lemma orthantAut_maps_orthantFace {d ℓ : ℕ} (hd : 0 < d) (i : Fin d) (s : Bool) (σ : Fin d → Bool)
    {x : Site d} :
    orthantAut hd i s σ x ∈ orthantFace d ℓ i s σ ↔
      x ∈ orthantFace d ℓ ⟨0, hd⟩ true (fun _ => true) := by
  rw [mem_orthantFace_iff, mem_orthantFace_iff, orthantAut_preserves_box]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · dsimp only [orthantAut, Equiv.coe_fn_mk]
    rw [ite_eq_left rfl, Equiv.swap_apply_right]
    simp only [stepSign, ↓reduceIte, one_mul]
    cases s <;> simp
  · constructor
    · intro h j hj
      let k := Equiv.swap (⟨0, hd⟩ : Fin d) i j
      have hki : k ≠ i := by
        intro heq
        have := congrArg (Equiv.swap (⟨0, hd⟩ : Fin d) i) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact hj this
      have hk := h k hki
      dsimp only [orthantAut, Equiv.coe_fn_mk] at hk
      rw [ite_eq_right hki, ← mul_assoc, stepSign_mul_self, one_mul, Equiv.swap_apply_self] at hk
      simpa [stepSign] using hk
    · intro h j hji
      dsimp only [orthantAut, Equiv.coe_fn_mk]
      rw [ite_eq_right hji, ← mul_assoc, stepSign_mul_self, one_mul]
      have hne0 : Equiv.swap (⟨0, hd⟩ : Fin d) i j ≠ ⟨0, hd⟩ := by
        intro heq
        have := congrArg (Equiv.swap (⟨0, hd⟩ : Fin d) i) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hji this
      simpa [stepSign] using h _ hne0

/-- Event that the seed box `B(m)` connects inside `B(ℓ)` to `orthantFace d ℓ i s σ`. -/
def orthantReachEvent (d m ℓ : ℕ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ x ∈ boxFinset d m, ∃ y ∈ orthantFace d ℓ i s σ, ω ∈ withinConnEvent d (box d ℓ) x y}

lemma orthantReachEvent_dependsOn (d m ℓ : ℕ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    StatMech.DependsOn (orthantReachEvent d m ℓ i s σ)
      (edgesWithinFinset (boxFinset d ℓ) : Set (Sym2 (Site d))) := by
  intro ω₁ ω₂ h
  have hset : (boxFinset d ℓ : Set (Site d)) = box d ℓ := by ext z; simp [mem_boxFinset]
  simp only [orthantReachEvent, Set.mem_ofPred_eq]
  refine exists_congr fun x => and_congr_right fun _ =>
    exists_congr fun y => and_congr_right fun _ => ?_
  rw [← hset]
  exact withinConn_congr (boxFinset d ℓ) x y (fun e he => (h e he).symm)

lemma orthantReachEvent_isIncreasing (d m ℓ : ℕ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    IsIncreasing (orthantReachEvent d m ℓ i s σ) := by
  intro ω₁ ω₂ hle ⟨x, hx, y, hy, hxB, hyB, hconn⟩
  refine ⟨x, hx, y, hy, hxB, hyB, ?_⟩
  let f : openSubgraphInduce d ω₁ (box d ℓ) →g openSubgraphInduce d ω₂ (box d ℓ) :=
    { toFun := id
      map_rel' := fun {a b} hab => by
        rw [openSubgraphInduce_adj] at hab ⊢
        refine ⟨hab.1, ?_⟩
        have hb := hle s(a.1, b.1)
        rw [hab.2] at hb
        cases hc : ω₂ s(a.1, b.1)
        · rw [hc] at hb; exact (Bool.false_ne_true (le_antisymm (Bool.false_le true) hb)).elim
        · exact hc }
  exact hconn.map f

/-- By hyperoctahedral symmetry, all `d · 2^{d+1}` orthant-faces of `∂B(ℓ)` have the exact same
reach probability from `B(m)`. -/
theorem realProb_orthantReachEvent_eq {d m ℓ : ℕ} (hd : 0 < d)
    (i : Fin d) (s : Bool) (σ : Fin d → Bool) (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (orthantReachEvent d m ℓ i s σ) =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
        (orthantReachEvent d m ℓ ⟨0, hd⟩ true (fun _ => true)) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  let φ : Site d ≃ Site d := orthantAut hd i s σ
  let eEquiv : Sym2 (Site d) ≃ Sym2 (Site d) :=
    { toFun := Sym2.map φ
      invFun := Sym2.map φ.symm
      left_inv := fun e => by
        rw [Sym2.map_map]
        have : φ.symm ∘ φ = id := funext φ.symm_apply_apply
        rw [this, Sym2.map_id]; rfl
      right_inv := fun e => by
        rw [Sym2.map_map]
        have : φ ∘ φ.symm = id := funext φ.apply_symm_apply
        rw [this, Sym2.map_id]; rfl }
  let T : ConfigSpace (Sym2 (Site d)) ≃ᵐ ConfigSpace (Sym2 (Site d)) :=
    MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Site d) => Bool) eEquiv
  have hmp : Measure.map T μ = μ := by
    simpa only [μ, bernoulliProductMeasure, T] using
      Measure.infinitePi_map_piCongrLeft
        (μ := fun _ : Sym2 (Site d) => bernoulliMeasure p hp) eEquiv
  have hT_apply : ∀ ω x y, T ω s(φ x, φ y) = ω s(x, y) := fun ω x y =>
    Equiv.piCongrLeft_apply_apply (fun _ => Bool) eEquiv ω s(x, y)
  have hconn : ∀ ω x y,
      T ω ∈ withinConnEvent d (box d ℓ) (φ x) (φ y) ↔ ω ∈ withinConnEvent d (box d ℓ) x y := by
    intro ω x y
    simp only [mem_withinConnEvent]
    constructor
    · rintro ⟨hx, hy, h⟩
      refine ⟨(orthantAut_preserves_box hd i s σ).mp hx,
        (orthantAut_preserves_box hd i s σ).mp hy, ?_⟩
      let f : openSubgraphInduce d (T ω) (box d ℓ) →g openSubgraphInduce d ω (box d ℓ) :=
        { toFun := fun z =>
            ⟨φ.symm z.1, (orthantAut_preserves_box hd i s σ).mp (by
              rw [φ.apply_symm_apply]; exact z.2)⟩
          map_rel' := fun {u v} huv => by
            rw [openSubgraphInduce_adj] at huv ⊢
            have h1 : (hypercubicLattice d).Adj (φ (φ.symm u.1)) (φ (φ.symm v.1)) := by
              rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact huv.1
            have h2 : T ω s(φ (φ.symm u.1), φ (φ.symm v.1)) = true := by
              rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact huv.2
            exact ⟨(orthantAut_preserves_adj hd i s σ).mp h1,
              (hT_apply ω (φ.symm u.1) (φ.symm v.1)).symm.trans h2⟩ }
      have hmap := h.map f
      change (openSubgraphInduce d ω (box d ℓ)).Reachable ⟨x, _⟩ ⟨y, _⟩
      simpa [f] using hmap
    · rintro ⟨hx, hy, h⟩
      refine ⟨(orthantAut_preserves_box hd i s σ).mpr hx,
        (orthantAut_preserves_box hd i s σ).mpr hy, ?_⟩
      let f : openSubgraphInduce d ω (box d ℓ) →g openSubgraphInduce d (T ω) (box d ℓ) :=
        { toFun := fun z => ⟨φ z.1, (orthantAut_preserves_box hd i s σ).mpr z.2⟩
          map_rel' := fun {u v} huv => by
            rw [openSubgraphInduce_adj] at huv ⊢
            exact ⟨(orthantAut_preserves_adj hd i s σ).mpr huv.1,
              by simpa [hT_apply ω u.1 v.1] using huv.2⟩ }
      exact h.map f
  have hpre : T ⁻¹' orthantReachEvent d m ℓ i s σ =
      orthantReachEvent d m ℓ ⟨0, hd⟩ true (fun _ => true) := by
    ext ω
    simp only [Set.mem_preimage, orthantReachEvent, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, hc⟩
      refine ⟨φ.symm x, mem_boxFinset.mpr ((orthantAut_preserves_box hd i s σ).mp
        (by rw [φ.apply_symm_apply]; exact mem_boxFinset.mp hx)),
        φ.symm y, (orthantAut_maps_orthantFace hd i s σ).mp (by rw [φ.apply_symm_apply]; exact hy),
        (hconn ω (φ.symm x) (φ.symm y)).mp
          (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hc)⟩
    · rintro ⟨x, hx, y, hy, hc⟩
      exact ⟨φ x, mem_boxFinset.mpr ((orthantAut_preserves_box hd i s σ).mpr (mem_boxFinset.mp hx)),
        φ y, (orthantAut_maps_orthantFace hd i s σ).mpr hy, (hconn ω x y).mpr hc⟩
  have hmeas : MeasurableSet (orthantReachEvent d m ℓ i s σ) :=
    measurableSet_of_dependsOn_finset (orthantReachEvent_dependsOn d m ℓ i s σ)
  calc μ.real (orthantReachEvent d m ℓ i s σ)
      = (Measure.map T μ).real (orthantReachEvent d m ℓ i s σ) := by rw [hmp]
    _ = μ.real (T ⁻¹' orthantReachEvent d m ℓ i s σ) := by
          rw [Measure.real, Measure.real, Measure.map_apply T.measurable hmeas]
    _ = μ.real (orthantReachEvent d m ℓ ⟨0, hd⟩ true (fun _ => true)) := by rw [hpre]

/-- **Seed orthant-face reach theorem:** whenever `d ≥ 1` and `θ_d(p₀) > 0`, for every `γ > 0`
there exists a seed radius `m ≥ 1` such that for ALL `ℓ ≥ m` and ALL orthant-faces `(i, s, σ)`,
`ℙ_{p₀}(B(m) ↔_{B(ℓ)} orthantFace d ℓ i s σ) > 1 - γ / 2`. -/
theorem exists_seed_orthantFace_reach {d : ℕ} (hd : 1 ≤ d) {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1)
    (hpos : 0 < theta d p₀ hp₀) {γ : ℝ} (hγ : 0 < γ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ ℓ : ℕ, m ≤ ℓ → ∀ (i : Fin d) (s : Bool) (σ : Fin d → Bool),
      1 - γ / 2 < (bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀).real
        (orthantReachEvent d m ℓ i s σ) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀
  have hd0 : 0 < d := by omega
  let ι := Fin d × Bool × (Fin d → Bool)
  let N : ℕ := Fintype.card ι
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨(⟨0, hd0⟩, true, fun _ => true)⟩
  let η : ℝ := min (γ / 2) 1
  have hηpos : 0 < η := lt_min (half_pos hγ) zero_lt_one
  have hbox := tendsto_boxInfEvent_one hd hp₀ hpos
  obtain ⟨m₀, hm₀⟩ :=
    (hbox.eventually (eventually_gt_nhds (by
      have : 0 < η ^ N := pow_pos hηpos N
      linarith : 1 - η ^ N < 1))).exists
  let m : ℕ := max m₀ 1
  have hm_ge1 : 1 ≤ m := le_max_right _ _
  have hm_prob : 1 - η ^ N < μ.real (boxInfEvent d m) :=
    lt_of_lt_of_le hm₀ (measureReal_mono (boxInfEvent_mono d (le_max_left _ _)))
  refine ⟨m, hm_ge1, fun ℓ hmℓ i s σ => ?_⟩
  let A : ι → Set (ConfigSpace (Sym2 (Site d))) :=
    fun idx => orthantReachEvent d m ℓ idx.1 idx.2.1 idx.2.2
  let α : ℝ := μ.real (orthantReachEvent d m ℓ ⟨0, hd0⟩ true (fun _ => true))
  have hsqrt := fkg_sqrt_trick hp₀ (edgesWithinFinset (boxFinset d ℓ)) A α
    (fun idx => orthantReachEvent_dependsOn d m ℓ idx.1 idx.2.1 idx.2.2)
    (fun idx => orthantReachEvent_isIncreasing d m ℓ idx.1 idx.2.1 idx.2.2)
    (fun idx => realProb_orthantReachEvent_eq hd0 idx.1 idx.2.1 idx.2.2 p₀ hp₀)
  have hcov : boxInfEvent d m ⊆ ⋃ idx : ι, A idx := by
    intro ω hω
    obtain ⟨y, hy⟩ := boxInfEvent_subset_boxReachEvent hmℓ hω
    rw [mem_boxReachedBoundary_iff] at hy
    rcases hy with ⟨hyb, x, hx, hconn⟩
    obtain ⟨i', s', σ', hyo⟩ := mem_boxBoundary_iff_exists_orthantFace.mp hyb
    exact Set.mem_iUnion.mpr ⟨(i', s', σ'), x, hx, y, hyo, hconn⟩
  have hU : μ.real (boxInfEvent d m) ≤ μ.real (⋃ idx : ι, A idx) := measureReal_mono hcov
  have hpow_lt : (1 - α) ^ N < η ^ N := by
    change (1 - α) ^ Fintype.card ι < η ^ N
    linarith
  have h1sub : 1 - α < η := by
    by_contra hge
    push Not at hge
    have hpow_ge : η ^ N ≤ (1 - α) ^ N := pow_le_pow_left₀ hηpos.le hge N
    linarith
  have heq_i := realProb_orthantReachEvent_eq (m := m) (ℓ := ℓ) hd0 i s σ p₀ hp₀
  have hη_le : η ≤ γ / 2 := min_le_left _ _
  linarith

/-- **Two-scale polynomial continuity drop:** if at `p₀ > 0` the canonical orthant-face reach
probability strictly exceeds `1 - γ` at both scales `r` and `2 * r`, then there exists a single
density `q ∈ [p₀ / 2, p₀)` at which ALL orthant-faces `(i, s, σ)` at BOTH scales `{r, 2 * r}`
still have reach probability `> 1 - γ`. -/
theorem exists_lt_two_scale_orthantFace_reach {d m r : ℕ} (hd : 0 < d)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_pos : 0 < p₀) {γ : ℝ}
    (hr : 1 - γ < (bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀).real
      (orthantReachEvent d m r ⟨0, hd⟩ true (fun _ => true)))
    (h2r : 1 - γ < (bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀).real
      (orthantReachEvent d m (2 * r) ⟨0, hd⟩ true (fun _ => true))) :
    ∃ (q : ℝ≥0) (hq : q ≤ 1), (p₀ : ℝ) / 2 ≤ (q : ℝ) ∧ q < p₀ ∧
      ∀ ℓ : ℕ, (ℓ = r ∨ ℓ = 2 * r) → ∀ (i : Fin d) (s : Bool) (σ : Fin d → Bool),
        1 - γ < (bernoulliProductMeasure (E := Sym2 (Site d)) q hq).real
          (orthantReachEvent d m ℓ i s σ) := by
  classical
  let A₁ := orthantReachEvent d m r ⟨0, hd⟩ true (fun _ => true)
  let A₂ := orthantReachEvent d m (2 * r) ⟨0, hd⟩ true (fun _ => true)
  let F₁ := edgesWithinFinset (boxFinset d r)
  let F₂ := edgesWithinFinset (boxFinset d (2 * r))
  have hdep₁ :=
    ih_indicator_dependsOn_of_event (orthantReachEvent_dependsOn d m r ⟨0, hd⟩ true (fun _ => true))
  have hdep₂ :=
    ih_indicator_dependsOn_of_event
      (orthantReachEvent_dependsOn d m (2 * r) ⟨0, hd⟩ true (fun _ => true))
  let g₁ : ℝ → ℝ := fun t => prob t (F₁.restrict '' A₁)
  let g₂ : ℝ → ℝ := fun t => prob t (F₂.restrict '' A₂)
  have hg_cont : Continuous (fun t => min (g₁ t) (g₂ t)) :=
    ((differentiable_realProb_cylinder A₁ F₁).continuous).min
      ((differentiable_realProb_cylinder A₂ F₂).continuous)
  have hg_p₀ : 1 - γ < min (g₁ (p₀ : ℝ)) (g₂ (p₀ : ℝ)) := by
    rw [lt_min_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [g₁]; rwa [← realProb_cylinder_eq_prob p₀ hp₀ A₁ F₁ hdep₁]
    · dsimp only [g₂]; rwa [← realProb_cylinder_eq_prob p₀ hp₀ A₂ F₂ hdep₂]
  have hev : ∀ᶠ t in nhds (p₀ : ℝ), 1 - γ < min (g₁ t) (g₂ t) :=
    hg_cont.continuousAt.eventually (eventually_gt_nhds hg_p₀)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hp₀R : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pos
  set t : ℝ := max ((p₀ : ℝ) / 2) ((p₀ : ℝ) - δ / 2)
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) (le_max_left _ _)
  have ht_ge : (p₀ : ℝ) / 2 ≤ t := le_max_left _ _
  have ht_lt : t < (p₀ : ℝ) := max_lt (by linarith) (by linarith)
  have ht_dist : dist t (p₀ : ℝ) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hge : (p₀ : ℝ) - δ / 2 ≤ t := le_max_right _ _
    constructor <;> linarith
  let q : ℝ≥0 := ⟨t, ht_nonneg⟩
  have hq_lt : q < p₀ := by exact_mod_cast ht_lt
  have hq1 : q ≤ 1 := hq_lt.le.trans hp₀
  have hmin_gt := hδ ht_dist
  have hq₁ : 1 - γ < (bernoulliProductMeasure (E := Sym2 (Site d)) q hq1).real A₁ := by
    rw [realProb_cylinder_eq_prob q hq1 A₁ F₁ hdep₁]
    exact lt_of_lt_of_le hmin_gt (min_le_left _ _)
  have hq₂ : 1 - γ < (bernoulliProductMeasure (E := Sym2 (Site d)) q hq1).real A₂ := by
    rw [realProb_cylinder_eq_prob q hq1 A₂ F₂ hdep₂]
    exact lt_of_lt_of_le hmin_gt (min_le_right _ _)
  refine ⟨q, hq1, ht_ge, hq_lt, fun ℓ hℓ i s σ => ?_⟩
  rw [realProb_orthantReachEvent_eq hd i s σ q hq1]
  rcases hℓ with rfl | rfl
  · exact hq₁
  · exact hq₂

/-- **Translated finite-graph orthant-face reach lower bound:**
if `a + B(ℓ) ⊆ V`, all lattice edges of `a + B(ℓ)` belong to `F ⊆ latEdges V` with weight `q`,
and `a + orthantFace d ℓ i s σ ⊆ T`, then the finite-graph probability that the shifted seed box
`a + B(m)` connects to `T` is at least `ℙ_q(orthantReachEvent d m ℓ i s σ)`. -/
theorem knProb_translated_orthantReach_ge {d m ℓ : ℕ} (hmℓ : m ≤ ℓ)
    (i : Fin d) (s : Bool) (σ : Fin d → Bool)
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (p : ↥F → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (q : ℝ≥0) (hq : q ≤ 1) (a : Site d)
    (hVsub : (boxFinset d ℓ).image (a + ·) ⊆ V)
    (hFsub : latEdges ((boxFinset d ℓ).image (a + ·)) ⊆ F)
    (hpq : ∀ e : ↥F, e.1 ∈ latEdges ((boxFinset d ℓ).image (a + ·)) → p e = (q : ℝ))
    (T : Finset ↥V)
    (hTsub : ∀ y ∈ orthantFace d ℓ i s σ,
      ∃ hy : a + y ∈ V, (⟨a + y, hy⟩ : ↥V) ∈ T) :
    (bernoulliProductMeasure (E := Sym2 (Site d)) q hq).real (orthantReachEvent d m ℓ i s σ) ≤
      knProb p (fun ω =>
        ∃ x ∈ boxFinset d m, ∃ hx : a + x ∈ V,
          knConnSet (latEnds V F hF) ω ⟨a + x, hx⟩ T) := by
  classical
  let F₀ : Finset (Sym2 (Site d)) := latEdges (boxFinset d ℓ)
  let P₀ : (↥F₀ → Bool) → Prop := fun ω₀ =>
    ∃ (x : Site d) (hx : x ∈ boxFinset d m) (y : Site d) (hy : y ∈ orthantFace d ℓ i s σ),
      knConn (latEnds (boxFinset d ℓ) F₀ Finset.Subset.rfl) ω₀
        ⟨x, mem_boxFinset.mpr (box_mono d hmℓ (mem_boxFinset.mp hx))⟩
        ⟨y, mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1⟩
  have hmeas_eq :
      (bernoulliProductMeasure (E := Sym2 (Site d)) q hq).real (orthantReachEvent d m ℓ i s σ) =
        knProb (fun _ : ↥F₀ => (q : ℝ)) P₀ := by
    rw [← realProb_eq_knProb_of_dependsOn q hq F₀ P₀]
    congr 1
    ext ω
    simp only [orthantReachEvent, Set.mem_ofPred_eq, P₀]
    have hset : (boxFinset d ℓ : Set (Site d)) = box d ℓ := by ext z; simp [mem_boxFinset]
    constructor
    · rintro ⟨x, hx, y, hy, hconn⟩
      have hxℓ : x ∈ boxFinset d ℓ := mem_boxFinset.mpr (box_mono d hmℓ (mem_boxFinset.mp hx))
      have hyℓ : y ∈ boxFinset d ℓ := mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1
      have hiff := knConn_latEnds_iff_withinConn (boxFinset d ℓ) ω ⟨x, hxℓ⟩ ⟨y, hyℓ⟩
      exact ⟨x, hx, y, hy, hiff.mpr (by simpa only [hset] using hconn)⟩
    · rintro ⟨x, hx, y, hy, hconn⟩
      have hxℓ : x ∈ boxFinset d ℓ := mem_boxFinset.mpr (box_mono d hmℓ (mem_boxFinset.mp hx))
      have hyℓ : y ∈ boxFinset d ℓ := mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1
      have hiff := knConn_latEnds_iff_withinConn (boxFinset d ℓ) ω ⟨x, hxℓ⟩ ⟨y, hyℓ⟩
      exact ⟨x, hx, y, hy, by simpa only [hset] using hiff.mp hconn⟩
  -- Embed `F₀ = latEdges (B(ℓ))` into `F` via translation by `a`
  let ι : ↥F₀ ↪ ↥F :=
    { toFun := fun e =>
        ⟨Sym2.map (a + ·) e.1, hFsub (by
          rw [latEdges_image_add]
          exact Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩
      inj' := fun e₁ e₂ h => by
        have h1 : Sym2.map (a + ·) e₁.1 = Sym2.map (a + ·) e₂.1 := congrArg Subtype.val h
        exact Subtype.ext (Sym2.map.injective (add_right_injective a) h1) }
  have hpι : ∀ e : ↥F₀, p (ι e) = (q : ℝ) := fun e =>
    hpq (ι e) (by
      rw [latEdges_image_add]
      exact Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)
  rw [hmeas_eq, ← knProb_comp_embedding ι (fun _ : ↥F₀ => (q : ℝ)) p hpι P₀]
  refine knProb_mono hp fun ω hP₀ => ?_
  rcases hP₀ with ⟨x, hx, y, hy, hconn⟩
  have hxℓ : x ∈ boxFinset d ℓ := mem_boxFinset.mpr (box_mono d hmℓ (mem_boxFinset.mp hx))
  have hyℓ : y ∈ boxFinset d ℓ := mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1
  have hax : a + x ∈ V := hVsub (Finset.mem_image.mpr ⟨x, hxℓ, rfl⟩)
  obtain ⟨hay, hayT⟩ := hTsub y hy
  refine ⟨x, hx, hax, ⟨a + y, hay⟩, hayT, ?_⟩
  -- Map the finite-graph connectivity witness through translation `z ↦ a + z`
  have hmap : ∀ {u v : ↥(boxFinset d ℓ)},
      knConn (latEnds (boxFinset d ℓ) F₀ Finset.Subset.rfl) (fun e => ω (ι e)) u v →
      knConn (latEnds V F hF) ω
        ⟨a + u.1, hVsub (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)⟩
        ⟨a + v.1, hVsub (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)⟩ := by
    intro u v hc
    induction hc with
    | refl => exact knConn_refl _ _ _
    | @tail b c _ hstep ih =>
      rw [knAdj_latEnds_iff] at hstep
      rcases hstep with ⟨hadj, hmem, hopen⟩
      have hstep' : knAdj (latEnds V F hF) ω
          ⟨a + b.1, hVsub (Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩)⟩
          ⟨a + c.1, hVsub (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)⟩ := by
        rw [knAdj_latEnds_iff]
        have hadj' : (hypercubicLattice d).Adj (a + b.1) (a + c.1) :=
          (hypercubicLattice_adj_add_left a b.1 c.1).mpr hadj
        have hmem' : s(a + b.1, a + c.1) ∈ F := (ι ⟨s(b.1, c.1), hmem⟩).2
        exact ⟨hadj', hmem', hopen⟩
      exact Relation.ReflTransGen.tail ih hstep'
  exact hmap hconn

end OrthantFaceReach

end Percolation
end StatMech
