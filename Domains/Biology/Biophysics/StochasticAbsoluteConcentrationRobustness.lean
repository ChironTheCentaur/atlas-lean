/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Logic.Relation
import Domains.Biology.Dynamics.DeficiencyZero.RankIdentities
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic absolute concentration robustness: non-terminal complexes are turned off

This file proves Theorem 2 of Anderson, Enciso, and Johnston (2014): in a conservative
deficiency-one mass-action reaction network admitting a positive deterministic equilibrium and two
distinct non-terminal complexes `y₁ ≠ y₂` with `y₂ ≤ y₁`, every non-terminal complex is turned off
at every positive recurrent state of the stochastically modelled chain under any stoichiometrically
admissible kinetics.

## References

* D. F. Anderson, G. A. Enciso, and M. D. Johnston, *Stochastic analysis of biochemical reaction
  networks with absolute concentration robustness*, J. R. Soc. Interface 11 (2014), 20130943,
  Theorem 2 (arXiv:1310.3761).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped Matrix

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- The complex `y` is terminal: every complex reachable from `y` by a directed path of reactions
reaches `y` back. -/
def IsTerminal (y : S → ℕ) : Prop :=
  ∀ y', Relation.ReflTransGen N.Reacts y y' → Relation.ReflTransGen N.Reacts y' y

/-- The complex `y` is non-terminal: it is a complex of the network and is not terminal. -/
def IsNonTerminal (y : S → ℕ) : Prop :=
  y ∈ N.complexes ∧ ¬ IsTerminal N y

/-- The network is conservative: some `w` with all entries positive is orthogonal to every
reaction vector. -/
def IsConservative [Fintype S] : Prop :=
  ∃ w : S → ℝ, (∀ s, 0 < w s) ∧ ∀ r, ∑ s, w s * ((N.prod r s : ℝ) - N.src r s) = 0

/-- The complex `y` is turned off at the state `x`: `x s < y s` for some species `s`. -/
def IsTurnedOff (y x : S → ℕ) : Prop :=
  ∃ s, x s < y s

/-- One step of the stochastic chain under stoichiometrically admissible kinetics: some reaction
`r` with `src r ≤ x` fires and moves `x` to `x - src r + prod r`. -/
def Step (x x' : S → ℕ) : Prop :=
  ∃ r, N.src r ≤ x ∧ x' = x - N.src r + N.prod r

/-- `x` is recurrent: every state reachable from `x` reaches `x` back. For a conservative network
this is positive recurrence under any stoichiometrically admissible kinetics. -/
def IsRecurrent (x : S → ℕ) : Prop :=
  ∀ x', Relation.ReflTransGen (Step N) x x' → Relation.ReflTransGen (Step N) x' x

section Helpers

/-- For any column-sum-zero matrix with nonnegative off-diagonal entries, the entrywise absolute
value of a kernel vector is again in the kernel. -/
private lemma laplacian_mulVec_abs {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (hoff : ∀ u v, u ≠ v → 0 ≤ M u v)
    (hcol : ∀ v, ∑ u, M u v = 0) {φ : V → ℝ} (hMφ : M *ᵥ φ = 0) :
    M *ᵥ (fun v => |φ v|) = 0 := by
  classical
  have hrow : ∀ a, 0 ≤ (M *ᵥ (fun v => |φ v|)) a := by
    intro a
    have h0 : ∑ b, M a b * φ b = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hMφ a
    have hdiag : M a a ≤ 0 := by
      have h := hcol a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
      have hnn : 0 ≤ ∑ a' ∈ Finset.univ.erase a, M a' a :=
        Finset.sum_nonneg fun a' ha' => hoff a' a (Finset.ne_of_mem_erase ha')
      linarith
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0 ⊢
    have habs : |M a a * φ a| ≤ ∑ b ∈ Finset.univ.erase a, M a b * |φ b| := by
      rw [show M a a * φ a = -∑ b ∈ Finset.univ.erase a, M a b * φ b by linarith, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
      rw [abs_mul, abs_of_nonneg (hoff a b (Finset.ne_of_mem_erase hb).symm)]
    rw [abs_mul, abs_of_nonpos hdiag] at habs
    linarith
  have hsum : ∑ a, (M *ᵥ (fun v => |φ v|)) a = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by rw [← Finset.sum_mul, hcol b, zero_mul]
  funext a
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hrow b).mp hsum a (Finset.mem_univ a)

/-- Backward zero propagation for a nonnegative kernel vector of a column-sum-zero matrix with
nonnegative off-diagonal entries: if `ψ v = 0` and `M v u > 0` for `u ≠ v`, then `ψ u = 0`. -/
private lemma laplacian_zero_of_pos_entry {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (hoff : ∀ u v, u ≠ v → 0 ≤ M u v)
    {ψ : V → ℝ} (hMψ : M *ᵥ ψ = 0) (hψ_nn : ∀ v, 0 ≤ ψ v)
    {u v : V} (huv : u ≠ v) (hpos : 0 < M v u) (hv : ψ v = 0) : ψ u = 0 := by
  classical
  have hrow : ∑ w, M v w * ψ w = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hMψ v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv, mul_zero, zero_add] at hrow
  have hterm : M v u * ψ u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
      mul_nonneg (hoff v w (Finset.ne_of_mem_erase hw).symm) (hψ_nn w)).mp hrow u
      (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
  exact (mul_eq_zero.mp hterm).resolve_left hpos.ne'

end Helpers

/-- **Non-terminal complexes are turned off at positive recurrent states** (Anderson–Enciso–
Johnston 2014, Theorem 2). Let `N` have finitely many species and reactions, be conservative
(some `w` with positive entries is orthogonal to every reaction vector), have deficiency one,
and have a positive equilibrium of the deterministic mass-action system for some positive rate
constants `k` (some `c` with all entries positive has `massActionField k c = 0`). Suppose there
are two distinct non-terminal complexes `y₁` and `y₂` with `y₁ ≪ y₂`, that is `y₂ ≤ y₁`
componentwise. Then every non-terminal complex is turned off at every positive recurrent state
`x` of the stochastic model with stoichiometrically admissible kinetics.

Source: D. F. Anderson, G. A. Enciso, M. D. Johnston, J. R. Soc. Interface 11 (2014) 20130943,
Theorem 2. -/
theorem isTurnedOff_of_isRecurrent [Fintype S] [Fintype ρ] (hcons : IsConservative N)
    (hδ : N.deficiency = 1)
    (heq : ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.massActionField k c = 0)
    {y₁ y₂ : S → ℕ} (hy₁ : IsNonTerminal N y₁) (hy₂ : IsNonTerminal N y₂) (hne : y₁ ≠ y₂)
    (hdom : y₂ ≤ y₁) {x : S → ℕ} (hx : IsRecurrent N x) {y : S → ℕ} (hy : IsNonTerminal N y) :
    IsTurnedOff y x := by
  classical
  -- Step 1: Rescale rate constants so `c' = fun _ => 2` is a positive mass-action equilibrium.
  obtain ⟨k₀, hk₀, c₀, hc₀, hma₀⟩ := heq
  let K := ↥N.complexes
  let : Fintype K := N.finite_complexes.fintype
  let srcCx : ρ → K := fun r => ⟨N.src r, Or.inl ⟨r, rfl⟩⟩
  let prodCx : ρ → K := fun r => ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩
  let Ψ : K → ℝ := fun u => ∏ s : S, (2 : ℝ) ^ u.1 s
  have hΨ_pos : ∀ u : K, 0 < Ψ u := fun u =>
    Finset.prod_pos fun s _ => pow_pos (by norm_num) _
  let k' : ρ → ℝ := fun r => (k₀ r * ∏ s : S, c₀ s ^ N.src r s) / Ψ (srcCx r)
  have hk' : ∀ r : ρ, 0 < k' r := fun r =>
    div_pos (mul_pos (hk₀ r) (Finset.prod_pos fun s _ => pow_pos (hc₀ s) _)) (hΨ_pos (srcCx r))
  have hrate_eq : ∀ r : ρ, k' r * Ψ (srcCx r) = k₀ r * ∏ s : S, c₀ s ^ N.src r s := fun r =>
    div_mul_cancel₀ _ (hΨ_pos (srcCx r)).ne'
  have hΨ_lt : Ψ ⟨y₂, hy₂.1⟩ < Ψ ⟨y₁, hy₁.1⟩ := by
    have hex_lt : ∃ s₀ : S, y₂ s₀ < y₁ s₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext fun s => le_antisymm (hall s) (hdom s))
    obtain ⟨s₀, hs₀⟩ := hex_lt
    have hsum_lt : ∑ s : S, y₂ s < ∑ s : S, y₁ s :=
      Finset.sum_lt_sum (fun s _ => hdom s) ⟨s₀, Finset.mem_univ s₀, hs₀⟩
    dsimp only [Ψ]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hsum_lt
  -- Step 2: Kinetic Laplacian `A` on `K` and 1-dimensionality of `ker Y ∩ Δ`.
  let A : Matrix K K ℝ := fun u v =>
    ∑ r : ρ, if srcCx r = v then
      k' r * ((if prodCx r = u then (1 : ℝ) else 0) - (if srcCx r = u then 1 else 0))
    else 0
  have hA_off : ∀ u v : K, u ≠ v → 0 ≤ A u v := by
    intro u v huv
    refine Finset.sum_nonneg fun r _ => ?_
    by_cases h1 : srcCx r = v
    · simp only [h1, huv.symm, ↓reduceIte, sub_zero]
      split_ifs
      · linarith [hk' r]
      · simp
    · simp [h1]
  have hA_col : ∀ v : K, ∑ u : K, A u v = 0 := by
    intro v
    simp only [A]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : srcCx r = v
    · simp only [h1, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, sub_self, mul_zero]
    · simp [h1]
  have hA_mulVec : ∀ (φ : K → ℝ) (u : K),
      (A *ᵥ φ) u = ∑ r : ρ, k' r * φ (srcCx r) *
        ((if prodCx r = u then (1 : ℝ) else 0) - (if srcCx r = u then 1 else 0)) := by
    intro φ u
    simp only [Matrix.mulVec, dotProduct, A, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hterm : (fun v : K => (if srcCx r = v then
        k' r * ((if prodCx r = u then (1 : ℝ) else 0) - (if srcCx r = u then 1 else 0)) else 0) *
        φ v) = fun v : K => if srcCx r = v then
        k' r * φ v * ((if prodCx r = u then (1 : ℝ) else 0) - (if srcCx r = u then 1 else 0))
        else 0 := by
      funext v
      split_ifs <;> ring
    rw [hterm, Finset.sum_ite_eq]
    simp
  let Δ : Submodule ℝ (K → ℝ) :=
    Submodule.span ℝ (Set.range fun r : ρ =>
      (Pi.single (prodCx r) (1 : ℝ) - Pi.single (srcCx r) 1 : K → ℝ))
  have hA_mem_Δ : ∀ φ : K → ℝ, A *ᵥ φ ∈ Δ := by
    intro φ
    have hsum : A *ᵥ φ = ∑ r : ρ, (k' r * φ (srcCx r)) •
        (Pi.single (prodCx r) (1 : ℝ) - Pi.single (srcCx r) 1 : K → ℝ) := by
      funext u
      rw [hA_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Pi.single_apply, eq_comm]
    rw [hsum]
    exact Submodule.sum_mem Δ fun r _ =>
      Submodule.smul_mem Δ _ (Submodule.subset_span ⟨r, rfl⟩)
  let Y : Matrix S K ℝ := Matrix.of fun s u => (u.1 s : ℝ)
  have hYA_mulVec : ∀ (φ : K → ℝ) (s : S),
      (Y *ᵥ (A *ᵥ φ)) s = ∑ r : ρ, k' r * φ (srcCx r) * ((N.prod r s : ℝ) - N.src r s) := by
    intro φ s
    rw [Matrix.mulVec, dotProduct]
    simp only [Y, Matrix.of_apply, hA_mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsplit : ∀ u : K, (u.1 s : ℝ) * (k' r * φ (srcCx r) *
        ((if prodCx r = u then (1 : ℝ) else 0) - (if srcCx r = u then 1 else 0))) =
        k' r * φ (srcCx r) * ((if prodCx r = u then (u.1 s : ℝ) else 0) -
          (if srcCx r = u then (u.1 s : ℝ) else 0)) := fun u => by
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [prodCx, srcCx]
  -- Every complex reaches a terminal complex; `ker A` vanishes on all non-terminal complexes.
  let T : Finset K := Finset.univ.filter fun u => IsTerminal N u.1
  have hT_closed : ∀ r : ρ, srcCx r ∈ T → prodCx r ∈ T := by
    intro r hr
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro z hz
    have h1 : Relation.ReflTransGen N.Reacts (N.src r) (N.prod r) :=
      Relation.ReflTransGen.single ⟨r, rfl, rfl⟩
    exact (hr z (h1.trans hz)).trans h1
  have hex_term : ∀ u : K, ∃ w ∈ T, Relation.ReflTransGen N.Reacts u.1 w.1 := by
    intro u
    let reach : K → Finset K := fun z =>
      Finset.univ.filter fun z' => Relation.ReflTransGen N.Reacts z.1 z'.1
    have hu_ne : (reach u).Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
    obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image (reach u) (fun z => (reach z).card) hu_ne
    have huw : Relation.ReflTransGen N.Reacts u.1 w.1 := by
      simpa [reach] using hw_mem
    refine ⟨w, ?_, huw⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro z' hwz'
    rcases Relation.ReflTransGen.cases_tail hwz' with rfl | ⟨_, _, r, _, hr⟩
    · exact Relation.ReflTransGen.refl
    · let z : K := ⟨z', Or.inr ⟨r, hr⟩⟩
      have hz_in_u : z ∈ reach u := by
        simpa [reach, z] using huw.trans hwz'
      have hsub : reach z ⊆ reach w := by
        intro v hv
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hwz'.trans hv
      have heq_reach : reach z = reach w :=
        Finset.eq_of_subset_of_card_le hsub (hw_min z hz_in_u)
      have hw_in_w : w ∈ reach w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hw_in_z : w ∈ reach z := heq_reach.symm ▸ hw_in_w
      simpa [reach, z] using hw_in_z
  have hkerA_nonterm : ∀ φ : K → ℝ, A *ᵥ φ = 0 → ∀ u : K, ¬ IsTerminal N u.1 → φ u = 0 := by
    intro φ hAφ
    let ψ : K → ℝ := fun u => |φ u|
    have hAψ : A *ᵥ ψ = 0 := laplacian_mulVec_abs A hA_off hA_col hAφ
    have hψ_nn : ∀ u : K, 0 ≤ ψ u := fun u => abs_nonneg _
    have hsumT : ∑ u ∈ T, (A *ᵥ ψ) u = 0 :=
      Finset.sum_eq_zero fun u _ => congrFun hAψ u
    have hsumT_eq : ∑ u ∈ T, (A *ᵥ ψ) u =
        ∑ r : ρ, k' r * ψ (srcCx r) *
          ((if prodCx r ∈ T then (1 : ℝ) else 0) - (if srcCx r ∈ T then 1 else 0)) := by
      simp_rw [hA_mulVec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    rw [hsumT_eq] at hsumT
    have hterm_nn : ∀ r : ρ, 0 ≤ k' r * ψ (srcCx r) *
        ((if prodCx r ∈ T then (1 : ℝ) else 0) - (if srcCx r ∈ T then 1 else 0)) := by
      intro r
      by_cases hs : srcCx r ∈ T
      · simp [hs, hT_closed r hs]
      · simp only [hs, ↓reduceIte, sub_zero]
        split_ifs
        · exact mul_nonneg (mul_nonneg (hk' r).le (hψ_nn _)) zero_le_one
        · simp
    have hbdry : ∀ r : ρ, srcCx r ∉ T → prodCx r ∈ T → ψ (srcCx r) = 0 := by
      intro r hs hp
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hterm_nn r').mp hsumT r
        (Finset.mem_univ r)
      simp only [hs, hp, ↓reduceIte, sub_zero, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hk' r).ne'
    have hback : ∀ r : ρ, ψ (prodCx r) = 0 → ψ (srcCx r) = 0 := by
      intro r hp
      by_cases heq_sp : srcCx r = prodCx r
      · rwa [heq_sp]
      · have hpos : 0 < A (prodCx r) (srcCx r) := by
          have hle : k' r ≤ A (prodCx r) (srcCx r) := by
            have hmem := Finset.single_le_sum (f := fun r' : ρ => if srcCx r' = srcCx r then
                k' r' * ((if prodCx r' = prodCx r then (1 : ℝ) else 0) -
                  (if srcCx r' = prodCx r then 1 else 0)) else 0)
              (fun r' _ => by
                by_cases h1 : srcCx r' = srcCx r
                · simp only [h1, heq_sp, ↓reduceIte, sub_zero]
                  split_ifs
                  · linarith [hk' r']
                  · simp
                · simp [h1]) (Finset.mem_univ r)
            simpa [heq_sp] using hmem
          linarith [hk' r]
        exact laplacian_zero_of_pos_entry A hA_off hAψ hψ_nn heq_sp hpos hp
    have hpath : ∀ a b : S → ℕ, Relation.ReflTransGen N.Reacts a b →
        ∀ (ha : a ∈ N.complexes) (hb : b ∈ N.complexes),
          ¬ IsTerminal N a → IsTerminal N b → ψ ⟨a, ha⟩ = 0 := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ hna ha; exact absurd ha hna
      | @head a c hedge hrest ih =>
        intro ha hb hna hterm_b
        obtain ⟨r, rfl, rfl⟩ := hedge
        by_cases hc : IsTerminal N (N.prod r)
        · exact hbdry r (by simpa [T, srcCx] using hna) (by simpa [T, prodCx] using hc)
        · exact hback r (ih (prodCx r).2 hb hc hterm_b)
    intro u hu
    obtain ⟨w, hwT, huw⟩ := hex_term u
    have hψ0 : ψ u = 0 :=
      hpath u.1 w.1 huw u.2 w.2 hu (by simpa [T] using hwT)
    exact abs_eq_zero.mp hψ0
  -- Deficiency one implies `dim (ker Y ∩ Δ) = 1`, spanned by `A *ᵥ Ψ`.
  have hfinrank : Module.finrank ℝ ↥(LinearMap.ker Y.mulVecLin ⊓ Δ) = 1 := by
    have hG : ∀ c c' : K, N.linkageGraph.Adj c c' ↔
        c ≠ c' ∧ ∃ r : ρ, (srcCx r = c ∧ prodCx r = c') ∨ (srcCx r = c' ∧ prodCx r = c) := by
      intro c c'
      simp only [ReactionNetwork.linkageGraph, SimpleGraph.fromRel_adj, ReactionNetwork.Reacts,
        srcCx, prodCx]
      constructor
      · rintro ⟨hne_cc', ⟨r, h1, h2⟩ | ⟨r, h1, h2⟩⟩
        · exact ⟨hne_cc', r, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
        · exact ⟨hne_cc', r, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
      · rintro ⟨hne_cc', r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨hne_cc', Or.inl ⟨r, congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
        · exact ⟨hne_cc', Or.inr ⟨r, congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
    have hrank := N.card_sub_card_sub_finrank_eq_finrank_ker_inf Subtype.val srcCx prodCx
      (fun _ => rfl) (fun _ => rfl) N.linkageGraph hG
    have hδ' : (Fintype.card K : ℤ) - Nat.card N.linkageGraph.ConnectedComponent -
        Module.finrank ℝ N.stoichiometricSubspace = 1 := by
      simpa [ReactionNetwork.deficiency, ReactionNetwork.numLinkageClasses,
        Nat.card_eq_fintype_card, K] using hδ
    rw [hδ'] at hrank
    exact_mod_cast hrank.symm
  have hYAΨ : Y *ᵥ (A *ᵥ Ψ) = 0 := by
    funext s
    rw [hYA_mulVec]
    have h := congrFun hma₀ s
    simpa [ReactionNetwork.massActionField, hrate_eq] using h
  have hAΨ_mem : A *ᵥ Ψ ∈ LinearMap.ker Y.mulVecLin ⊓ Δ :=
    ⟨LinearMap.mem_ker.mpr hYAΨ, hA_mem_Δ Ψ⟩
  have hAΨ_ne : A *ᵥ Ψ ≠ 0 := by
    intro h0
    have hzero := hkerA_nonterm Ψ h0 ⟨y₁, hy₁.1⟩ hy₁.2
    linarith [hΨ_pos ⟨y₁, hy₁.1⟩]
  have hker_scale : ∀ φ : K → ℝ, Y *ᵥ (A *ᵥ φ) = 0 →
      ∃ lam : ℝ, ∀ u : K, ¬ IsTerminal N u.1 → φ u = lam * Ψ u := by
    intro φ hYAφ
    have hmem : A *ᵥ φ ∈ LinearMap.ker Y.mulVecLin ⊓ Δ :=
      ⟨LinearMap.mem_ker.mpr hYAφ, hA_mem_Δ φ⟩
    have hv_ne : (⟨A *ᵥ Ψ, hAΨ_mem⟩ : ↥(LinearMap.ker Y.mulVecLin ⊓ Δ)) ≠ 0 := by
      intro h0
      exact hAΨ_ne (congrArg Subtype.val h0)
    obtain ⟨lam, hlam⟩ :=
      (finrank_eq_one_iff_of_ne_zero' ⟨A *ᵥ Ψ, hAΨ_mem⟩ hv_ne).mp hfinrank ⟨A *ᵥ φ, hmem⟩
    have hAe : A *ᵥ (φ - lam • Ψ) = 0 := by
      have heq' : lam • (A *ᵥ Ψ) = A *ᵥ φ := congrArg Subtype.val hlam
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, heq', sub_self]
    refine ⟨lam, fun u hu => ?_⟩
    have h0 := hkerA_nonterm (φ - lam • Ψ) hAe u hu
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  -- Step 3: Finite reachable class `R` from `x` and strictly positive stationary vector `π`.
  obtain ⟨w, hw_pos, hw_orth⟩ := hcons
  let Rset : Set (S → ℕ) := {z | Relation.ReflTransGen (Step N) x z}
  have hW_step : ∀ z z' : S → ℕ, Step N z z' →
      ∑ s : S, w s * (z' s : ℝ) = ∑ s : S, w s * (z s : ℝ) := by
    rintro z z' ⟨r, hr, rfl⟩
    have hsub : ∀ s : S, (((z - N.src r + N.prod r) s : ℕ) : ℝ) =
        (z s : ℝ) + ((N.prod r s : ℝ) - N.src r s) := by
      intro s
      have hle : N.src r s ≤ z s := hr s
      simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub hle]
      ring
    simp_rw [hsub, mul_add, Finset.sum_add_distrib, hw_orth r, add_zero]
  have hW_path : ∀ a b : S → ℕ, Relation.ReflTransGen (Step N) a b →
      ∑ s : S, w s * (b s : ℝ) = ∑ s : S, w s * (a s : ℝ) := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ ih => exact ih.trans (hW_step _ _ hstep)
  have hW_reach : ∀ z : S → ℕ, z ∈ Rset →
      ∑ s : S, w s * (z s : ℝ) = ∑ s : S, w s * (x s : ℝ) :=
    fun z hz => hW_path x z hz
  have hR_fin : Rset.Finite := by
    let B : S → ℕ := fun s => ⌈(∑ s' : S, w s' * (x s' : ℝ)) / w s⌉₊
    have hsub : Rset ⊆ Set.univ.pi fun s => Set.Iic (B s) := by
      intro z hz s _
      have hle1 : w s * (z s : ℝ) ≤ ∑ s' : S, w s' * (z s' : ℝ) :=
        Finset.single_le_sum (f := fun s' => w s' * (z s' : ℝ))
          (fun s' _ => mul_nonneg (hw_pos s').le (Nat.cast_nonneg _)) (Finset.mem_univ s)
      rw [hW_reach z hz] at hle1
      have hle2 : (z s : ℝ) ≤ (∑ s' : S, w s' * (x s' : ℝ)) / w s := by
        rw [le_div_iff₀ (hw_pos s)]
        linarith
      exact Nat.le_ceil _ |>.trans' (by exact_mod_cast le_trans hle2 (Nat.le_ceil _))
    exact (Set.Finite.pi fun s => Set.finite_Iic (B s)).subset hsub
  let R := ↥Rset
  let : Fintype R := hR_fin.fintype
  have hR_step : ∀ (z : R) (r : ρ), N.src r ≤ z.1 → z.1 - N.src r + N.prod r ∈ Rset :=
    fun z r hr => z.2.tail ⟨r, hr, rfl⟩
  let L : Matrix R R ℝ := fun z' z =>
    ∑ r : ρ, if N.src r ≤ z.1 then
      k' r * ((if z.1 - N.src r + N.prod r = z'.1 then (1 : ℝ) else 0) -
        (if z.1 = z'.1 then 1 else 0))
    else 0
  have hL_off : ∀ z' z : R, z' ≠ z → 0 ≤ L z' z := by
    intro z' z hne_z
    refine Finset.sum_nonneg fun r _ => ?_
    by_cases hr : N.src r ≤ z.1
    · have hne' : z.1 ≠ z'.1 := fun h => hne_z (Subtype.ext h.symm)
      simp only [hr, hne', ↓reduceIte, sub_zero]
      split_ifs
      · linarith [hk' r]
      · simp
    · simp [hr]
  have hL_col : ∀ z : R, ∑ z' : R, L z' z = 0 := by
    intro z
    simp only [L]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : N.src r ≤ z.1
    · let tgt : R := ⟨z.1 - N.src r + N.prod r, hR_step z r hr⟩
      simp only [hr, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : (∑ z' : R, if z.1 - N.src r + N.prod r = z'.1 then (1 : ℝ) else 0) = 1 := by
        have hiff : ∀ z' : R, (z.1 - N.src r + N.prod r = z'.1) ↔ tgt = z' := fun z' =>
          (Subtype.ext_iff (a1 := tgt) (a2 := z')).symm
        simp_rw [hiff]
        simp
      have h2 : (∑ z' : R, if z.1 = z'.1 then (1 : ℝ) else 0) = 1 := by
        have hiff : ∀ z' : R, (z.1 = z'.1) ↔ z = z' := fun z' =>
          (Subtype.ext_iff (a1 := z) (a2 := z')).symm
        simp_rw [hiff]
        simp
      rw [h1, h2, sub_self, mul_zero]
    · simp [hr]
  have hR_ne : Nonempty R := ⟨⟨x, Relation.ReflTransGen.refl⟩⟩
  have hL_det : L.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp
    ⟨1, one_ne_zero, funext fun z => by simpa [Matrix.vecMul, dotProduct] using hL_col z⟩
  obtain ⟨ψ₀, hψ₀_ne, hLψ₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hL_det
  let π : R → ℝ := fun z => |ψ₀ z|
  have hLπ : L *ᵥ π = 0 := laplacian_mulVec_abs L hL_off hL_col hLψ₀
  have hπ_nn : ∀ z : R, 0 ≤ π z := fun z => abs_nonneg _
  have hπ_back : ∀ z z' : R, Step N z.1 z'.1 → π z' = 0 → π z = 0 := by
    rintro z z' ⟨r, hr, hstep⟩ hz'
    by_cases hzz' : z = z'
    · rwa [hzz']
    · have hpos : 0 < L z' z := by
        have hle : k' r ≤ L z' z := by
          have hne' : z.1 ≠ z'.1 := fun h => hzz' (Subtype.ext h)
          have hmem := Finset.single_le_sum (f := fun r' : ρ => if N.src r' ≤ z.1 then
              k' r' * ((if z.1 - N.src r' + N.prod r' = z'.1 then (1 : ℝ) else 0) -
                (if z.1 = z'.1 then 1 else 0)) else 0)
            (fun r' _ => by
              by_cases hr' : N.src r' ≤ z.1
              · simp only [hr', hne', ↓reduceIte, sub_zero]
                split_ifs
                · linarith [hk' r']
                · simp
              · simp [hr']) (Finset.mem_univ r)
          have heq_r : (if N.src r ≤ z.1 then
              k' r * ((if z.1 - N.src r + N.prod r = z'.1 then (1 : ℝ) else 0) -
                (if z.1 = z'.1 then 1 else 0)) else 0) = k' r := by
            simp [hr, hstep.symm, hne']
          rw [heq_r] at hmem
          exact hmem
        linarith [hk' r]
      exact laplacian_zero_of_pos_entry L hL_off hLπ hπ_nn hzz' hpos hz'
  have hπ_back_path : ∀ a b : S → ℕ, Relation.ReflTransGen (Step N) a b →
      ∀ (ha : a ∈ Rset) (hb : b ∈ Rset), π ⟨b, hb⟩ = 0 → π ⟨a, ha⟩ = 0 := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _ h; exact h
    | @head a c hstep hrest ih =>
      intro ha hb hπb
      have hc : c ∈ Rset := ha.tail hstep
      exact hπ_back ⟨a, ha⟩ ⟨c, hc⟩ hstep (ih hc hb hπb)
  have hπ_pos : ∀ z : R, 0 < π z := by
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : R, ψ₀ z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hψ₀_ne (funext hall)
    have hπz₀ : 0 < π z₀ := abs_pos.mpr hz₀
    intro z
    refine lt_of_le_of_ne (hπ_nn z) ?_
    intro h0
    have hpath_z₀z : Relation.ReflTransGen (Step N) z₀.1 z.1 :=
      (hx z₀.1 z₀.2).trans z.2
    have hzero := hπ_back_path z₀.1 z.1 hpath_z₀z z₀.2 z.2 h0.symm
    linarith
  -- Step 4: Moment balance `Y *ᵥ (A *ᵥ Φ) = 0` and contradiction with `Ψ y₂ < Ψ y₁`.
  let Φ : K → ℝ := fun u => ∑ z : R, if u.1 ≤ z.1 then π z else 0
  have hYAΦ : Y *ᵥ (A *ᵥ Φ) = 0 := by
    funext s
    rw [hYA_mulVec]
    have hmom : ∑ z' : R, (z'.1 s : ℝ) * (L *ᵥ π) z' = 0 :=
      Finset.sum_eq_zero fun z' _ => by rw [congrFun hLπ z', Pi.zero_apply, mul_zero]
    have hmom_eq : ∑ z' : R, (z'.1 s : ℝ) * (L *ᵥ π) z' =
        ∑ r : ρ, k' r * Φ (srcCx r) * ((N.prod r s : ℝ) - N.src r s) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ z : R,
          ∑ z' : R, (z'.1 s : ℝ) * (L z' z * π z) =
            ∑ r : ρ, if N.src r ≤ z.1 then
              π z * (k' r * ((N.prod r s : ℝ) - N.src r s)) else 0 := by
        intro z
        simp only [L, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : N.src r ≤ z.1
        · let tgt : R := ⟨z.1 - N.src r + N.prod r, hR_step z r hr⟩
          have hrew : ∀ z' : R, (z'.1 s : ℝ) * ((if N.src r ≤ z.1 then
              k' r * ((if z.1 - N.src r + N.prod r = z'.1 then (1 : ℝ) else 0) -
                (if z.1 = z'.1 then 1 else 0)) else 0) * π z) =
              π z * k' r * ((if tgt = z' then (z'.1 s : ℝ) else 0) -
                (if z = z' then (z'.1 s : ℝ) else 0)) := by
            intro z'
            have h1 : (z.1 - N.src r + N.prod r = z'.1) ↔ tgt = z' :=
              (Subtype.ext_iff (a1 := tgt) (a2 := z')).symm
            have h2 : (z.1 = z'.1) ↔ z = z' :=
              (Subtype.ext_iff (a1 := z) (a2 := z')).symm
            simp only [hr, ↓reduceIte, h1, h2]
            split_ifs <;> ring
          simp_rw [hrew]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hsub : (tgt.1 s : ℝ) - (z.1 s : ℝ) = (N.prod r s : ℝ) - N.src r s := by
            have hle : N.src r s ≤ z.1 s := hr s
            simp only [tgt, Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub hle]
            ring
          simp only [hr, ↓reduceIte, hsub]
          ring
        · simp [hr]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Φ, srcCx]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [← hmom_eq]
    exact hmom
  obtain ⟨lam, hlam⟩ := hker_scale Φ hYAΦ
  by_contra hnot_off
  have hyx : y ≤ x := by
    intro s
    by_contra hlt
    exact hnot_off ⟨s, Nat.lt_of_not_ge hlt⟩
  have hΦy_pos : 0 < Φ ⟨y, hy.1⟩ := by
    have hle : π ⟨x, Relation.ReflTransGen.refl⟩ ≤ Φ ⟨y, hy.1⟩ := by
      have hsingle := Finset.single_le_sum (f := fun z : R => if y ≤ z.1 then π z else 0)
        (fun z _ => by split_ifs <;> [exact hπ_nn z; exact le_refl 0])
        (Finset.mem_univ (⟨x, Relation.ReflTransGen.refl⟩ : R))
      simpa [hyx] using hsingle
    linarith [hπ_pos ⟨x, Relation.ReflTransGen.refl⟩]
  have hlam_pos : 0 < lam := by
    have heq_y := hlam ⟨y, hy.1⟩ hy.2
    rw [heq_y] at hΦy_pos
    exact pos_of_mul_pos_left hΦy_pos (hΨ_pos ⟨y, hy.1⟩).le
  have hΦ_le : Φ ⟨y₁, hy₁.1⟩ ≤ Φ ⟨y₂, hy₂.1⟩ := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h1 : y₁ ≤ z.1
    · have h2 : y₂ ≤ z.1 := le_trans hdom h1
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact hπ_nn z
      · exact le_refl 0
  have heq1 := hlam ⟨y₁, hy₁.1⟩ hy₁.2
  have heq2 := hlam ⟨y₂, hy₂.1⟩ hy₂.2
  rw [heq1, heq2] at hΦ_le
  nlinarith

end WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted
