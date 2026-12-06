/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Domains.Biology.Dynamics.AsymmetricESS
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# The folk theorem of evolutionary game dynamics (parts a, b, c)

Proves parts (a), (b), and (c) of the Hofbauer–Sigmund (2003, §2.3) folk theorem for the
replicator equation `ẋ_i = x_i ((A x)_i - x · A x)` on the simplex `Δ`, complementing part (d)
proved in `Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable`:

* `IsNash.replicatorField_eq_zero`: every Nash equilibrium is a rest point.
* `IsStrictNash.asymptoticallyStable`: every strict Nash equilibrium is a pure vertex `e_k` and
  is Lyapunov stable and locally attracting (with exact `ℓ^∞` distance `‖x - e_k‖ = 1 - x_k`).
* `isNash_of_tendsto`: the limit of any interior forward orbit is a Nash equilibrium.

Sources: J. Hofbauer and K. Sigmund, "Evolutionary game dynamics", Bull. Amer. Math. Soc.
(N.S.) 40 (2003) 479–519, §2.3, p. 482 (statements (a)–(c)), eq. (2), p. 481.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open MathlibExt.Biology.Dynamics.AsymmetricESS (isMixed_single)
open MathlibExt.Biology.Dynamics.Replicator (continuous_mulVec_fitness meanFitness_mulVec)

variable {ι : Type*} [Fintype ι]

/-- `p` is a **strict Nash equilibrium** of `A`: `p ∈ Δ` and `q · A p < p · A p` for every
`q ∈ Δ` with `q ≠ p`. -/
def IsStrictNash (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  p ∈ simplex ι ∧ ∀ q ∈ simplex ι, q ≠ p → q ⬝ᵥ A *ᵥ p < p ⬝ᵥ A *ᵥ p

section Helpers

private lemma mem_simplex_of_isReplicatorSolution {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    (hx : IsReplicatorSolution A x) (hx₀ : x 0 ∈ simplex ι) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ simplex ι := by
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hmem := hsol.mem_simplex (continuous_mulVec_fitness A) hx₀.1 hx₀.2 ht
  exact ⟨hmem.1, hmem.2⟩

private lemma tendsto_sum_finset {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset β) {f : β → α → M} {a : β → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma IsStrictNash.exists_single [DecidableEq ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (h : IsStrictNash A p) :
    ∃ k : ι, p = Pi.single k 1 ∧ ∀ i, i ≠ k → (A *ᵥ p) i < (A *ᵥ p) k := by
  have hk_ex : ∃ k : ι, 0 < p k := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : ι, p i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (h.1.1 i)
    linarith [h.1.2]
  obtain ⟨k, hpk⟩ := hk_ex
  have hle : ∀ i : ι, (A *ᵥ p) i ≤ p ⬝ᵥ A *ᵥ p := by
    intro i
    by_cases heq : Pi.single i (1 : ℝ) = p
    · rw [← heq]
      simp [single_dotProduct]
    · have hlt := h.2 (Pi.single i 1) (isMixed_single i) heq
      simpa [single_dotProduct] using hlt.le
  have hp_eq : p = Pi.single k 1 := by
    by_contra hne
    have hlt_k : (A *ᵥ p) k < p ⬝ᵥ A *ᵥ p := by
      simpa [single_dotProduct] using h.2 (Pi.single k 1) (isMixed_single k) (Ne.symm hne)
    have hsum_lt : ∑ i : ι, p i * (A *ᵥ p) i < ∑ i : ι, p i * (p ⬝ᵥ A *ᵥ p) :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (h.1.1 i))
        ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hlt_k hpk⟩
    rw [← Finset.sum_mul, h.1.2, one_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  refine ⟨k, hp_eq, fun i hik => ?_⟩
  have hne : Pi.single i (1 : ℝ) ≠ p := by
    intro heq
    have h1 := congrFun (heq.trans hp_eq) i
    simp [hik] at h1
  have hlt := h.2 (Pi.single i 1) (isMixed_single i) hne
  simpa [hp_eq, single_dotProduct] using hlt

private lemma norm_sub_single_eq [DecidableEq ι] {y : ι → ℝ} (hy : y ∈ simplex ι) (k : ι) :
    ‖y - Pi.single k (1 : ℝ)‖ = 1 - y k := by
  have hyk_le : y k ≤ 1 := by
    have := Finset.single_le_sum (fun i _ => hy.1 i) (Finset.mem_univ k)
    linarith [hy.2]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply]
    by_cases hi : i = k
    · rw [hi, Pi.single_eq_same, abs_of_nonpos (by linarith)]
      ring_nf
      exact le_rfl
    · rw [Pi.single_eq_of_ne hi, sub_zero, abs_of_nonneg (hy.1 i)]
      have hle : y i + y k ≤ 1 := by
        have hpair : ({i, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun j _ _ => hy.1 j)
        rw [Finset.sum_pair hi, hy.2] at hsum
        exact hsum
      linarith
  · have h1 := norm_le_pi_norm (y - Pi.single k (1 : ℝ)) k
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.single_eq_same, abs_of_nonpos (by linarith)] at h1
    linarith

private lemma replicatorField_single_eq [DecidableEq ι] (A : Matrix ι ι ℝ) {y : ι → ℝ}
    (hy : y ∈ simplex ι) (k : ι) :
    replicatorField A y k =
      y k * ∑ i ∈ Finset.univ.erase k, y i * ((A *ᵥ y) k - (A *ᵥ y) i) := by
  rw [replicatorField_apply]
  congr 1
  have h1 : (A *ᵥ y) k - y ⬝ᵥ A *ᵥ y = ∑ i : ι, y i * ((A *ᵥ y) k - (A *ᵥ y) i) := by
    calc
      (A *ᵥ y) k - y ⬝ᵥ A *ᵥ y = (∑ i : ι, y i) * (A *ᵥ y) k - ∑ i : ι, y i * (A *ᵥ y) i := by
        rw [hy.2, one_mul]; rfl
      _ = ∑ i : ι, y i * (A *ᵥ y) k - ∑ i : ι, y i * (A *ᵥ y) i := by rw [Finset.sum_mul]
      _ = ∑ i : ι, (y i * (A *ᵥ y) k - y i * (A *ᵥ y) i) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i : ι, y i * ((A *ᵥ y) k - (A *ᵥ y) i) := by
        apply Finset.sum_congr rfl; intro i _; ring
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, mul_zero, zero_add]

end Helpers

/-- **Folk theorem (a)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A` and
every Nash equilibrium `p` of `A`, `p` is a rest point of the replicator equation:
`F(p) = 0`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem IsNash.replicatorField_eq_zero {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (h : IsNash A p) : replicatorField A p = 0 := by
  obtain ⟨hp, hpayoff⟩ := isNash_iff_forall_pure_payoff_le.mp h
  have hsum_zero : ∑ i : ι, p i * (p ⬝ᵥ A *ᵥ p - (A *ᵥ p) i) = 0 := by
    calc
      ∑ i : ι, p i * (p ⬝ᵥ A *ᵥ p - (A *ᵥ p) i)
          = ∑ i : ι, (p i * (p ⬝ᵥ A *ᵥ p) - p i * (A *ᵥ p) i) := by
            apply Finset.sum_congr rfl; intro i _; ring
      _ = (∑ i : ι, p i) * (p ⬝ᵥ A *ᵥ p) - p ⬝ᵥ A *ᵥ p := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
      _ = 0 := by rw [hp.2, one_mul, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (sub_nonneg.mpr (hpayoff i))).mp hsum_zero
  funext i
  have hi := hzero i (Finset.mem_univ i)
  rw [replicatorField_apply, Pi.zero_apply]
  linarith

/-- **Folk theorem (b)**, a corollary of the asymptotic stability of every ESS (Hofbauer and
Sigmund 2003, §2.3). For every payoff matrix `A` and every strict Nash equilibrium `p` of `A`,
`p` is Lyapunov stable on `Δ`, and there is `δ > 0` such that every solution of the replicator
equation starting in `Δ` within `δ` of `p` converges to `p`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem IsStrictNash.asymptoticallyStable {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (h : IsStrictNash A p) :
    IsLyapunovStable A p ∧ ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsReplicatorSolution A x →
      x 0 ∈ simplex ι → ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p) := by
  classical
  obtain ⟨k, hp_eq, hgap⟩ := h.exists_single
  let S := Finset.univ.erase k
  by_cases hS : S.Nonempty
  · let c : ℝ := (S.inf' hS fun i => (A *ᵥ p) k - (A *ᵥ p) i) / 2
    have hc : 0 < c := half_pos ((Finset.lt_inf'_iff hS).mpr fun i hi =>
      sub_pos.mpr (hgap i (Finset.mem_erase.mp hi).1))
    have hcont_diff : ∀ i ∈ S, Continuous fun y : ι → ℝ => (A *ᵥ y) k - (A *ᵥ y) i := fun i _ =>
      ((continuous_apply k).comp (continuous_mulVec_fitness A)).sub
        ((continuous_apply i).comp (continuous_mulVec_fitness A))
    have hopen : IsOpen {y : ι → ℝ | ∀ i ∈ S, c < (A *ᵥ y) k - (A *ᵥ y) i} := by
      have hset : {y : ι → ℝ | ∀ i ∈ S, c < (A *ᵥ y) k - (A *ᵥ y) i} =
          ⋂ i ∈ S, {y : ι → ℝ | c < (A *ᵥ y) k - (A *ᵥ y) i} := by
        ext y; simp
      rw [hset]
      exact isOpen_biInter_finset fun i hi => isOpen_lt continuous_const (hcont_diff i hi)
    have hp_in : p ∈ {y : ι → ℝ | ∀ i ∈ S, c < (A *ᵥ y) k - (A *ᵥ y) i} := by
      intro i hi
      have hle : S.inf' hS (fun j => (A *ᵥ p) k - (A *ᵥ p) j) ≤ (A *ᵥ p) k - (A *ᵥ p) i :=
        Finset.inf'_le _ hi
      dsimp only [c] at hc ⊢
      linarith
    obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.isOpen_iff.mp hopen p hp_in
    let r₀ : ℝ := min (ε₀ / 2) (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hε₀_pos) (by norm_num)
    have hr₀_lt_ε₀ : r₀ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
    have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_right _ _
    have hderiv_r₀ : ∀ {y : ι → ℝ}, y ∈ simplex ι → ‖y - p‖ ≤ r₀ →
        (c / 2) * (1 - y k) ≤ replicatorField A y k := by
      intro y hy hdist
      have hball' : ∀ i ∈ S, c < (A *ᵥ y) k - (A *ᵥ y) i :=
        hball (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hdist hr₀_lt_ε₀)
      rw [replicatorField_single_eq A hy k]
      have hsum_S : ∑ i ∈ S, y i = 1 - y k := by
        have := Finset.add_sum_erase (s := Finset.univ) (f := y) (a := k) (Finset.mem_univ k)
        linarith [hy.2]
      have h1_sub_nn : 0 ≤ 1 - y k := by
        rw [← hsum_S]
        exact Finset.sum_nonneg fun i _ => hy.1 i
      have hsum_ge : c * (1 - y k) ≤ ∑ i ∈ S, y i * ((A *ᵥ y) k - (A *ᵥ y) i) := by
        have h1 : ∑ i ∈ S, y i * c ≤ ∑ i ∈ S, y i * ((A *ᵥ y) k - (A *ᵥ y) i) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hball' i hi).le (hy.1 i)
        rw [← Finset.sum_mul, hsum_S] at h1
        linarith
      have hyk_ge : 1 / 2 ≤ y k := by
        have hnorm : 1 - y k = ‖y - p‖ := by rw [hp_eq, norm_sub_single_eq hy k]
        linarith
      calc
        (c / 2) * (1 - y k) = (1 / 2) * (c * (1 - y k)) := by ring
        _ ≤ y k * ∑ i ∈ S, y i * ((A *ᵥ y) k - (A *ᵥ y) i) :=
          mul_le_mul hyk_ge hsum_ge (mul_nonneg hc.le h1_sub_nn) (by linarith)
    have hdecay : ∀ {r : ℝ}, 0 < r → r ≤ r₀ → ∀ (x : ℝ → ι → ℝ), IsReplicatorSolution A x →
        x 0 ∈ simplex ι → ‖x 0 - p‖ < r →
        ∀ t, 0 ≤ t → ‖x t - p‖ ≤ ‖x 0 - p‖ * Real.exp (-(c / 2) * t) := by
      intro r hr hr_le x hx hx₀ hlt0
      have hmem : ∀ s, 0 ≤ s → x s ∈ simplex ι := fun s hs =>
        mem_simplex_of_isReplicatorSolution hx hx₀ hs
      have hnorm_eq : ∀ s, 0 ≤ s → ‖x s - p‖ = 1 - x s k := fun s hs => by
        rw [hp_eq, norm_sub_single_eq (hmem s hs) k]
      have hstay : ∀ t, 0 ≤ t → ‖x t - p‖ < r := by
        intro t ht
        by_contra hnot
        push Not at hnot
        let E : Set ℝ := {s ∈ Set.Icc 0 t | r ≤ 1 - x s k}
        have hcont_k : ContinuousOn (fun s => 1 - x s k) (Set.Icc 0 t) :=
          continuousOn_const.sub fun s hs => (hx k s hs.1).continuousAt.continuousWithinAt
        have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by rwa [← hnorm_eq t ht]⟩
        have hE_closed : IsClosed E :=
          hcont_k.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hE_bdd : BddBelow E := ⟨0, fun s hs => hs.1.1⟩
        let t₀ := sInf E
        have ht₀_mem : t₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
        have ht₀_nn : 0 ≤ t₀ := ht₀_mem.1.1
        have ht₀_le : t₀ ≤ t := ht₀_mem.1.2
        have hle_on : ∀ s ∈ Set.Icc 0 t₀, 1 - x s k ≤ r := by
          intro s hs
          by_cases hlt : s < t₀
          · by_contra hgt
            push Not at hgt
            exact not_lt.mpr (csInf_le hE_bdd ⟨⟨hs.1, le_of_lt (hlt.trans_le ht₀_le)⟩, hgt.le⟩) hlt
          · have hs_eq : s = t₀ := le_antisymm hs.2 (not_lt.mp hlt)
            subst hs_eq
            by_cases ht₀0 : t₀ = 0
            · rw [ht₀0, ← hnorm_eq 0 le_rfl]
              exact hlt0.le
            · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nn (Ne.symm ht₀0)
              have hcont0 : ContinuousWithinAt (fun u => 1 - x u k) (Set.Ico 0 t₀) t₀ :=
                (continuousAt_const.sub (hx k t₀ ht₀_nn).continuousAt).continuousWithinAt
              have hnhds : Filter.NeBot (𝓝[Set.Ico 0 t₀] t₀) := by
                rw [nhdsWithin_Ico_eq_nhdsLT ht₀_pos]
                infer_instance
              exact le_of_tendsto hcont0 (eventually_nhdsWithin_of_forall fun u hu => by
                by_contra hgt
                push Not at hgt
                exact not_lt.mpr
                  (csInf_le hE_bdd ⟨⟨hu.1, le_of_lt (hu.2.trans_le ht₀_le)⟩, hgt.le⟩) hu.2)
        have hmono : MonotoneOn (fun s => x s k) (Set.Icc 0 t₀) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
            (fun s hs => (hx k s hs.1).continuousAt.continuousWithinAt)
            (fun s hs => (hx k s (interior_subset hs).1).hasDerivWithinAt)
            (fun s hs => by
              have hsIcc := interior_subset hs
              have hle_r₀ : ‖x s - p‖ ≤ r₀ := by
                rw [hnorm_eq s hsIcc.1]
                exact (hle_on s hsIcc).trans hr_le
              have hnn : 0 ≤ 1 - x s k := by rw [← hnorm_eq s hsIcc.1]; exact norm_nonneg _
              exact (mul_nonneg (half_pos hc).le hnn).trans (hderiv_r₀ (hmem s hsIcc.1) hle_r₀))
        have hxk_le := hmono ⟨le_rfl, ht₀_nn⟩ ⟨ht₀_nn, le_rfl⟩ ht₀_nn
        have h0_lt : 1 - x 0 k < r := by rwa [← hnorm_eq 0 le_rfl]
        linarith [ht₀_mem.2]
      let g : ℝ → ℝ := fun s => Real.exp ((c / 2) * s) * (1 - x s k)
      have hg_deriv : ∀ s, 0 ≤ s →
          HasDerivAt g (Real.exp ((c / 2) * s) *
            ((c / 2) * (1 - x s k) - replicatorField A (x s) k)) s := by
        intro s hs
        have hexp : HasDerivAt (fun u => Real.exp ((c / 2) * u))
            (Real.exp ((c / 2) * s) * (c / 2)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (c / 2)).exp
        have hsub : HasDerivAt (fun u => 1 - x u k) (-replicatorField A (x s) k) s := by
          simp only [sub_eq_add_neg]
          exact (hx k s hs).neg.const_add (1 : ℝ)
        convert hexp.mul hsub using 1
        ring
      have hg_anti : MonotoneOn (fun s => -g s) (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun s hs => (hg_deriv s hs).neg.continuousAt.continuousWithinAt)
          (fun s hs =>
            (hg_deriv s (le_of_lt (by simpa [interior_Ici] using hs))).neg.hasDerivWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
            have hle_r₀ : ‖x s - p‖ ≤ r₀ := (hstay s hs0).le.trans hr_le
            have hd := hderiv_r₀ (hmem s hs0) hle_r₀
            have hpos_e : 0 ≤ Real.exp ((c / 2) * s) := (Real.exp_pos _).le
            nlinarith)
      intro t ht
      have hle_g : g t ≤ g 0 := by
        have := hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
        linarith
      simp only [g, mul_zero, Real.exp_zero, one_mul] at hle_g
      rw [hnorm_eq t ht, hnorm_eq 0 le_rfl]
      have hmul := mul_le_mul_of_nonneg_right hle_g (Real.exp_pos (-(c / 2) * t)).le
      have hcancel : Real.exp ((c / 2) * t) * (1 - x t k) * Real.exp (-(c / 2) * t) =
          1 - x t k := by
        rw [mul_right_comm, ← Real.exp_add]
        have : (c / 2) * t + -(c / 2) * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
    refine ⟨⟨h.1, fun ε hε => ⟨min ε r₀, lt_min hε hr₀_pos, fun x hx hx₀ hlt t ht => ?_⟩⟩,
      r₀, hr₀_pos, fun x hx hx₀ hlt => ?_⟩
    · have hbd := hdecay (lt_min hε hr₀_pos) (min_le_right ε r₀) x hx hx₀ hlt t ht
      have hexp1 : Real.exp (-(c / 2) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hc, ht])
      have h1 : ‖x 0 - p‖ * Real.exp (-(c / 2) * t) ≤ ‖x 0 - p‖ := by
        nlinarith [norm_nonneg (x 0 - p)]
      have h2 : ‖x 0 - p‖ < ε := lt_of_lt_of_le hlt (min_le_left ε r₀)
      linarith
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hexp0 : Tendsto (fun t : ℝ => ‖x 0 - p‖ * Real.exp (-(c / 2) * t)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ => -(c / 2) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc)) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul ‖x 0 - p‖
      exact squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _)
        (eventually_atTop.mpr ⟨0, fun t ht => hdecay hr₀_pos le_rfl x hx hx₀ hlt t ht⟩) hexp0
  · -- `S = ∅`: `ι` has a single element `k`, so `simplex ι = {p}`.
    have huniv : (Finset.univ : Finset ι) = {k} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hne
      exact hS ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩⟩
    have huniq : ∀ y ∈ simplex ι, y = p := by
      intro y hy
      have hyk : y k = 1 := by
        have := hy.2
        rwa [huniv, Finset.sum_singleton] at this
      rw [hp_eq]
      funext i
      have hik : i = k := by
        by_contra hne
        exact hS ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩⟩
      rw [hik, hyk, Pi.single_eq_same]
    refine ⟨⟨h.1, fun ε hε => ⟨1, zero_lt_one, fun x hx hx₀ _ t ht => ?_⟩⟩,
      1, zero_lt_one, fun x hx hx₀ _ => ?_⟩
    · rw [huniq (x t) (mem_simplex_of_isReplicatorSolution hx hx₀ ht), sub_self, norm_zero]
      exact hε
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
      exact (huniq (x t) (mem_simplex_of_isReplicatorSolution hx hx₀ ht)).symm

/-- **Folk theorem (c)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A`, if a
solution `x` of the replicator equation starts at an interior state (`x 0 ∈ Δ` and `x 0 i > 0`
for all `i`) and converges to `p` as `t → ∞`, then `p` is a Nash equilibrium of `A`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem isNash_of_tendsto {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {p : ι → ℝ}
    (hx : IsReplicatorSolution A x) (hx₀ : x 0 ∈ simplex ι) (hpos : ∀ i, 0 < x 0 i)
    (hlim : Tendsto x atTop (𝓝 p)) : IsNash A p := by
  have hxmem : ∀ t, 0 ≤ t → x t ∈ simplex ι := fun t ht =>
    mem_simplex_of_isReplicatorSolution hx hx₀ ht
  have hp_mem : p ∈ simplex ι := by
    refine ⟨fun i => ?_, ?_⟩
    · exact ge_of_tendsto (((continuous_apply i).tendsto p).comp hlim)
        (eventually_atTop.mpr ⟨0, fun t ht => (hxmem t ht).1 i⟩)
    · have hsum := tendsto_sum_finset Finset.univ fun i _ =>
        ((continuous_apply i).tendsto p).comp hlim
      have h1 : Tendsto (fun t => ∑ i : ι, x t i) atTop (𝓝 (1 : ℝ)) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht => (hxmem t ht).2.symm⟩)
      exact tendsto_nhds_unique hsum h1
  refine isNash_iff_forall_pure_payoff_le.mpr ⟨hp_mem, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  let gain (y : ι → ℝ) : ℝ := (A *ᵥ y) i - y ⬝ᵥ A *ᵥ y
  let c : ℝ := gain p / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hlt)
  have hcp : c < gain p := half_lt_self (sub_pos.mpr hlt)
  have hf := continuous_mulVec_fitness A
  have hgain : Continuous gain :=
    ((continuous_apply i).comp hf).sub (continuous_id.dotProduct hf)
  have hev : ∀ᶠ t in atTop, c < gain (x t) :=
    ((hgain.tendsto p).comp hlim).eventually (isOpen_Ioi.mem_nhds hcp)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hxi : ∀ t, 0 ≤ t → 0 < x t i := fun t ht => hsol.pos_of_pos hf (hpos i) ht
  have hxle : ∀ t, 0 ≤ t → x t i ≤ 1 := fun t ht => by
    have := Finset.single_le_sum (fun j _ => (hxmem t ht).1 j) (Finset.mem_univ i)
    linarith [(hxmem t ht).2]
  have hlog : ∀ t, 0 ≤ t → HasDerivAt (fun u => Real.log (x u i)) (gain (x t)) t := by
    intro t ht
    have hd := (hsol.hasDerivAt i t ht).log (hxi t ht).ne'
    rwa [meanFitness_mulVec, mul_div_cancel_left₀ _ (hxi t ht).ne'] at hd
  have hbound := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => Real.log (x t i))
    (fun t ht => (hlog t (hT_nn.trans ht)).continuousAt.continuousWithinAt)
    (fun t ht =>
      (hlog t (hT_nn.trans (interior_subset ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have htT : T ≤ t := interior_subset ht
      rw [(hlog t (hT_nn.trans htT)).deriv]
      exact (hT₀ t ((le_max_left T₀ 0).trans htT)).le)
  have hlog_le : ∀ t, 0 ≤ t → Real.log (x t i) ≤ 0 := fun t ht =>
    Real.log_nonpos (hxi t ht).le (hxle t ht)
  let Δt : ℝ := (1 - Real.log (x T i)) / c
  have hΔt : 0 ≤ Δt := div_nonneg (by linarith [hlog_le T hT_nn]) hc.le
  have h1 := hbound T (le_rfl : T ∈ Set.Ici T) (T + Δt)
    (by change T ≤ T + Δt; linarith) (by linarith)
  have hcΔ : c * (T + Δt - T) = 1 - Real.log (x T i) := by
    rw [add_sub_cancel_left]
    exact mul_div_cancel₀ _ hc.ne'
  have hlog_TΔ : Real.log (x (T + Δt) i) ≤ 0 := hlog_le (T + Δt) (by linarith)
  linarith

end WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted
