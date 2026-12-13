/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalancedGlobal
public import Domains.Biology.Dynamics.WeaklyReversibleSiphons
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The global attractor conjecture for one linkage class

Let a mass-action system with positive rate constants `k` have a positive complex-balanced point
`c*`, be weakly reversible, and have a single linkage class (its linkage graph is
preconnected). Anderson (2011) proved that every solution from a positive state converges to the
positive equilibrium of its stoichiometric compatibility class. This file proves that theorem
(`gac_single_linkage`).

Write `G` for the pseudo-Helmholtz function, `Q_r`, `P_r` for the pairings of the reactant and
product complexes of `r` with `log c - log c*`, and `κ_r` for the rate of `r` at `c*`. The
argument differs from Anderson's tier analysis along sequences; it is pointwise:

1. If one `ω`-limit point is on the boundary, all are (`exists_zero_of_mapClusterPt`), since a
   positive one attracts the solution (`ComplexBalancedGlobal.tendsto_equilibrium_of_omega_pos`).
2. Near the boundary of a compatibility class the spread `max_r |P_r - Q_r|` is large
   (`exists_spread_of_near_boundary`, a Horn–Jackson computation against the positive
   equilibrium of the class).
3. A large spread makes `-Ġ` exceed any multiple of the largest monomial
   (`exists_dissipation_bound`): an empty gap in the values `Q_r`, `P_r` splits the complexes, and
   with one linkage class a reaction crosses the gap downwards (`exists_reaction_leaving`). The
   speed is at most a multiple of the largest monomial (`norm_massActionField_le`), so
   eventually `Ġ ≤ -(C + 1) ‖ẋ‖`.
4. Then the solution moves at most `(G(x t) - G(x s)) / (C + 1)` (`norm_sub_le_of_dissipation`),
   while `G` exceeds `G(z)` by at most `C ‖x - z‖` near a boundary point `z`
   (`exists_pseudoHelmholtz_sub_le`). Together they force `x t = z` for a late visit near `z`,
   which contradicts positivity (`pos_of_mapClusterPt`).

Weak reversibility is a hypothesis here; it follows from complex balance, but that implication is
not proved in this file.

## Main results

* `gac_single_linkage`: the global attractor theorem for one linkage class.
* `pos_of_mapClusterPt`: persistence, every `ω`-limit point of a positive solution is positive.
* `tendsto_monomial_zero_of_boundary_omega`: if some `ω`-limit point is on the boundary, every
  reactant monomial tends to `0` (from `WeaklyReversibleSiphons` and
  `ComplexBalancedGlobal`; not needed for the main theorem).
* The steps above, each stated on its own.

## References

* D. F. Anderson, "A proof of the global attractor conjecture in the single linkage class
  case", SIAM J. Appl. Math. 71 (2011) 1487–1508.
* F. Horn and R. Jackson, "General mass action kinetics", Arch. Rational Mech. Anal. 47 (1972)
  81–116.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.ComplexBalancedGlobal
open Domains.Biology.Dynamics.WeaklyReversibleSiphons
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open ReactionNetwork
open Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.SingleLinkageGAC

variable {S ρ : Type*}

/-- The reactant monomial `∏_s c_s ^ (src r)_s` of reaction `r`. -/
noncomputable def monomial [Fintype S] (N : ReactionNetwork S ρ) (r : ρ) (c : S → ℝ) : ℝ :=
  ∏ s, c s ^ N.src r s

theorem continuous_monomial [Fintype S] (N : ReactionNetwork S ρ) (r : ρ) :
    Continuous (monomial N r) :=
  continuous_finsetProd _ fun s _ => (continuous_apply s).pow _

/-- A nonnegative solution from a positive state, in the sense of `SiphonPersistence`. -/
private theorem isSolution_of_hasDerivWithinAt [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) :
    IsSolution N (massActionRate N k) (x 0) x :=
  ⟨rfl, fun t ht => ⟨hnn t ht, by rw [field_massActionRate]; exact hx t ht⟩⟩

/-- A solution of the complex-balanced system from a positive state stays in the compact
sublevel set `{c ≥ 0 | G(c) ≤ G(x 0)}` of the pseudo-Helmholtz function. -/
private theorem mem_sublevel [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ pseudoHelmholtz cstar c ≤ pseudoHelmholtz cstar (x 0)} := by
  exact ⟨fun s => (hpos t ht s).le, antitoneOn_pseudoHelmholtz_within N hk hcstar hcb hx hpos
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht⟩

/-- If one `ω`-limit point of a positive solution of a complex-balanced system has a zero
coordinate, then so does every `ω`-limit point: a positive one would attract the solution
(`tendsto_equilibrium_of_omega_pos`) and be the only one. -/
theorem exists_zero_of_mapClusterPt [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) {y : S → ℝ} (hy : MapClusterPt y atTop x)
    {j : S} (hj : y j = 0) {q : S → ℝ} (hq : MapClusterPt q atTop x) : ∃ i, q i = 0 := by
  by_contra! hne
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    (isClosed_le continuous_const (continuous_apply i)).mem_of_mapClusterPt hq
      ((eventually_ge_atTop 0).mono fun t ht => (hpos t ht i).le)
  have hqpos : ∀ i, 0 < q i := fun i => lt_of_le_of_ne (hq0 i) (hne i).symm
  obtain ⟨-, -, htend⟩ := tendsto_equilibrium_of_omega_pos N hk hcstar hcb hx hpos hqpos hq
  have hyq : y = q := eq_of_nhds_neBot (ClusterPt.mono hy htend)
  exact (hqpos j).ne' (hyq ▸ hj)

/-- **Boundary `ω`-limit points make every monomial vanish** (Anderson 2011, combining the
siphon step with the attraction of positive `ω`-limit points). For a complex-balanced, weakly
reversible mass-action system with a single linkage class and positive rate constants, if a
positive solution has an `ω`-limit point with a zero coordinate, then every reactant monomial
tends to `0` along the solution. -/
theorem tendsto_monomial_zero_of_boundary_omega [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ}
    (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hWR : N.IsWeaklyReversible) (hconn : N.linkageGraph.Preconnected) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) {y : S → ℝ} (hy : MapClusterPt y atTop x)
    {j : S} (hj : y j = 0) (r : ρ) :
    Tendsto (fun t => monomial N r (x t)) atTop (𝓝 0) := by
  set K := {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ pseudoHelmholtz cstar c ≤ pseudoHelmholtz cstar (x 0)}
  have hK : IsCompact K := isCompact_pseudoHelmholtz_sublevel hcstar _
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht => mem_sublevel N hk hcstar hcb hx hpos ht
  have hbdd : Bornology.IsBounded (x '' Ici 0) :=
    hK.isBounded.subset (by rintro _ ⟨t, ht, rfl⟩; exact hxK t ht)
  have hsol := isSolution_of_hasDerivWithinAt N k hx fun t ht s => (hpos t ht s).le
  -- every `ω`-limit point has a zero coordinate
  have hbdry : ∀ {q}, MapClusterPt q atTop x → ∃ i, q i = 0 := fun hq =>
    exists_zero_of_mapClusterPt N hk hcstar hcb hx hpos hy hj hq
  -- so every monomial vanishes at every `ω`-limit point
  have hzero : ∀ q, MapClusterPt q atTop x → monomial N r q = 0 := fun q hq =>
    (massActionField_eq_zero_of_mapClusterPt (N := N) hk hWR hconn (fun s => hpos 0 le_rfl s)
      hsol hbdd hq (hbdry hq)).1 r
  -- compactness turns this into convergence
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hfar
  set F := K ∩ {c | ε ≤ dist (monomial N r c) 0}
  have hF : IsCompact F := hK.inter_right
    (isClosed_le continuous_const ((continuous_monomial N r).dist continuous_const))
  have hfreq : ∃ᶠ t in atTop, x t ∈ F := by
    rw [frequently_atTop]
    intro T
    obtain ⟨t, ht, hd⟩ := hfar (max T 0)
    exact ⟨t, (le_max_left _ _).trans ht, hxK t ((le_max_right _ _).trans ht), hd⟩
  obtain ⟨q, hqF, hq⟩ := hF.exists_mapClusterPt_of_frequently hfreq
  have h : ε ≤ dist (monomial N r q) 0 := hqF.2
  rw [hzero q hq, dist_self] at h
  linarith

/-! ### The Horn–Jackson dissipation, reaction by reaction -/

/-- The pairing `∑_s z_s μ_s` of a complex `z` with a vector `μ`. -/
noncomputable def pairing [Fintype S] (μ : S → ℝ) (z : S → ℕ) : ℝ :=
  ∑ s, (z s : ℝ) * μ s

/-- The log-ratio `log c - log c*`. -/
noncomputable def logRatio (cstar c : S → ℝ) : S → ℝ :=
  fun s => Real.log (c s) - Real.log (cstar s)

private theorem rate_eq_mul_exp_pairing [Fintype S] (N : ReactionNetwork S ρ) {k : ρ → ℝ}
    {cstar c : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hc : ∀ s, 0 < c s) (r : ρ) :
    N.rate k c r = N.rate k cstar r * Real.exp (pairing (logRatio cstar c) (N.src r)) := by
  simp only [rate, pairing, logRatio, Real.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hc s), Real.exp_log (hcstar s), ← mul_pow,
    mul_div_cancel₀ _ (hcstar s).ne']

private theorem helmholtzRate_eq_sum_pairing [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) (cstar c : S → ℝ) :
    N.helmholtzRate k cstar c = ∑ r, N.rate k c r *
      (pairing (logRatio cstar c) (N.prod r) - pairing (logRatio cstar c) (N.src r)) := by
  simp only [helmholtzRate, massActionField, rate, pairing, logRatio, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The Horn–Jackson identity `Ġ = -∑_r κ_r (e^{P_r} - e^{Q_r} - e^{Q_r} (P_r - Q_r))`, with
`κ_r = rate k c* r`, `Q_r = ⟨src r, log c - log c*⟩`, `P_r = ⟨prod r, log c - log c*⟩`. -/
theorem helmholtzRate_eq_neg_sum_pairing [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) :
    N.helmholtzRate k cstar c = -∑ r, N.rate k cstar r *
      (Real.exp (pairing (logRatio cstar c) (N.prod r)) -
        Real.exp (pairing (logRatio cstar c) (N.src r)) -
        Real.exp (pairing (logRatio cstar c) (N.src r)) *
          (pairing (logRatio cstar c) (N.prod r) - pairing (logRatio cstar c) (N.src r))) := by
  set μ := logRatio cstar c
  have key := N.sum_rate_mul_prod_eq hcb (fun z => Real.exp (pairing μ z))
  rw [helmholtzRate_eq_sum_pairing]
  simp only [rate_eq_mul_exp_pairing N hcstar hc, mul_sub, Finset.sum_sub_distrib, key]
  rw [← sub_eq_zero]
  simp only [neg_sub, mul_assoc]
  ring

private theorem exp_gap_nonneg_aux (a b : ℝ) :
    0 ≤ Real.exp b - Real.exp a - Real.exp a * (b - a) := by
  have h := Real.add_one_le_exp (b - a)
  have he : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  nlinarith [Real.exp_pos a]

private theorem rate_pos_aux [Fintype S] (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) (r : ρ) : 0 < N.rate k c r := by
  exact mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hc s) _)

/-- **One reaction bounds the dissipation.** For every reaction `r`,
`-Ġ ≥ κ_r e^{Q_r} (Q_r - P_r - 1)`. -/
theorem neg_helmholtzRate_ge [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {c : S → ℝ} (hc : ∀ s, 0 < c s) (r : ρ) :
    N.rate k cstar r * Real.exp (pairing (logRatio cstar c) (N.src r)) *
        (pairing (logRatio cstar c) (N.src r) - pairing (logRatio cstar c) (N.prod r) - 1) ≤
      -N.helmholtzRate k cstar c := by
  rw [helmholtzRate_eq_neg_sum_pairing N hcstar hcb hc, neg_neg]
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => N.rate k cstar r *
      (Real.exp (pairing (logRatio cstar c) (N.prod r)) -
        Real.exp (pairing (logRatio cstar c) (N.src r)) -
        Real.exp (pairing (logRatio cstar c) (N.src r)) *
          (pairing (logRatio cstar c) (N.prod r) - pairing (logRatio cstar c) (N.src r))))
    (fun r _ => mul_nonneg (rate_pos_aux N hk hcstar r).le (exp_gap_nonneg_aux _ _))
    (Finset.mem_univ r))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (rate_pos_aux N hk hcstar r).le
  nlinarith [Real.exp_pos (pairing (logRatio cstar c) (N.prod r))]

/-- **Speed is bounded by the largest monomial.** If every `Q_r` is at most `L`, then
`‖f(c)‖ ≤ (∑_r κ_r ‖prod r - src r‖) e^L`. -/
theorem norm_massActionField_le [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) {L : ℝ}
    (hL : ∀ r, pairing (logRatio cstar c) (N.src r) ≤ L) :
    ‖N.massActionField k c‖ ≤
      (∑ r, N.rate k cstar r * ‖fun s => (N.prod r s : ℝ) - N.src r s‖) * Real.exp L := by
  have hf : N.massActionField k c =
      ∑ r, N.rate k c r • fun s => (N.prod r s : ℝ) - N.src r s := by
    funext s
    simp [massActionField, rate, Finset.sum_apply]
  rw [hf, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (rate_pos_aux N hk hc r).le,
    rate_eq_mul_exp_pairing N hcstar hc]
  have := Real.exp_le_exp.2 (hL r)
  have h0 := (rate_pos_aux N hk hcstar r).le
  have h1 := norm_nonneg (fun s => (N.prod r s : ℝ) - N.src r s)
  calc N.rate k cstar r * Real.exp (pairing (logRatio cstar c) (N.src r)) *
        ‖fun s => (N.prod r s : ℝ) - N.src r s‖
      ≤ N.rate k cstar r * Real.exp L * ‖fun s => (N.prod r s : ℝ) - N.src r s‖ := by gcongr
    _ = _ := by ring

/-! ### One linkage class: some reaction leaves every proper set of complexes -/

/-- **A reaction leaves every proper set of complexes** of a weakly reversible network with a
single linkage class: if a predicate `T` holds at some complex and fails at another, some
reaction has its source in `T` and its product outside. -/
theorem exists_reaction_leaving (N : ReactionNetwork S ρ) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) (T : (S → ℕ) → Prop)
    (hin : ∃ r, T (N.src r) ∨ T (N.prod r)) (hout : ∃ r, ¬ T (N.src r) ∨ ¬ T (N.prod r)) :
    ∃ r, T (N.src r) ∧ ¬ T (N.prod r) := by
  by_contra! hcl
  -- forward closed along reactions, hence along paths
  have hpath : ∀ {a b : S → ℕ}, Relation.ReflTransGen N.Reacts a b → T a → T b := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ hr ih =>
      obtain ⟨r, hs, hp⟩ := hr
      exact fun ha => hp ▸ hcl r (hs ▸ ih ha)
  have hiff : ∀ r, T (N.src r) ↔ T (N.prod r) := fun r =>
    ⟨hcl r, hpath (hWR r)⟩
  have hadj : ∀ {c c' : N.complexes}, N.linkageGraph.Adj c c' →
      (T (c : S → ℕ) ↔ T (c' : S → ℕ)) := by
    intro c c' h
    simp only [ReactionNetwork.linkageGraph, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨-, ⟨r, hs, hp⟩ | ⟨r, hs, hp⟩⟩
    · rw [← hs, ← hp]; exact hiff r
    · rw [← hs, ← hp]; exact (hiff r).symm
  have hreach : ∀ {c c' : N.complexes}, N.linkageGraph.Reachable c c' →
      (T (c : S → ℕ) ↔ T (c' : S → ℕ)) := by
    intro c c' h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Iff.rfl
    | tail _ ha ih => exact ih.trans (hadj ha)
  have hall : ∀ c c' : N.complexes, T (c : S → ℕ) → T (c' : S → ℕ) :=
    fun c c' hc => (hreach (hconn c c')).1 hc
  obtain ⟨r, hr⟩ := hin
  obtain ⟨r', hr'⟩ := hout
  have hT : ∀ c' : N.complexes, T (c' : S → ℕ) := by
    rcases hr with h | h
    · exact fun c' => hall ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ c' h
    · exact fun c' => hall ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩ c' h
  rcases hr' with h | h
  · exact h (hT ⟨N.src r', Or.inl ⟨r', rfl⟩⟩)
  · exact h (hT ⟨N.prod r', Or.inr ⟨r', rfl⟩⟩)

/-! ### Large spread forces dissipation dominating the largest monomial -/

/-- The values `Q_r` (`true`) and `P_r` (`false`) of the reactant and product complexes. -/
noncomputable def cval [Fintype S] (N : ReactionNetwork S ρ) (μ : S → ℝ) : Bool × ρ → ℝ
  | (true, r) => pairing μ (N.src r)
  | (false, r) => pairing μ (N.prod r)

/-- The gap thresholds `σ 0 = 0`, `σ (j+1) = σ j + 1 + Φ e^{σ j} / κ`. -/
private noncomputable def gapSeq (Φ κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => gapSeq Φ κ j + 1 + Φ * Real.exp (gapSeq Φ κ j) / κ

private theorem gapSeq_succ_ge {Φ κ : ℝ} (hΦ : 0 ≤ Φ) (hκ : 0 < κ) (j : ℕ) :
    gapSeq Φ κ j + 1 ≤ gapSeq Φ κ (j + 1) := by
  simp only [gapSeq]
  have : 0 ≤ Φ * Real.exp (gapSeq Φ κ j) / κ := by positivity
  linarith

private theorem gapSeq_mono {Φ κ : ℝ} (hΦ : 0 ≤ Φ) (hκ : 0 < κ) : Monotone (gapSeq Φ κ) :=
  monotone_nat_of_le_succ fun j => by linarith [gapSeq_succ_ge hΦ hκ j]

private theorem gapSeq_nonneg {Φ κ : ℝ} (hΦ : 0 ≤ Φ) (hκ : 0 < κ) (j : ℕ) :
    0 ≤ gapSeq Φ κ j := by
  simpa [gapSeq] using gapSeq_mono hΦ hκ (Nat.zero_le j)

/-- **Spread forces dissipation** (the tier step of Anderson's argument, in quantitative
form). For a weakly reversible, complex-balanced mass-action system with a single linkage class
and every `Φ ≥ 0` there is `D` such that at every positive `c`: if some reaction has
`|P_r - Q_r| ≥ D`, then `-Ġ(c) ≥ Φ e^L`, where `L` is the largest of the values `Q_r`, `P_r`.

Proof: `D` exceeds `m + 1` consecutive gaps `σ (j+1) - σ j`, `m` the number of values, so some
band `(L - σ (j+1), L - σ j)` holds no value. The complexes with value `≥ L - σ j` form a proper
nonempty set; a reaction leaves it (`exists_reaction_leaving`), dropping by at least
`σ (j+1) - σ j`, and `neg_helmholtzRate_ge` bounds `-Ġ` by that reaction's term. -/
theorem exists_dissipation_bound [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {Φ : ℝ} (hΦ : 0 ≤ Φ) :
    ∃ D : ℝ, ∀ c : S → ℝ, (∀ s, 0 < c s) →
      (∃ r, D ≤ |pairing (logRatio cstar c) (N.prod r) - pairing (logRatio cstar c) (N.src r)|) →
      ∀ L : ℝ, (∃ b, cval N (logRatio cstar c) b = L) → (∀ b, cval N (logRatio cstar c) b ≤ L) →
      Φ * Real.exp L ≤ -N.helmholtzRate k cstar c := by
  classical
  -- a lower bound for the reference rates
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ r, κ ≤ N.rate k cstar r := by
    rcases isEmpty_or_nonempty ρ with hρ | hρ
    · exact ⟨1, one_pos, fun r => (IsEmpty.false r).elim⟩
    · obtain ⟨r₀, hr₀⟩ := Finite.exists_min (fun r => N.rate k cstar r)
      exact ⟨_, rate_pos_aux N hk hcstar r₀, hr₀⟩
  set σ := gapSeq Φ κ with hσ
  set m := Fintype.card (Bool × ρ)
  refine ⟨σ (m + 1) + 1, fun c hc ⟨r₀, hr₀⟩ L ⟨b₀, hb₀⟩ hL => ?_⟩
  set μ := logRatio cstar c
  set v := cval N μ
  -- some band among the first `m + 1` is empty
  obtain ⟨j, hjm, hband⟩ : ∃ j, j ≤ m ∧ ∀ b, ¬ (L - σ (j + 1) < v b ∧ v b < L - σ j) := by
    by_contra! hall
    choose f hf using fun i : Fin (m + 1) => hall i (Nat.lt_succ_iff.1 i.2)
    obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [m])
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hf i
      have h2 := hf i'
      rw [heq] at h1
      have : σ ((i : ℕ) + 1) ≤ σ i' := gapSeq_mono hΦ hκ (Fin.lt_def.1 h)
      linarith [h1.1, h2.2]
    · have h1 := hf i
      have h2 := hf i'
      rw [heq] at h1
      have : σ ((i' : ℕ) + 1) ≤ σ i := gapSeq_mono hΦ hκ (Fin.lt_def.1 h)
      linarith [h1.2, h2.1]
  have hσj : 0 ≤ σ j := gapSeq_nonneg hΦ hκ j
  have hσD : σ j < σ (m + 1) + 1 := by
    have := gapSeq_mono hΦ hκ (show j ≤ m + 1 by omega); linarith
  -- the upper set `T` of complexes is proper and nonempty
  obtain ⟨r, hrT, hrT'⟩ := exists_reaction_leaving N hWR hconn (fun z => L - σ j ≤ pairing μ z)
    (by
      rcases b₀ with ⟨_ | _, r⟩
      · exact ⟨r, Or.inr (by simp only [v, cval] at hb₀; linarith)⟩
      · exact ⟨r, Or.inl (by simp only [v, cval] at hb₀; linarith)⟩)
    (by
      refine ⟨r₀, ?_⟩
      have hs := hL (true, r₀)
      have hp := hL (false, r₀)
      simp only [v, cval] at hs hp
      rcases le_total (pairing μ (N.prod r₀)) (pairing μ (N.src r₀)) with h | h
      · rw [abs_of_nonpos (by linarith)] at hr₀
        exact Or.inr (by linarith)
      · rw [abs_of_nonneg (by linarith)] at hr₀
        exact Or.inl (by linarith))
  simp only [not_le] at hrT'
  have hPr : pairing μ (N.prod r) ≤ L - σ (j + 1) := by
    by_contra! h
    exact hband (false, r) ⟨h, hrT'⟩
  have hgap : Φ * Real.exp (σ j) / κ ≤
      pairing μ (N.src r) - pairing μ (N.prod r) - 1 := by
    have := gapSeq_succ_ge hΦ hκ j
    simp only [σ, gapSeq] at hPr ⊢
    linarith
  have hterm := neg_helmholtzRate_ge N hk hcstar hcb hc r
  refine le_trans ?_ hterm
  have hexp : Real.exp (L - σ j) ≤ Real.exp (pairing μ (N.src r)) := Real.exp_le_exp.2 hrT
  have hA : 0 ≤ Φ * Real.exp (σ j) / κ := by positivity
  calc Φ * Real.exp L = κ * Real.exp (L - σ j) * (Φ * Real.exp (σ j) / κ) := by
        rw [Real.exp_sub]; field_simp
    _ ≤ N.rate k cstar r * Real.exp (pairing μ (N.src r)) *
          (pairing μ (N.src r) - pairing μ (N.prod r) - 1) := by
        have h0 := (rate_pos_aux N hk hcstar r).le
        have := mul_le_mul (hκle r) hexp (Real.exp_pos _).le h0
        exact mul_le_mul this hgap hA (mul_nonneg h0 (Real.exp_pos _).le)

/-! ### Near the boundary of a compatibility class the spread is large -/

private theorem exists_pos_le_all [Finite S] (f : S → ℝ) (hf : ∀ s, 0 < f s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, δ ≤ f s := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨1, one_pos, fun s => (IsEmpty.false s).elim⟩
  · obtain ⟨s₀, hs₀⟩ := Finite.exists_min f
    exact ⟨f s₀, hf s₀, hs₀⟩

/-- **The spread is large near the boundary of a compatibility class** (Horn–Jackson). Fix a
positive `x₀`, a radius `R` and a level `D`. There is `δ > 0` such that every positive `c` in the
class of `x₀` with `‖c‖ ≤ R` and some coordinate at most `δ` has a reaction with
`|P_r - Q_r| ≥ D`.

Proof: let `q` be the positive point of the class with `log q - log c*` orthogonal to the
stoichiometric subspace. Writing `c - q = ∑_r β_r (prod r - src r)` with `β` bounded (a linear
right inverse), `⟨c - q, log c - log c*⟩ = ∑_r β_r (P_r - Q_r)`; the left side equals
`⟨c - q, log c - log q⟩ ≥ (q_i/2) log (q_i / c_i)`, which is large when `c_i` is small. -/
theorem exists_spread_of_near_boundary [Fintype S] [Finite ρ] (N : ReactionNetwork S ρ)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) (R D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : S → ℝ, (∀ s, 0 < c s) → c - x₀ ∈ N.stoichiometricSubspace →
      ‖c‖ ≤ R → (∃ i, c i ≤ δ) →
      ∃ r, D ≤ |pairing (logRatio cstar c) (N.prod r) - pairing (logRatio cstar c) (N.src r)| := by
  classical
  have := Fintype.ofFinite ρ
  obtain ⟨q, hq, hqW, horth⟩ :=
    exists_pos_sub_mem_log_orthogonal N.stoichiometricSubspace hcstar hx₀
  set v : ρ → S → ℝ := fun r s => (N.prod r s : ℝ) - N.src r s with hv
  set A := Fintype.linearCombination ℝ v
  have hA : LinearMap.range A = N.stoichiometricSubspace := Fintype.range_linearCombination ℝ v
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  set G := LinearMap.toContinuousLinearMap g
  set Bβ := ‖G‖ * (|R| + ‖q‖)
  set A0 := Fintype.card ρ * Bβ * |D|
  have hA0 : 0 ≤ A0 := by positivity
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all
    (fun i => min (q i / 2) (q i * Real.exp (-(2 * A0 / q i) - 1)))
    fun i => lt_min (half_pos (hq i)) (mul_pos (hq i) (Real.exp_pos _))
  refine ⟨δ, hδ, fun c hc hcW hcR ⟨i, hi⟩ => ?_⟩
  by_contra! hsmall
  set μ := logRatio cstar c
  -- coefficients of `c - q`
  have hmem : c - q ∈ LinearMap.range A := by
    rw [hA]
    have : c - q = (c - x₀) - (q - x₀) := by abel
    rw [this]
    exact sub_mem hcW hqW
  set w : LinearMap.range A := ⟨c - q, hmem⟩
  set β := g w
  have hβ : ∑ r, β r • v r = c - q := by
    have h := congrArg Subtype.val (LinearMap.congr_fun hg w)
    simpa [A, Fintype.linearCombination_apply] using h
  have hβn : ‖β‖ ≤ Bβ := by
    have h1 : ‖β‖ ≤ ‖G‖ * ‖w‖ := G.le_opNorm w
    have h2 : ‖w‖ ≤ |R| + ‖q‖ := by
      change ‖c - q‖ ≤ |R| + ‖q‖
      exact (norm_sub_le c q).trans (by linarith [le_abs_self R])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg G))
  -- `⟨c - q, μ⟩ = ∑_r β_r (P_r - Q_r) ≤ A0`
  have hdot : (c - q) ⬝ᵥ μ = ∑ r, β r * (pairing μ (N.prod r) - pairing μ (N.src r)) := by
    rw [← hβ, sum_dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    congr 1
    simp only [dotProduct, pairing, hv, sub_mul, Finset.sum_sub_distrib]
  have hup : (c - q) ⬝ᵥ μ ≤ A0 := by
    rw [hdot]
    calc ∑ r, β r * (pairing μ (N.prod r) - pairing μ (N.src r))
        ≤ ∑ _r : ρ, Bβ * |D| := Finset.sum_le_sum fun r _ => by
          have h1 : |β r| ≤ Bβ := (norm_le_pi_norm β r).trans hβn
          have h2 := (hsmall r).le
          calc β r * (pairing μ (N.prod r) - pairing μ (N.src r))
              ≤ |β r * (pairing μ (N.prod r) - pairing μ (N.src r))| := le_abs_self _
            _ = |β r| * |pairing μ (N.prod r) - pairing μ (N.src r)| := abs_mul _ _
            _ ≤ Bβ * |D| := mul_le_mul h1 (h2.trans (le_abs_self D)) (abs_nonneg _)
                ((abs_nonneg _).trans h1)
      _ = A0 := by simp [A0, mul_assoc]
  -- `⟨c - q, μ⟩ = ⟨c - q, log c - log q⟩`
  have hsplit : (c - q) ⬝ᵥ μ =
      ∑ s, (c s - q s) * (Real.log (c s) - Real.log (q s)) := by
    have h0 := horth (c - q) (by
      have : c - q = (c - x₀) - (q - x₀) := by abel
      rw [this]; exact sub_mem hcW hqW)
    rw [dotProduct_comm] at h0
    have : μ = (fun s => Real.log (c s) - Real.log (q s)) +
        fun s => Real.log (q s) - Real.log (cstar s) := by
      funext s; simp [μ, logRatio]
    rw [this, dotProduct_add, h0, add_zero]
    simp [dotProduct]
  have hterm : ∀ s, 0 ≤ (c s - q s) * (Real.log (c s) - Real.log (q s)) := fun s => by
    rcases le_total (c s) (q s) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [Real.log_le_log (hc s) h])
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log (hq s) h])
  have hi1 : c i ≤ q i / 2 := hi.trans ((hδle i).trans (min_le_left _ _))
  have hi2 : c i ≤ q i * Real.exp (-(2 * A0 / q i) - 1) :=
    hi.trans ((hδle i).trans (min_le_right _ _))
  have hlog : 2 * A0 / q i + 1 ≤ Real.log (q i) - Real.log (c i) := by
    have := Real.log_le_log (hc i) hi2
    rw [Real.log_mul (hq i).ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have hlow : A0 + q i / 2 ≤ (c i - q i) * (Real.log (c i) - Real.log (q i)) := by
    have hqi := hq i
    have e : (c i - q i) * (Real.log (c i) - Real.log (q i)) =
        (q i - c i) * (Real.log (q i) - Real.log (c i)) := by ring
    rw [e]
    have h1 : q i / 2 ≤ q i - c i := by linarith
    have h2 : 0 ≤ 2 * A0 / q i + 1 := by positivity
    have h3 : q i / 2 * (2 * A0 / q i + 1) = A0 + q i / 2 := by field_simp
    calc A0 + q i / 2 = q i / 2 * (2 * A0 / q i + 1) := h3.symm
      _ ≤ (q i - c i) * (Real.log (q i) - Real.log (c i)) :=
        mul_le_mul h1 hlog h2 (by linarith)
  have hsum := Finset.single_le_sum (fun s _ => hterm s) (Finset.mem_univ i)
  rw [← hsplit] at hsum
  linarith [half_pos (hq i)]

/-! ### The pseudo-Helmholtz function grows at most linearly away from a boundary point -/

/-- `z (log u - log z) ≤ u - z` for positive `u`, `z`. -/
private theorem mul_log_sub_le {u z : ℝ} (hu : 0 < u) (hz : 0 < z) :
    z * (Real.log u - Real.log z) ≤ u - z := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hz)
  rw [Real.log_div hu.ne' hz.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hz.le
  have e : z * (u / z - 1) = u - z := by field_simp
  linarith

/-- **One-sided Lipschitz bound for the pseudo-Helmholtz function** at a nonnegative point `z`
(boundary allowed): `G c - G z ≤ C ‖c - z‖` for nonnegative `c` near `z`. On a coordinate with
`z_s = 0` the summand `c_s (log c_s - log c*_s - 1)` is `≤ 0` for small `c_s`; on the others
convexity gives `≤ (log c_s - log c*_s)(c_s - z_s)`. -/
theorem exists_pseudoHelmholtz_sub_le [Fintype S] {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    {z : S → ℝ} (hz : ∀ s, 0 ≤ z s) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ c : S → ℝ, (∀ s, 0 ≤ c s) → ‖c - z‖ < r₀ →
      pseudoHelmholtz cstar c - pseudoHelmholtz cstar z ≤ C * ‖c - z‖ := by
  classical
  obtain ⟨r₀, hr₀, hr₀le⟩ := exists_pos_le_all
    (fun s => if z s = 0 then cstar s else z s / 2) fun s => by
      split_ifs with h
      · exact hcstar s
      · exact half_pos (lt_of_le_of_ne (hz s) (Ne.symm h))
  set M : S → ℝ := fun s => |Real.log (z s / 2)| + |Real.log (3 * z s / 2)| + |Real.log (cstar s)|
  refine ⟨r₀, hr₀, ∑ s, M s, Finset.sum_nonneg fun s _ => by positivity, fun c hc hcz => ?_⟩
  have hcoord : ∀ s, |c s - z s| < r₀ := fun s =>
    lt_of_le_of_lt (by simpa using norm_le_pi_norm (c - z) s) hcz
  have hsum : pseudoHelmholtz cstar c - pseudoHelmholtz cstar z =
      ∑ s, (c s * (Real.log (c s) - Real.log (cstar s) - 1) -
        z s * (Real.log (z s) - Real.log (cstar s) - 1)) := by
    simp [pseudoHelmholtz, Finset.sum_sub_distrib]
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  have hMs : 0 ≤ M s := by positivity
  have hcs := hcoord s
  have hrs := hr₀le s
  by_cases hzs : z s = 0
  · simp only [hzs, ite_true] at hrs
    rw [hzs, zero_mul, sub_zero]
    refine le_trans ?_ (mul_nonneg hMs (norm_nonneg _))
    rcases (hc s).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have hlt : c s < cstar s := by
        have := (abs_lt.1 hcs).2; rw [hzs, sub_zero] at this; linarith
      have := Real.log_lt_log h hlt
      exact mul_nonpos_of_nonneg_of_nonpos h.le (by linarith)
  · simp only [hzs, ite_false] at hrs
    have hzpos : 0 < z s := lt_of_le_of_ne (hz s) (Ne.symm hzs)
    have hlo : z s / 2 < c s := by have := (abs_lt.1 hcs).1; linarith
    have hhi : c s < 3 * z s / 2 := by have := (abs_lt.1 hcs).2; linarith
    have hcpos : 0 < c s := by linarith
    -- convexity: the difference is at most `(log c - log c*) (c - z)`
    have htan : c s * (Real.log (c s) - Real.log (cstar s) - 1) -
        z s * (Real.log (z s) - Real.log (cstar s) - 1) ≤
          (Real.log (c s) - Real.log (cstar s)) * (c s - z s) := by
      have := mul_log_sub_le hcpos hzpos
      nlinarith
    refine htan.trans ?_
    have hlog1 : Real.log (z s / 2) ≤ Real.log (c s) := Real.log_le_log (by positivity) hlo.le
    have hlog2 : Real.log (c s) ≤ Real.log (3 * z s / 2) := Real.log_le_log hcpos hhi.le
    have hbound : |Real.log (c s) - Real.log (cstar s)| ≤ M s := by
      refine (abs_sub _ _).trans ?_
      have : |Real.log (c s)| ≤ |Real.log (z s / 2)| + |Real.log (3 * z s / 2)| := by
        rw [abs_le]; constructor
        · linarith [neg_abs_le (Real.log (z s / 2)), abs_nonneg (Real.log (3 * z s / 2))]
        · linarith [le_abs_self (Real.log (3 * z s / 2)), abs_nonneg (Real.log (z s / 2))]
      simp only [M]; linarith
    calc (Real.log (c s) - Real.log (cstar s)) * (c s - z s)
        ≤ |(Real.log (c s) - Real.log (cstar s)) * (c s - z s)| := le_abs_self _
      _ = |Real.log (c s) - Real.log (cstar s)| * |c s - z s| := abs_mul _ _
      _ ≤ M s * ‖c - z‖ := mul_le_mul hbound
          (by simpa using norm_le_pi_norm (c - z) s) (abs_nonneg _) hMs

/-! ### Dissipation that dominates speed bounds the distance travelled -/

/-- If `Ġ ≤ -Φ ‖ẋ‖` along a solution from time `T₀ ≥ 0` on, then the solution moves at most
`(G(x t) - G(x s)) / Φ` between times `T₀ ≤ t ≤ s`. -/
theorem norm_sub_le_of_dissipation [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} {cstar : S → ℝ} {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) {Φ T₀ : ℝ} (hΦ : 0 < Φ) (hT₀ : 0 ≤ T₀)
    (hdiss : ∀ u, T₀ ≤ u →
      N.helmholtzRate k cstar (x u) ≤ -(Φ * ‖N.massActionField k (x u)‖))
    {t s : ℝ} (ht : T₀ ≤ t) (hts : t ≤ s) :
    Φ * ‖x s - x t‖ ≤ pseudoHelmholtz cstar (x t) - pseudoHelmholtz cstar (x s) := by
  have h0t : 0 ≤ t := hT₀.trans ht
  -- for each coordinate `i` and sign `ε`, `ε Φ x_i + G ∘ x` is antitone on `[t, s]`
  have key : ∀ (i : S) (ε : ℝ), |ε| ≤ 1 →
      ε * Φ * (x s i - x t i) ≤ pseudoHelmholtz cstar (x t) - pseudoHelmholtz cstar (x s) := by
    intro i ε hε
    have hder : ∀ u ∈ Ioo t s, HasDerivAt (fun v => ε * Φ * x v i + pseudoHelmholtz cstar (x v))
        (ε * Φ * N.massActionField k (x u) i + N.helmholtzRate k cstar (x u)) u := by
      intro u hu
      have hu0 : 0 < u := h0t.trans_lt hu.1
      have hxu : HasDerivAt x (N.massActionField k (x u)) u :=
        (hx u hu0.le).hasDerivAt (Ici_mem_nhds hu0)
      exact ((hasDerivAt_pi.1 hxu i).const_mul (ε * Φ)).add
        (N.hasDerivAt_pseudoHelmholtz cstar hxu (hpos u hu0.le))
    have hcont : ContinuousOn (fun v => ε * Φ * x v i + pseudoHelmholtz cstar (x v)) (Icc t s) := by
      have hxc : ContinuousOn x (Icc t s) := fun u hu =>
        ((hx u (h0t.trans hu.1)).continuousWithinAt).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 h0t))
      exact (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hxc)).add
        ((continuous_pseudoHelmholtz cstar).comp_continuousOn hxc)
    have hanti : AntitoneOn (fun v => ε * Φ * x v i + pseudoHelmholtz cstar (x v)) (Icc t s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t s) hcont
      · intro u hu
        rw [interior_Icc] at hu
        exact (hder u hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hder u hu).deriv]
        have hd := hdiss u (ht.trans hu.1.le)
        have hi : |N.massActionField k (x u) i| ≤ ‖N.massActionField k (x u)‖ :=
          norm_le_pi_norm (N.massActionField k (x u)) i
        have : ε * Φ * N.massActionField k (x u) i ≤ Φ * ‖N.massActionField k (x u)‖ := by
          calc ε * Φ * N.massActionField k (x u) i
              ≤ |ε * Φ * N.massActionField k (x u) i| := le_abs_self _
            _ = |ε| * Φ * |N.massActionField k (x u) i| := by
                rw [abs_mul, abs_mul, abs_of_pos hΦ]
            _ ≤ 1 * Φ * ‖N.massActionField k (x u)‖ := by gcongr
            _ = Φ * ‖N.massActionField k (x u)‖ := by ring
        linarith
    have := hanti ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
    simp only at this
    linarith
  have hb : ∀ i, ‖x s i - x t i‖ ≤
      (pseudoHelmholtz cstar (x t) - pseudoHelmholtz cstar (x s)) / Φ := by
    intro i
    rw [le_div_iff₀ hΦ, Real.norm_eq_abs]
    rcases le_total 0 (x s i - x t i) with h | h
    · rw [abs_of_nonneg h]; have := key i 1 (by simp); linarith
    · rw [abs_of_nonpos h]; have := key i (-1) (by simp); linarith
  rcases isEmpty_or_nonempty S with hS | hS
  · have : x s - x t = 0 := Subsingleton.elim _ _
    rw [this, norm_zero, mul_zero, sub_nonneg]
    have : x s = x t := Subsingleton.elim _ _
    rw [this]
  · have hnn : 0 ≤ (pseudoHelmholtz cstar (x t) - pseudoHelmholtz cstar (x s)) / Φ := by
      have := key (Classical.arbitrary S) 0 (by simp)
      simp only [zero_mul] at this
      exact div_nonneg this hΦ.le
    have := (pi_norm_le_iff_of_nonneg hnn).2 hb
    rw [← le_div_iff₀' hΦ]
    exact this

/-! ### No boundary `ω`-limit points, and the global attractor theorem -/

/-- **Persistence for one linkage class** (Anderson 2011, Theorem 1.1, main step). For a
complex-balanced, weakly reversible mass-action system with a single linkage class and positive
rate constants, every `ω`-limit point of a positive solution is positive.

Proof. Suppose `z` is an `ω`-limit point with a zero coordinate. Then every `ω`-limit point has
one (`exists_zero_of_mapClusterPt`), so `min_s x_s(t) → 0`, and the spread of the complex
values becomes arbitrarily large (`exists_spread_of_near_boundary`). Then the dissipation `-Ġ`
dominates any multiple of the largest monomial (`exists_dissipation_bound`), hence of the speed
(`norm_massActionField_le`): from some time on `Ġ ≤ -(C + 1) ‖ẋ‖`, so
`(C + 1) ‖x t - z‖ ≤ G(x t) - G(z)` (`norm_sub_le_of_dissipation`, letting `x s → z`). But
`G(x t) - G(z) ≤ C ‖x t - z‖` near `z` (`exists_pseudoHelmholtz_sub_le`), so `x t = z` for some
large `t`, against positivity. -/
theorem pos_of_mapClusterPt [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) {z : S → ℝ} (hz : MapClusterPt z atTop x) :
    ∀ s, 0 < z s := by
  classical
  set G := pseudoHelmholtz cstar
  set K := {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ G c ≤ G (x 0)}
  have hK : IsCompact K := isCompact_pseudoHelmholtz_sublevel hcstar _
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht => mem_sublevel N hk hcstar hcb hx hpos ht
  have hz0 : ∀ i, 0 ≤ z i := fun i =>
    (isClosed_le continuous_const (continuous_apply i)).mem_of_mapClusterPt hz
      ((eventually_ge_atTop 0).mono fun t ht => (hpos t ht i).le)
  by_contra! hneg
  obtain ⟨j, hj⟩ := hneg
  have hzj : z j = 0 := le_antisymm hj (hz0 j)
  -- the minimal coordinate tends to `0`
  have hmin : ∀ δ > 0, ∀ᶠ t in atTop, ∃ i, x t i ≤ δ := by
    intro δ hδ
    by_contra hnot
    rw [not_eventually] at hnot
    have hF : IsCompact (K ∩ {c : S → ℝ | ∀ i, δ ≤ c i}) := by
      refine hK.inter_right ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hfreq : ∃ᶠ t in atTop, x t ∈ K ∩ {c : S → ℝ | ∀ i, δ ≤ c i} := by
      refine (hnot.and_eventually (eventually_ge_atTop 0)).mono fun t ⟨h1, h2⟩ => ⟨hxK t h2, ?_⟩
      push Not at h1
      exact fun i => (h1 i).le
    obtain ⟨q, hqF, hq⟩ := hF.exists_mapClusterPt_of_frequently hfreq
    obtain ⟨i, hi⟩ := exists_zero_of_mapClusterPt N hk hcstar hcb hx hpos hz hzj hq
    have := hqF.2 i
    linarith
  -- constants
  obtain ⟨r₀, hr₀, C, hC, hGz⟩ := exists_pseudoHelmholtz_sub_le hcstar hz0
  set C₁ := ∑ r, N.rate k cstar r * ‖fun s => (N.prod r s : ℝ) - N.src r s‖ + 1
  have hC₁ : 0 < C₁ := by
    have : 0 ≤ ∑ r, N.rate k cstar r * ‖fun s => (N.prod r s : ℝ) - N.src r s‖ :=
      Finset.sum_nonneg fun r _ => mul_nonneg (rate_pos_aux N hk hcstar r).le (norm_nonneg _)
    linarith
  have hΦ' : 0 < C + 1 := by linarith
  obtain ⟨D, hD⟩ := exists_dissipation_bound N hk hcstar hcb hWR hconn
    (Φ := (C + 1) * C₁) (by positivity)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hδD⟩ := exists_spread_of_near_boundary N hcstar (hpos 0 le_rfl) R D
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hmin δ hδ)
  set T₀ := max T₁ 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  -- dissipation dominates speed from `T₀` on
  have hdiss : ∀ u, T₀ ≤ u →
      N.helmholtzRate k cstar (x u) ≤ -((C + 1) * ‖N.massActionField k (x u)‖) := by
    intro u hu
    have hu0 : 0 ≤ u := hT₀.trans hu
    have hspread := hδD (x u) (hpos u hu0)
      (by simpa using sub_mem_stoichiometricSubspace N k hx hu0) (hR _ (hxK u hu0))
      (hT₁ u ((le_max_left _ _).trans hu))
    obtain ⟨r, -⟩ := id hspread
    have : Nonempty (Bool × ρ) := ⟨(true, r)⟩
    obtain ⟨b, hb⟩ := Finite.exists_max (cval N (logRatio cstar (x u)))
    have h1 := hD (x u) (hpos u hu0) hspread _ ⟨b, rfl⟩ hb
    have h2 := norm_massActionField_le N hk hcstar (hpos u hu0)
      (L := cval N (logRatio cstar (x u)) b) fun r => hb (true, r)
    have h3 : (C + 1) * ‖N.massActionField k (x u)‖ ≤
        (C + 1) * C₁ * Real.exp (cval N (logRatio cstar (x u)) b) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) hΦ'.le
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    linarith
  -- `(C + 1) ‖z - x t‖ ≤ G (x t) - G z` for `t ≥ T₀`
  have hlim : ∀ t, T₀ ≤ t → (C + 1) * ‖z - x t‖ ≤ G (x t) - G z := by
    intro t ht
    have hclosed : IsClosed {c : S → ℝ | (C + 1) * ‖c - x t‖ ≤ G (x t) - G c} :=
      isClosed_le (continuous_const.mul ((continuous_id.sub continuous_const).norm))
        (continuous_const.sub (continuous_pseudoHelmholtz cstar))
    exact hclosed.mem_of_mapClusterPt hz ((eventually_ge_atTop t).mono fun s hs =>
      norm_sub_le_of_dissipation N hx hpos hΦ' hT₀ hdiss ht hs)
  -- a late visit close to `z`
  obtain ⟨t, hnear, ht⟩ := ((mapClusterPt_iff_frequently.1 hz) _
    (Metric.ball_mem_nhds z hr₀)).and_eventually (eventually_ge_atTop T₀) |>.exists
  have ht0 : 0 ≤ t := hT₀.trans ht
  have hup := hGz (x t) (fun s => (hpos t ht0 s).le) (by rwa [← dist_eq_norm])
  have hlow := hlim t ht
  rw [norm_sub_rev] at hlow
  have hzero : ‖x t - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x t - z)]) (norm_nonneg _)
  have hxz : x t = z := sub_eq_zero.1 (norm_eq_zero.1 hzero)
  have := hpos t ht0 j
  rw [hxz, hzj] at this
  exact lt_irrefl 0 this

/-- **The global attractor conjecture for one linkage class** (Anderson 2011, Theorem 1.1).
Let a weakly reversible mass-action system with a single linkage class and positive rate
constants have a positive complex-balanced point `c*`. Then every nonnegative solution on
`[0, ∞)` from a positive state `x 0` converges to a positive equilibrium in the stoichiometric
compatibility class of `x 0`; by Horn–Jackson (`existsUnique_equilibrium_of_isComplexBalanced`)
it is the only positive equilibrium there. -/
theorem gac_single_linkage [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) (hWR : N.IsWeaklyReversible)
    (hconn : N.linkageGraph.Preconnected) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) (h0 : ∀ s, 0 < x 0 s) :
    ∃ p : S → ℝ, (∀ s, 0 < p s) ∧ N.massActionField k p = 0 ∧
      p - x 0 ∈ N.stoichiometricSubspace ∧ Tendsto x atTop (𝓝 p) := by
  have hpos := pos_of_nonneg_solution N (fun r => (hk r).le) hx hnn h0
  set K := {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ pseudoHelmholtz cstar c ≤ pseudoHelmholtz cstar (x 0)}
  have hK : IsCompact K := isCompact_pseudoHelmholtz_sublevel hcstar _
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht => mem_sublevel N hk hcstar hcb hx hpos ht
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt (f := atTop) (u := x) <|
    tendsto_principal.2 <| (eventually_ge_atTop 0).mono hxK
  have hppos := pos_of_mapClusterPt N hk hcstar hcb hWR hconn hx hpos hp
  obtain ⟨heq, hclass, htend⟩ := tendsto_equilibrium_of_omega_pos N hk hcstar hcb hx hpos hppos hp
  exact ⟨p, hppos, heq, hclass, htend⟩

end Domains.Biology.Dynamics.SingleLinkageGAC
