/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HalfSpaceSlab
public import MathlibExt.Probability.Configuration.CylinderDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-!
# Barsky–Grimmett–Newman half-space continuity and Grimmett–Marstrand slab-limit framework

This module builds the analytic, probabilistic, and combinatorial infrastructure behind the
Barsky–Grimmett–Newman (1991) half-space critical continuity theorem (`θ_{ℍ_d}(p_c(ℤ^d)) = 0`)
and the Grimmett–Marstrand (1990) slab theorem (`lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)`).

## Main results

* **Cylinder continuity & monotonicity (Section A):**
  * `StatMech.Percolation.continuous_cylinder_prob`, `exists_lt_cylinder_prob_gt`: any event
    depending on finitely many edges has continuous probability on `[0, 1]`; in particular,
    strictly exceeding a renormalization threshold at `p₀ > 0` persists at some `p < p₀`.
  * `StatMech.Percolation.thetaInSet_mono_p`: `θ_A(p)` is monotone in `p` for every `A ⊆ ℤ^d`.
  * `StatMech.Percolation.thetaInSet_continuousWithinAt_right`: right-continuity of `θ_A` at every
    `p ∈ [0, 1]` (in particular for half-spaces `ℍ_d` and slabs `S(d, k)`).
  * `StatMech.Percolation.pcInSet_le_of_thetaInSet_pos`, `thetaInSet_eq_zero_of_lt_pcInSet`.
* **Disjoint-support factorization & finite-range packing (Sections B–C):**
  * `StatMech.Percolation.realProb_iInter_disjoint`: exact product factorization of finitely many
    cylinder events with pairwise disjoint finite edge supports under `bernoulliProductMeasure`.
  * `StatMech.Percolation.exists_independent_subset_ge_div`: greedy independent-set extraction
    with cardinality `|S| ≤ Δ · |I|` under maximum conflict degree `Δ`.
  * `StatMech.Percolation.realProb_iInter_finiteRange_le`: finite-range (`R`-dependent) block
    failure probability decay `ℙ_p(⋂ v ∈ S, B_v) ≤ ε^{|I|}` with `|S| ≤ Δ · |I|`.
* **Barsky–Grimmett–Newman & Grimmett–Marstrand assembly (Section D):**
  * `StatMech.Percolation.exists_lt_thetaSlab_pos_of_cylinder_bridge`: finite-cylinder threshold
    drop `p₀ ↦ p₀ - δ` into slab percolation.
  * `StatMech.Percolation.thetaHalfSpace_pcHalfSpace_eq_zero`, `thetaHalfSpace_pc_eq_zero`:
    openness of supercritical half-space percolation implies `θ_{ℍ_d}(p_c(ℍ_d)) = 0` and
    `θ_{ℍ_d}(p_c(ℤ^d)) = 0`, together with `lim_{k → ∞} p_c(S(d, k)) = p_c(ℍ_d)`.
  * `StatMech.Percolation.pcHalfSpace_eq_pc`, `tendsto_pcSlab_pc`: Grimmett–Marstrand sprinkling
    implies `p_c(ℍ_d) = p_c(ℤ^d)` and `lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)`.

## References

* G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
  Proc. Roy. Soc. London Ser. A 430 (1990), 439–457.
* D. J. Barsky, G. R. Grimmett, and C. M. Newman, *Percolation in half-spaces: equality of
  critical densities and continuity of the percolation probability*, Probab. Theory Relat. Fields
  90 (1991), 111–148.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Chapter 7.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice

/-! ## A. Cylinder continuity, induced-set exit events, and monotonicity in `p` -/

/-- The Bernoulli product probability of an event depending on finitely many coordinates `F` is a
continuous function of `p ∈ [0, 1]`. -/
theorem continuous_cylinder_prob {E : Type*} [Countable E]
    (A : Set (ConfigSpace E)) (F : Finset E)
    (hA : DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E)) :
    Continuous (fun p : {q : ℝ≥0 // q ≤ 1} =>
      (bernoulliProductMeasure (E := E) p.1 p.2).real A) := by
  classical
  have heq :
      (fun p : {q : ℝ≥0 // q ≤ 1} => (bernoulliProductMeasure (E := E) p.1 p.2).real A) =
        (fun q : ℝ => prob q (F.restrict '' A)) ∘
          (fun p : {q : ℝ≥0 // q ≤ 1} => (p.1 : ℝ)) := by
    funext p
    exact realProb_cylinder_eq_prob p.1 p.2 A F hA
  rw [heq]
  exact (differentiable_realProb_cylinder A F).continuous.comp
    (NNReal.continuous_coe.comp continuous_subtype_val)

/-- **BGN continuity drop:** if a finite-edge cylinder event `A` has probability strictly exceeding
`c` at `p₀ > 0`, then it still has probability strictly exceeding `c` at some `p < p₀`. -/
theorem exists_lt_cylinder_prob_gt {E : Type*} [Countable E]
    (A : Set (ConfigSpace E)) (F : Finset E)
    (hA : DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E))
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_pos : 0 < p₀) {c : ℝ}
    (hgt : c < (bernoulliProductMeasure (E := E) p₀ hp₀).real A) :
    ∃ (p : ℝ≥0) (hp : p ≤ 1),
      p < p₀ ∧ c < (bernoulliProductMeasure (E := E) p hp).real A := by
  classical
  let g : ℝ → ℝ := fun q => prob q (F.restrict '' A)
  have hg_cont : Continuous g := (differentiable_realProb_cylinder A F).continuous
  have hg_p₀ : c < g (p₀ : ℝ) := by
    dsimp only [g]
    rwa [← realProb_cylinder_eq_prob p₀ hp₀ A F hA]
  have hev : ∀ᶠ q in nhds (p₀ : ℝ), c < g q :=
    hg_cont.continuousAt.eventually (eventually_gt_nhds hg_p₀)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hp₀R : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pos
  set t : ℝ := max ((p₀ : ℝ) / 2) ((p₀ : ℝ) - δ / 2)
  have ht_pos : 0 ≤ t := le_trans (by positivity) (le_max_left _ _)
  have ht_lt : t < (p₀ : ℝ) := max_lt (by linarith) (by linarith)
  have ht_dist : dist t (p₀ : ℝ) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hge : (p₀ : ℝ) - δ / 2 ≤ t := le_max_right _ _
    constructor <;> linarith
  let p : ℝ≥0 := ⟨t, ht_pos⟩
  have hp_lt : p < p₀ := by exact_mod_cast ht_lt
  have hp1 : p ≤ 1 := hp_lt.le.trans hp₀
  refine ⟨p, hp1, hp_lt, ?_⟩
  rw [realProb_cylinder_eq_prob p hp1 A F hA]
  exact hδ ht_dist

/-- Monotonicity in `p` for any increasing event depending on finitely many coordinates `F`. -/
theorem realProb_mono_of_increasing_cylinder {E : Type*} [Countable E]
    (A : Set (ConfigSpace E)) (hInc : IsIncreasing A) (F : Finset E)
    (hA : DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E))
    {p q : ℝ≥0} (hp : p ≤ 1) (hq : q ≤ 1) (hpq : p ≤ q) :
    (bernoulliProductMeasure (E := E) p hp).real A ≤
      (bernoulliProductMeasure (E := E) q hq).real A := by
  classical
  rw [realProb_cylinder_eq_prob p hp A F hA, realProb_cylinder_eq_prob q hq A F hA]
  have hmono : MonotoneOn (fun r : ℝ => prob r (F.restrict '' A)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (differentiable_realProb_cylinder A F).continuous.continuousOn
      (differentiable_realProb_cylinder A F).differentiableOn ?_
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := interior_subset hr
    rw [deriv_realProb_cylinder_pivotal A hInc F r]
    exact Finset.sum_nonneg fun e _ => pivotalProb_nonneg hr'.1 hr'.2 _ e
  exact hmono ⟨p.coe_nonneg, by exact_mod_cast hp⟩ ⟨q.coe_nonneg, by exact_mod_cast hq⟩
    (by exact_mod_cast hpq)

/-- The `ℓ^∞` norm of a lattice site `x ∈ ℤ^d`. -/
def linfNorm {d : ℕ} (x : Site d) : ℕ :=
  Finset.univ.sup fun i => (x i).natAbs

lemma mem_box_iff_linfNorm_le {d n : ℕ} {x : Site d} :
    x ∈ box d n ↔ linfNorm x ≤ n := by
  simp only [mem_box, linfNorm, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

lemma linfNorm_origin (d : ℕ) : linfNorm (origin d) = 0 := by
  simp [linfNorm, origin]

lemma origin_mem_box (d n : ℕ) : origin d ∈ box d n := by
  rw [mem_box_iff_linfNorm_le, linfNorm_origin]
  exact Nat.zero_le n

lemma linfNorm_le_add_one_of_adj {d : ℕ} {x y : Site d}
    (h : (hypercubicLattice d).Adj x y) :
    linfNorm y ≤ linfNorm x + 1 := by
  rw [hypercubicLattice_adj] at h
  rw [linfNorm, Finset.sup_le_iff]
  intro i _
  have hdiff : (x i - y i).natAbs ≤ 1 := by
    have hle : (x i - y i).natAbs ≤ ∑ j : Fin d, (x j - y j).natAbs :=
      Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hxi : (x i).natAbs ≤ linfNorm x :=
    Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  have htri : (y i).natAbs ≤ (x i).natAbs + (x i - y i).natAbs := by
    have h1 := Int.natAbs_add_le (x i) (y i - x i)
    rw [add_sub_cancel] at h1
    have h2 : (y i - x i).natAbs = (x i - y i).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    omega
  omega

/-- Finite set of all unordered vertex pairs with both endpoints in `[-m, m]^d`. -/
noncomputable def bgnBoxEdgeFinset (d m : ℕ) : Finset (Sym2 (Site d)) :=
  ((boxFinset d m) ×ˢ (boxFinset d m)).image fun p => s(p.1, p.2)

/-- The event that the origin is connected inside `A ∩ [-n-1, n+1]^d` to a vertex of `A` outside
`[-n, n]^d`. -/
def exitInSet (d : ℕ) (A : Set (Site d)) (n : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | ∃ (h0 : origin d ∈ A) (v : Site d) (hvA : v ∈ A) (hvBox : v ∈ box d (n + 1)),
    v ∉ box d n ∧
      ConnectedWithin d ω (A ∩ box d (n + 1))
        ⟨origin d, ⟨h0, origin_mem_box d (n + 1)⟩⟩ ⟨v, ⟨hvA, hvBox⟩⟩}

private lemma walk_first_exit_box {d n : ℕ} {A : Set (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} {h0 : origin d ∈ A} {v : Site d} {hv : v ∈ A}
    (hvOut : v ∉ box d n)
    (p : (openSubgraphInduce d ω A).Walk ⟨origin d, h0⟩ ⟨v, hv⟩) :
    ω ∈ exitInSet d A n := by
  classical
  have hex : ∃ k : ℕ, k ≤ p.length ∧ (p.getVert k).1 ∉ box d n :=
    ⟨p.length, le_rfl, by simpa [SimpleGraph.Walk.getVert_length] using hvOut⟩
  let m := Nat.find hex
  have hm_spec : m ≤ p.length ∧ (p.getVert m).1 ∉ box d n := Nat.find_spec hex
  have hm_min : ∀ k < m, (p.getVert k).1 ∈ box d n := by
    intro k hk
    by_contra hnot
    exact Nat.find_min hex hk ⟨hk.le.trans hm_spec.1, hnot⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have h0out := hm_spec.2
    rw [hm0', SimpleGraph.Walk.getVert_zero] at h0out
    exact h0out (origin_mem_box d n)
  have hprev_box : (p.getVert (m - 1)).1 ∈ box d n := hm_min (m - 1) (by omega)
  have hadj_m : (hypercubicLattice d).Adj (p.getVert (m - 1)).1 (p.getVert m).1 := by
    have hlt : m - 1 < p.length := by omega
    have h1 := p.adj_getVert_succ hlt
    rw [show m - 1 + 1 = m by omega] at h1
    exact h1.1
  have hm_box1 : (p.getVert m).1 ∈ box d (n + 1) := by
    rw [mem_box_iff_linfNorm_le] at hprev_box ⊢
    exact (linfNorm_le_add_one_of_adj hadj_m).trans (by omega)
  have hprefix_in : ∀ k ≤ m, (p.getVert k).1 ∈ box d (n + 1) := by
    intro k hk
    rcases hk.lt_or_eq with hlt | rfl
    · have hkn := hm_min k hlt
      rw [mem_box_iff_linfNorm_le] at hkn ⊢
      omega
    · exact hm_box1
  have hconn : ∀ k (hk : k ≤ m),
      ConnectedWithin d ω (A ∩ box d (n + 1))
        ⟨origin d, ⟨h0, origin_mem_box d (n + 1)⟩⟩
        ⟨(p.getVert k).1, ⟨(p.getVert k).2, hprefix_in k hk⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0eq : (p.getVert 0).1 = origin d := by simp [SimpleGraph.Walk.getVert_zero]
      have hsubeq :
          (⟨(p.getVert 0).1, ⟨(p.getVert 0).2, hprefix_in 0 (Nat.zero_le m)⟩⟩ :
            ↥(A ∩ box d (n + 1))) =
            ⟨origin d, ⟨h0, origin_mem_box d (n + 1)⟩⟩ :=
        Subtype.ext h0eq
      rw [hsubeq]
      exact connectedWithin_refl ω (A ∩ box d (n + 1)) _
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hlt : k < p.length := by omega
      have hadj : (openSubgraphInduce d ω A).Adj (p.getVert k) (p.getVert (k + 1)) :=
        p.adj_getVert_succ hlt
      have hadj' : (openSubgraphInduce d ω (A ∩ box d (n + 1))).Adj
          ⟨(p.getVert k).1, ⟨(p.getVert k).2, hprefix_in k (by omega)⟩⟩
          ⟨(p.getVert (k + 1)).1, ⟨(p.getVert (k + 1)).2, hprefix_in (k + 1) hk⟩⟩ := hadj
      exact ihk.trans (SimpleGraph.Adj.reachable hadj')
  exact ⟨h0, (p.getVert m).1, (p.getVert m).2, hm_box1, hm_spec.2, hconn m le_rfl⟩

lemma exitInSet_antitone (d : ℕ) (A : Set (Site d)) : Antitone (exitInSet d A) := by
  refine antitone_nat_of_succ_le fun n ω hω => ?_
  rcases hω with ⟨h0, v, hvA, hvBox2, hvNot1, hconn⟩
  have hconnA : ConnectedWithin d ω A ⟨origin d, h0⟩ ⟨v, hvA⟩ :=
    connectedWithin_mono_set ω Set.inter_subset_left hconn
  rcases hconnA with ⟨p⟩
  have hvNot0 : v ∉ box d n := by
    intro hvn
    rw [mem_box_iff_linfNorm_le] at hvn
    apply hvNot1
    rw [mem_box_iff_linfNorm_le]
    omega
  exact walk_first_exit_box hvNot0 p

lemma iInter_exitInSet (d : ℕ) (A : Set (Site d)) :
    (⋂ n : ℕ, exitInSet d A n) = percolationEventInSet d A := by
  ext ω
  simp only [Set.mem_iInter, mem_percolationEventInSet]
  constructor
  · intro h hfin
    classical
    let F : Finset (Site d) := hfin.toFinset
    let n : ℕ := F.sup linfNorm
    rcases h n with ⟨h0, v, hvA, _, hvNot, hconn⟩
    have hvcl : v ∈ clusterInSet d A ω (origin d) :=
      ⟨h0, hvA, connectedWithin_mono_set ω Set.inter_subset_left hconn⟩
    have hvF : v ∈ F := (Set.Finite.mem_toFinset hfin).mpr hvcl
    have hle : linfNorm v ≤ n := Finset.le_sup (f := linfNorm) hvF
    exact hvNot (mem_box_iff_linfNorm_le.mpr hle)
  · intro hinf n
    have hne : (clusterInSet d A ω (origin d) \ box d n).Nonempty :=
      (hinf.sdiff (box_finite d n)).nonempty
    rcases hne with ⟨v, ⟨h0, hvA, ⟨p⟩⟩, hvOut⟩
    exact walk_first_exit_box hvOut p

lemma isIncreasing_exitInSet (d : ℕ) (A : Set (Site d)) (n : ℕ) :
    IsIncreasing (exitInSet d A n) := by
  intro ω ω' hle hω
  rcases hω with ⟨h0, v, hvA, hvBox, hvNot, hconn⟩
  refine ⟨h0, v, hvA, hvBox, hvNot, ?_⟩
  let f : openSubgraphInduce d ω (A ∩ box d (n + 1)) →g
      openSubgraphInduce d ω' (A ∩ box d (n + 1)) :=
    { toFun := id
      map_rel' := fun {a b} hab => by
        refine ⟨hab.1, ?_⟩
        have h1 : ω s(a.1, b.1) ≤ ω' s(a.1, b.1) := hle s(a.1, b.1)
        exact Bool.le_iff_imp.mp h1 hab.2 }
  exact hconn.map f

lemma dependsOn_exitInSet (d : ℕ) (A : Set (Site d)) (n : ℕ) :
    DependsOn ((exitInSet d A n).indicator (fun _ => (1 : ℝ)))
      (bgnBoxEdgeFinset d (n + 1) : Set (Sym2 (Site d))) := by
  intro ω ω' heq
  have hiff : ω ∈ exitInSet d A n ↔ ω' ∈ exitInSet d A n := by
    have himp : ∀ (ω₁ ω₂ : ConfigSpace (Sym2 (Site d))),
        (∀ e ∈ bgnBoxEdgeFinset d (n + 1), ω₁ e = ω₂ e) →
          ω₁ ∈ exitInSet d A n → ω₂ ∈ exitInSet d A n := by
      intro ω₁ ω₂ h12 h1
      rcases h1 with ⟨h0, v, hvA, hvBox, hvNot, hconn⟩
      refine ⟨h0, v, hvA, hvBox, hvNot, ?_⟩
      let f : openSubgraphInduce d ω₁ (A ∩ box d (n + 1)) →g
          openSubgraphInduce d ω₂ (A ∩ box d (n + 1)) :=
        { toFun := id
          map_rel' := fun {a b} hab => by
            refine ⟨hab.1, ?_⟩
            have ha : a.1 ∈ boxFinset d (n + 1) := mem_boxFinset.mpr a.2.2
            have hb : b.1 ∈ boxFinset d (n + 1) := mem_boxFinset.mpr b.2.2
            have he : s(a.1, b.1) ∈ bgnBoxEdgeFinset d (n + 1) :=
              Finset.mem_image.mpr ⟨(a.1, b.1), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
            change ω₂ s(a.1, b.1) = true
            rw [← h12 _ he]
            exact hab.2 }
      exact hconn.map f
    exact ⟨himp ω ω' (fun e he => heq e he), himp ω' ω (fun e he => (heq e he).symm)⟩
  by_cases hω : ω ∈ exitInSet d A n
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mpr hω)]

lemma measurableSet_exitInSet (d : ℕ) (A : Set (Site d)) (n : ℕ) :
    MeasurableSet (exitInSet d A n) := by
  rw [eq_cylinder_restrict_image (exitInSet d A n) (bgnBoxEdgeFinset d (n + 1))
    (dependsOn_exitInSet d A n)]
  exact (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1) MeasurableSet.of_discrete

lemma tendsto_exitInSet_thetaInSet (d : ℕ) (A : Set (Site d)) (p : ℝ≥0) (hp : p ≤ 1) :
    Tendsto (fun n => (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (exitInSet d A n))
      atTop (nhds (thetaInSet d A p hp)) := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have hmeas : ∀ n, NullMeasurableSet (exitInSet d A n) μ :=
    fun n => (measurableSet_exitInSet d A n).nullMeasurableSet
  have hfin : μ (exitInSet d A 0) ≠ ∞ := measure_ne_top μ _
  have ht := tendsto_measure_iInter_atTop hmeas (exitInSet_antitone d A) ⟨0, hfin⟩
  rw [iInter_exitInSet] at ht
  have hcont : ContinuousAt ENNReal.toReal (μ (percolationEventInSet d A)) :=
    ENNReal.continuousAt_toReal (measure_ne_top μ _)
  exact hcont.tendsto.comp ht

/-- **Monotonicity in `p` for every induced-set percolation probability `θ_A(p)`.** -/
theorem thetaInSet_mono_p (d : ℕ) (A : Set (Site d)) {p q : ℝ≥0}
    (hp : p ≤ 1) (hq : q ≤ 1) (hpq : p ≤ q) :
    thetaInSet d A p hp ≤ thetaInSet d A q hq := by
  refine le_of_tendsto_of_tendsto
    (tendsto_exitInSet_thetaInSet d A p hp) (tendsto_exitInSet_thetaInSet d A q hq) ?_
  exact Eventually.of_forall fun n =>
    realProb_mono_of_increasing_cylinder (exitInSet d A n) (isIncreasing_exitInSet d A n)
      (bgnBoxEdgeFinset d (n + 1)) (dependsOn_exitInSet d A n) hp hq hpq

/-- **Right-continuity of `θ_A` at every `p ∈ [0, 1]`** (in particular for half-spaces `ℍ_d` and
slabs `S(d, k)`). -/
theorem thetaInSet_continuousWithinAt_right (d : ℕ) (A : Set (Site d))
    (p₀ : {p : ℝ≥0 // p ≤ 1}) :
    ContinuousWithinAt (fun p : {q : ℝ≥0 // q ≤ 1} => thetaInSet d A p.1 p.2)
      {p | p₀.1 ≤ p.1} p₀ := by
  let f : ℕ → {q : ℝ≥0 // q ≤ 1} → ℝ := fun n p =>
    (bernoulliProductMeasure (E := Sym2 (Site d)) p.1 p.2).real (exitInSet d A n)
  have hf_cont : ∀ n, Continuous (f n) := fun n =>
    continuous_cylinder_prob (exitInSet d A n) (bgnBoxEdgeFinset d (n + 1))
      (dependsOn_exitInSet d A n)
  have hf_bdd : ∀ p, BddBelow (Set.range fun n => f n p) :=
    fun _ => ⟨0, by rintro _ ⟨n, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hinf : (fun p : {q : ℝ≥0 // q ≤ 1} => thetaInSet d A p.1 p.2) = fun p => ⨅ n, f n p := by
    funext p
    have hanti : Antitone (fun n => f n p) :=
      fun _ _ h => measureReal_mono (exitInSet_antitone d A h)
    exact ((isGLB_of_tendsto_atTop hanti (tendsto_exitInSet_thetaInSet d A p.1 p.2)).csInf_eq
      (Set.range_nonempty _)).symm
  have hupper : UpperSemicontinuous (fun p : {q : ℝ≥0 // q ≤ 1} => thetaInSet d A p.1 p.2) := by
    rw [hinf]
    exact upperSemicontinuous_ciInf hf_bdd fun n => (hf_cont n).upperSemicontinuous
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
    ⟨?_, hupper.upperSemicontinuousWithinAt _ _⟩
  intro y hy
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact hy.trans_le (thetaInSet_mono_p d A p₀.2 p.2 hp)

/-- Positive percolation probability in `A` implies `p_c(A) ≤ p`. -/
theorem pcInSet_le_of_thetaInSet_pos {d : ℕ} {A : Set (Site d)} {p : ℝ≥0} (hp : p ≤ 1)
    (hpos : 0 < thetaInSet d A p hp) : pcInSet d A ≤ p := by
  refine csSup_le ⟨0, zero_mem_subcriticalSetInSet d A⟩ ?_
  rintro q ⟨hq1, hq0⟩
  by_contra hnot
  have hpq : p ≤ q := le_of_not_ge hnot
  have hmono := thetaInSet_mono_p d A hp hq1 hpq
  linarith

/-- Below `p_c(A)`, the percolation probability in `A` vanishes: `p < p_c(A) → θ_A(p) = 0`. -/
theorem thetaInSet_eq_zero_of_lt_pcInSet {d : ℕ} {A : Set (Site d)} {p : ℝ≥0} (hp : p ≤ 1)
    (hlt : p < pcInSet d A) : thetaInSet d A p hp = 0 := by
  by_contra hne
  have hpos : 0 < thetaInSet d A p hp :=
    lt_of_le_of_ne (thetaInSet_nonneg d A p hp) (Ne.symm hne)
  exact (not_le_of_gt hlt) (pcInSet_le_of_thetaInSet_pos hp hpos)

/-! ## B. Exact factorization of disjoint-support cylinder events -/

lemma dependsOn_inter_union {E : Type*} [DecidableEq E]
    {A B : Set (ConfigSpace E)} {F G : Finset E}
    (hA : DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E))
    (hB : DependsOn (B.indicator (fun _ => (1 : ℝ))) (G : Set E)) :
    DependsOn ((A ∩ B).indicator (fun _ => (1 : ℝ))) ((F ∪ G : Finset E) : Set E) := by
  intro ω ω' heq
  have hAeq : A.indicator (fun _ => (1 : ℝ)) ω = A.indicator (fun _ => (1 : ℝ)) ω' :=
    hA fun e he => heq e (Finset.mem_coe.mpr (Finset.mem_union_left G he))
  have hBeq : B.indicator (fun _ => (1 : ℝ)) ω = B.indicator (fun _ => (1 : ℝ)) ω' :=
    hB fun e he => heq e (Finset.mem_coe.mpr (Finset.mem_union_right F he))
  have hAiff : ω ∈ A ↔ ω' ∈ A := by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h] at hAeq
      refine ⟨fun _ => ?_, fun _ => h⟩
      by_contra h'; rw [Set.indicator_of_notMem h'] at hAeq; norm_num at hAeq
    · rw [Set.indicator_of_notMem h] at hAeq
      refine ⟨fun h1 => absurd h1 h, fun h' => ?_⟩
      rw [Set.indicator_of_mem h'] at hAeq; norm_num at hAeq
  have hBiff : ω ∈ B ↔ ω' ∈ B := by
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h] at hBeq
      refine ⟨fun _ => ?_, fun _ => h⟩
      by_contra h'; rw [Set.indicator_of_notMem h'] at hBeq; norm_num at hBeq
    · rw [Set.indicator_of_notMem h] at hBeq
      refine ⟨fun h1 => absurd h1 h, fun h' => ?_⟩
      rw [Set.indicator_of_mem h'] at hBeq; norm_num at hBeq
  by_cases h : ω ∈ A ∩ B
  · have h' : ω' ∈ A ∩ B := ⟨hAiff.mp h.1, hBiff.mp h.2⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : ω' ∉ A ∩ B := fun hmem => h ⟨hAiff.mpr hmem.1, hBiff.mpr hmem.2⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- Two cylinder events supported on disjoint finite sets of edges are independent under
`bernoulliProductMeasure`. -/
theorem realProb_inter_disjoint {E : Type*} [Countable E]
    (p : ℝ≥0) (hp : p ≤ 1)
    {A B : Set (ConfigSpace E)} {F G : Finset E}
    (hdisj : Disjoint F G)
    (hA : DependsOn (A.indicator (fun _ => (1 : ℝ))) (F : Set E))
    (hB : DependsOn (B.indicator (fun _ => (1 : ℝ))) (G : Set E)) :
    (bernoulliProductMeasure (E := E) p hp).real (A ∩ B) =
      (bernoulliProductMeasure (E := E) p hp).real A *
        (bernoulliProductMeasure (E := E) p hp).real B := by
  classical
  rw [realProb_cylinder_eq_finsum p hp (A ∩ B) (F ∪ G) (dependsOn_inter_union hA hB),
    realProb_cylinder_eq_finsum p hp A F hA,
    realProb_cylinder_eq_finsum p hp B G hB]
  let equiv : ConfigSpace ↥(F ∪ G) ≃ ConfigSpace ↥F × ConfigSpace ↥G :=
    { toFun := fun η =>
        (fun e => η ⟨e.1, Finset.mem_union_left G e.2⟩,
         fun e => η ⟨e.1, Finset.mem_union_right F e.2⟩)
      invFun := fun pair e =>
        if hF : e.1 ∈ F then pair.1 ⟨e.1, hF⟩
        else pair.2 ⟨e.1, (Finset.mem_union.mp e.2).resolve_left hF⟩
      left_inv := fun η => by
        funext e
        by_cases hF : e.1 ∈ F <;> simp [hF]
      right_inv := fun pair => by
        ext e
        · simp [e.2]
        · have hnotF : e.1 ∉ F := Finset.disjoint_right.mp hdisj e.2
          simp [hnotF] }
  rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro η₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η₂ _
  have hind :
      ((F ∪ G).restrict '' (A ∩ B)).indicator (fun _ => (1 : ℝ)) (equiv.symm (η₁, η₂)) =
        (F.restrict '' A).indicator (fun _ => (1 : ℝ)) η₁ *
          (G.restrict '' B).indicator (fun _ => (1 : ℝ)) η₂ := by
    have hmem :
        equiv.symm (η₁, η₂) ∈ (F ∪ G).restrict '' (A ∩ B) ↔
          η₁ ∈ F.restrict '' A ∧ η₂ ∈ G.restrict '' B := by
      constructor
      · rintro ⟨ω, ⟨hωA, hωB⟩, hωeq⟩
        refine ⟨⟨ω, hωA, ?_⟩, ⟨ω, hωB, ?_⟩⟩
        · funext e
          have := congrFun hωeq ⟨e.1, Finset.mem_union_left G e.2⟩
          simpa [equiv, Finset.restrict, e.2] using this
        · funext e
          have hnotF : e.1 ∉ F := Finset.disjoint_right.mp hdisj e.2
          have := congrFun hωeq ⟨e.1, Finset.mem_union_right F e.2⟩
          simpa [equiv, Finset.restrict, hnotF] using this
      · rintro ⟨⟨ω₁, hω₁A, hη₁⟩, ⟨ω₂, hω₂B, hη₂⟩⟩
        let ω : ConfigSpace E := fun e => if e ∈ F then ω₁ e else ω₂ e
        have hωA : ω ∈ A := by
          have h1 := hA (x := ω₁) (y := ω) fun e he => by
            have heF : e ∈ F := Finset.mem_coe.mp he
            simp [ω, heF]
          rw [Set.indicator_of_mem hω₁A] at h1
          by_contra hnot
          rw [Set.indicator_of_notMem hnot] at h1
          norm_num at h1
        have hωB : ω ∈ B := by
          have h2 := hB (x := ω₂) (y := ω) fun e he => by
            have hnotF : e ∉ F := Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp he)
            simp [ω, hnotF]
          rw [Set.indicator_of_mem hω₂B] at h2
          by_contra hnot
          rw [Set.indicator_of_notMem hnot] at h2
          norm_num at h2
        refine ⟨ω, ⟨hωA, hωB⟩, ?_⟩
        funext e
        by_cases hF : e.1 ∈ F
        · have h1 := congrFun hη₁ ⟨e.1, hF⟩
          simpa [equiv, Finset.restrict, ω, hF] using h1
        · have hG : e.1 ∈ G := (Finset.mem_union.mp e.2).resolve_left hF
          have h2 := congrFun hη₂ ⟨e.1, hG⟩
          simpa [equiv, Finset.restrict, ω, hF] using h2
    by_cases h1 : η₁ ∈ F.restrict '' A <;> by_cases h2 : η₂ ∈ G.restrict '' B
    · rw [Set.indicator_of_mem (hmem.mpr ⟨h1, h2⟩), Set.indicator_of_mem h1,
        Set.indicator_of_mem h2, mul_one]
    · rw [Set.indicator_of_notMem (fun h => h2 (hmem.mp h).2), Set.indicator_of_mem h1,
        Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem (fun h => h1 (hmem.mp h).1), Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, zero_mul]
    · rw [Set.indicator_of_notMem (fun h => h1 (hmem.mp h).1), Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, zero_mul]
  have hprod :
      (∏ e : ↥(F ∪ G), if equiv.symm (η₁, η₂) e then (p : ℝ) else 1 - p) =
        (∏ e : ↥F, if η₁ e then (p : ℝ) else 1 - p) *
          (∏ e : ↥G, if η₂ e then (p : ℝ) else 1 - p) := by
    let f : E → ℝ := fun e =>
      if hF : e ∈ F then (if η₁ ⟨e, hF⟩ then (p : ℝ) else 1 - p)
      else if hG : e ∈ G then (if η₂ ⟨e, hG⟩ then (p : ℝ) else 1 - p)
      else 1
    have hL :
        (∏ e : ↥(F ∪ G), if equiv.symm (η₁, η₂) e then (p : ℝ) else 1 - p) =
          ∏ e ∈ F ∪ G, f e := by
      rw [← Finset.prod_attach (F ∪ G) f]
      apply Finset.prod_congr rfl
      intro e _
      by_cases hF : e.1 ∈ F
      · simp [equiv, f, hF]
      · have hG : e.1 ∈ G := (Finset.mem_union.mp e.2).resolve_left hF
        simp [equiv, f, hF, hG]
    have hR1 : (∏ e : ↥F, if η₁ e then (p : ℝ) else 1 - p) = ∏ e ∈ F, f e := by
      rw [← Finset.prod_attach F f]
      apply Finset.prod_congr rfl
      intro e _
      simp [f, e.2]
    have hR2 : (∏ e : ↥G, if η₂ e then (p : ℝ) else 1 - p) = ∏ e ∈ G, f e := by
      rw [← Finset.prod_attach G f]
      apply Finset.prod_congr rfl
      intro e _
      have hnotF : e.1 ∉ F := Finset.disjoint_right.mp hdisj e.2
      simp [f, hnotF, e.2]
    rw [hL, hR1, hR2, Finset.prod_union hdisj]
  rw [hind, hprod]
  ring

private lemma dependsOn_biInter_biUnion {E ι : Type*} [DecidableEq E]
    (s : Finset ι) (F : ι → Finset E) (B : ι → Set (ConfigSpace E))
    (hdep : ∀ i ∈ s, DependsOn ((B i).indicator (fun _ => (1 : ℝ))) (F i : Set E)) :
    DependsOn ((⋂ i ∈ s, B i).indicator (fun _ => (1 : ℝ)))
      ((s.biUnion F : Finset E) : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ω ω' _
    simp
  | @insert b t hb iht =>
    have hbi : (⋂ i ∈ insert b t, B i) = B b ∩ (⋂ i ∈ t, B i) := by
      ext ω; simp
    rw [hbi, Finset.biUnion_insert]
    exact dependsOn_inter_union (hdep b (Finset.mem_insert_self b t))
      (iht fun i hi => hdep i (Finset.mem_insert_of_mem hi))

/-- A finite intersection of cylinder events with pairwise disjoint finite supports factorizes
exactly under `bernoulliProductMeasure`. -/
theorem realProb_iInter_disjoint {E ι : Type*} [Countable E]
    (p : ℝ≥0) (hp : p ≤ 1)
    (I : Finset ι) (F : ι → Finset E) (B : ι → Set (ConfigSpace E))
    (hdisj : Set.Pairwise (I : Set ι) fun i j => Disjoint (F i) (F j))
    (hdep : ∀ i ∈ I, DependsOn ((B i).indicator (fun _ => (1 : ℝ))) (F i : Set E)) :
    (bernoulliProductMeasure (E := E) p hp).real (⋂ i ∈ I, B i) =
      ∏ i ∈ I, (bernoulliProductMeasure (E := E) p hp).real (B i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [Measure.real]
  | @insert a s ha ih =>
    have hdisj_s : Set.Pairwise (s : Set ι) fun i j => Disjoint (F i) (F j) :=
      hdisj.mono (by simp)
    have hdep_s : ∀ i ∈ s, DependsOn ((B i).indicator (fun _ => (1 : ℝ))) (F i : Set E) :=
      fun i hi => hdep i (Finset.mem_insert_of_mem hi)
    have hdep_inter := dependsOn_biInter_biUnion s F B hdep_s
    have hdisj_a : Disjoint (F a) (s.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h => ha (h ▸ hj))
    have hset : (⋂ i ∈ insert a s, B i) = B a ∩ (⋂ i ∈ s, B i) := by
      ext ω; simp
    rw [hset, realProb_inter_disjoint p hp hdisj_a (hdep a (Finset.mem_insert_self a s))
      hdep_inter, ih hdisj_s hdep_s, Finset.prod_insert ha]

/-! ## C. Greedy independent-set packing for finite-range (`R`-dependent) block families -/

/-- **Greedy bounded-degree independent-set packing:** if a symmetric conflict relation `C` on a
finite set `S` has every vertex conflicting with at most `Δ` vertices of `S` (including itself),
there exists a pairwise non-conflicting subset `I ⊆ S` with `S.card ≤ Δ * I.card`. -/
theorem exists_independent_subset_ge_div {α : Type*} [DecidableEq α]
    (C : α → α → Prop) [DecidableRel C] (hC_symm : ∀ ⦃x y⦄, C x y → C y x)
    (Δ : ℕ) (S : Finset α)
    (hdeg : ∀ x ∈ S, (S.filter fun y => C x y ∨ y = x).card ≤ Δ) :
    ∃ I ⊆ S, (Set.Pairwise (I : Set α) fun x y => ¬ C x y) ∧ S.card ≤ Δ * I.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : S = ∅
    · subst hS
      simp only [Finset.card_empty] at hn
      subst hn
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let N : Finset α := S.filter fun y => C x y ∨ y = x
      let S' : Finset α := S \ N
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hx, Or.inr rfl⟩
      have hNsub : N ⊆ S := Finset.filter_subset _ S
      have hScard : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hNsub ⟨x, hxN⟩)
      have hdeg' : ∀ z ∈ S', (S'.filter fun y => C z y ∨ y = z).card ≤ Δ := by
        intro z hz
        have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
        refine (Finset.card_le_card ?_).trans (hdeg z hzS)
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨(Finset.mem_sdiff.mp hy.1).1, hy.2⟩
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih S'.card hScard S' hdeg' rfl
      have hx_not_I' : x ∉ I' := fun h => (Finset.mem_sdiff.mp (hI'sub h)).2 hxN
      refine ⟨insert x I', ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyI'
        · exact hx
        · exact (Finset.mem_sdiff.mp (hI'sub hyI')).1
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hv
        rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
        · exact absurd rfl huv
        · intro hC
          have hvS' := hI'sub hv'
          exact (Finset.mem_sdiff.mp hvS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS').1,
            Or.inl hC⟩)
        · intro hC
          have huS' := hI'sub hu'
          exact (Finset.mem_sdiff.mp huS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huS').1,
            Or.inl (hC_symm hC)⟩)
        · exact hI'ind hu' hv' huv
      · have hpart : S'.card + N.card = S.card := Finset.card_sdiff_add_card_eq_card hNsub
        have hNle : N.card ≤ Δ := hdeg x hx
        rw [Finset.card_insert_of_notMem hx_not_I', mul_add, mul_one]
        omega

private lemma prod_le_pow_of_nonneg_le {α : Type*} (I : Finset α)
    (f : α → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hf0 : ∀ v ∈ I, 0 ≤ f v) (hfle : ∀ v ∈ I, f v ≤ ε) :
    ∏ v ∈ I, f v ≤ ε ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hs_nonneg : 0 ≤ ∏ v ∈ s, f v :=
      Finset.prod_nonneg fun v hv => hf0 v (Finset.mem_insert_of_mem hv)
    exact mul_le_mul (hfle a (Finset.mem_insert_self a s))
      (ih (fun v hv => hf0 v (Finset.mem_insert_of_mem hv))
        (fun v hv => hfle v (Finset.mem_insert_of_mem hv)))
      hs_nonneg hε

/-- **Finite-range multi-block failure bound:** for a family of finite-support block events `B_v`
with support `F_v` such that each block's support overlaps at most `Δ` blocks in `S` and each
block fails with probability at most `ε`, there is an independent subset `I ⊆ S` with
`S.card ≤ Δ * I.card` and `ℙ_p(⋂ v ∈ S, B_v) ≤ ε ^ I.card`. -/
theorem realProb_iInter_finiteRange_le {E α : Type*} [Countable E] [DecidableEq E] [DecidableEq α]
    (p : ℝ≥0) (hp : p ≤ 1) (S : Finset α) (F : α → Finset E) (B : α → Set (ConfigSpace E))
    (Δ : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hdep : ∀ v ∈ S, DependsOn ((B v).indicator (fun _ => (1 : ℝ))) (F v : Set E))
    (hdeg : ∀ v ∈ S, (S.filter fun w => ¬ Disjoint (F v) (F w) ∨ w = v).card ≤ Δ)
    (hmarg : ∀ v ∈ S, (bernoulliProductMeasure (E := E) p hp).real (B v) ≤ ε) :
    ∃ I ⊆ S, S.card ≤ Δ * I.card ∧
      (bernoulliProductMeasure (E := E) p hp).real (⋂ v ∈ S, B v) ≤ ε ^ I.card := by
  have hsymm : ∀ ⦃v w : α⦄, ¬ Disjoint (F v) (F w) → ¬ Disjoint (F w) (F v) :=
    fun _ _ h hd => h hd.symm
  obtain ⟨I, hIsub, hIind, hIcard⟩ :=
    exists_independent_subset_ge_div (fun v w => ¬ Disjoint (F v) (F w)) hsymm Δ S hdeg
  refine ⟨I, hIsub, hIcard, ?_⟩
  have hdisj : Set.Pairwise (I : Set α) fun v w => Disjoint (F v) (F w) := by
    intro v hv w hw hvw
    exact not_not.mp (hIind hv hw hvw)
  have hsub : (⋂ v ∈ S, B v) ⊆ (⋂ v ∈ I, B v) :=
    Set.biInter_subset_biInter_left (Finset.coe_subset.mpr hIsub)
  calc (bernoulliProductMeasure (E := E) p hp).real (⋂ v ∈ S, B v)
      ≤ (bernoulliProductMeasure (E := E) p hp).real (⋂ v ∈ I, B v) :=
        measureReal_mono hsub
    _ = ∏ v ∈ I, (bernoulliProductMeasure (E := E) p hp).real (B v) :=
        realProb_iInter_disjoint p hp I F B hdisj fun v hv => hdep v (hIsub hv)
    _ ≤ ε ^ I.card :=
        prod_le_pow_of_nonneg_le I _ ε hε
          (fun _ _ => ENNReal.toReal_nonneg) (fun v hv => hmarg v (hIsub hv))

/-! ## D. Barsky–Grimmett–Newman (1991) & Grimmett–Marstrand (1990) master assembly -/

/-- **BGN finite-cylinder drop-to-slab lemma:** if at `p₀ > 0` some finite-edge cylinder event `G`
exceeds a threshold `c`, and every parameter `p` where `ℙ_p(G) > c` yields slab percolation in
`S(d, K)`, then there exists `p < p₀` with `θ_{S(d, K)}(p) > 0`
(and hence `p_c(S(d, K)) ≤ p < p₀`). -/
theorem exists_lt_thetaSlab_pos_of_cylinder_bridge {d K : ℕ}
    (G : Set (ConfigSpace (Sym2 (Site d)))) (F : Finset (Sym2 (Site d)))
    (hG : DependsOn (G.indicator (fun _ => (1 : ℝ))) (F : Set (Sym2 (Site d))))
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_pos : 0 < p₀) {c : ℝ}
    (hgt : c < (bernoulliProductMeasure (E := Sym2 (Site d)) p₀ hp₀).real G)
    (hrenorm : ∀ (p : ℝ≥0) (hp : p ≤ 1),
      c < (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real G →
        0 < thetaSlab d K p hp) :
    ∃ (p : ℝ≥0) (hp : p ≤ 1), p < p₀ ∧ 0 < thetaSlab d K p hp := by
  obtain ⟨p, hp, hlt, hgt'⟩ := exists_lt_cylinder_prob_gt G F hG hp₀ hp₀_pos hgt
  exact ⟨p, hp, hlt, hrenorm p hp hgt'⟩

/-- **Openness of supercritical half-space percolation (BGN 1991 engine):** whenever
`θ_{ℍ_d}(p) > 0`, there exist a strictly smaller density `q < p` and a finite slab thickness `K`
with `θ_{S(d, K)}(q) > 0`. -/
def HalfSpaceSupercriticalOpen (d : ℕ) : Prop :=
  ∀ (p : ℝ≥0) (hp : p ≤ 1), 0 < thetaHalfSpace d p hp →
    ∃ (q : ℝ≥0) (hq : q ≤ 1) (K : ℕ), q < p ∧ 0 < thetaSlab d K q hq

/-- **Grimmett–Marstrand (1990) sprinkling-to-slab property:** whenever `θ_d(p) > 0`, for every
strictly larger density `q ∈ (p, 1]` there exists a finite slab thickness `K` with
`θ_{S(d, K)}(q) > 0`. -/
def GrimmettMarstrandSprinkling (d : ℕ) : Prop :=
  ∀ (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1),
    0 < theta d p hp → p < q → ∃ K : ℕ, 0 < thetaSlab d K q hq

/-- **Barsky–Grimmett–Newman (1991), Part 1:** half-space supercritical openness forces
`θ_{ℍ_d}(p_c(ℍ_d)) = 0`. -/
theorem thetaHalfSpace_pcHalfSpace_eq_zero {d : ℕ} (hopen : HalfSpaceSupercriticalOpen d) :
    thetaHalfSpace d (pcHalfSpace d) (pcInSet_le_one d _) = 0 := by
  by_contra hne
  have hpos : 0 < thetaHalfSpace d (pcHalfSpace d) (pcInSet_le_one d _) :=
    lt_of_le_of_ne (thetaInSet_nonneg d _ _ _) (Ne.symm hne)
  obtain ⟨q, hq, K, hqlt, hslab⟩ := hopen (pcHalfSpace d) (pcInSet_le_one d _) hpos
  have hpcSlab : pcSlab d K ≤ q := pcInSet_le_of_thetaInSet_pos hq hslab
  have hle : pcHalfSpace d ≤ q := (pcHalfSpace_le_pcSlab d K).trans hpcSlab
  exact (not_le_of_gt hqlt) hle

/-- **Barsky–Grimmett–Newman (1991), Part 2:** half-space supercritical openness forces
`θ_{ℍ_d}(p_c(ℤ^d)) = 0` (no infinite cluster at the bulk critical point `p_c(ℤ^d)` in `ℍ_d`). -/
theorem thetaHalfSpace_pc_eq_zero {d : ℕ} (hopen : HalfSpaceSupercriticalOpen d) :
    thetaHalfSpace d (pc d) pc_le_one = 0 := by
  apply le_antisymm _ (thetaInSet_nonneg d _ _ _)
  calc thetaHalfSpace d (pc d) pc_le_one
      ≤ thetaHalfSpace d (pcHalfSpace d) (pcInSet_le_one d _) :=
        thetaInSet_mono_p d (halfSpaceVerts d) pc_le_one (pcInSet_le_one d _) (pc_le_pcHalfSpace d)
    _ = 0 := thetaHalfSpace_pcHalfSpace_eq_zero hopen

/-- Half-space supercritical openness forces the slab critical infimum to equal `p_c(ℍ_d)`. -/
theorem iInf_pcSlab_eq_pcHalfSpace {d : ℕ} (hopen : HalfSpaceSupercriticalOpen d) :
    (⨅ k, pcSlab d k) = pcHalfSpace d := by
  apply le_antisymm _ (pcHalfSpace_le_iInf_pcSlab d)
  by_contra hnot
  have hlt : pcHalfSpace d < ⨅ k, pcSlab d k := lt_of_not_ge hnot
  obtain ⟨q, hq1, hq2⟩ := exists_between hlt
  have hqle1 : q ≤ 1 := hq2.le.trans ((ciInf_le (OrderBot.bddBelow _) 0).trans (pcInSet_le_one d _))
  have hpos : 0 < thetaHalfSpace d q hqle1 := by
    by_contra hnp
    have hq0 : thetaHalfSpace d q hqle1 = 0 :=
      le_antisymm (not_lt.mp hnp) (thetaInSet_nonneg d _ _ _)
    have hle : q ≤ pcHalfSpace d := le_pcInSet_of_mem_subcriticalSet ⟨hqle1, hq0⟩
    exact (not_le_of_gt hq1) hle
  obtain ⟨r, hr1, K, hrlt, hslab⟩ := hopen q hqle1 hpos
  have hK : pcSlab d K ≤ r := pcInSet_le_of_thetaInSet_pos hr1 hslab
  have hinf : (⨅ k, pcSlab d k) ≤ r := (ciInf_le (OrderBot.bddBelow _) K).trans hK
  exact (not_le_of_gt (hrlt.trans hq2)) hinf

/-- **Grimmett–Marstrand (1990) slab limit:** sprinkling-to-slab implies both
`p_c(ℍ_d) = p_c(ℤ^d)` and `lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)`. -/
theorem iInf_pcSlab_eq_pc {d : ℕ} (hgm : GrimmettMarstrandSprinkling d) :
    (⨅ k, pcSlab d k) = pc d := by
  apply le_antisymm _ ((pc_le_pcHalfSpace d).trans (pcHalfSpace_le_iInf_pcSlab d))
  by_contra hnot
  have hlt : pc d < ⨅ k, pcSlab d k := lt_of_not_ge hnot
  obtain ⟨p, hp1, hp2⟩ := exists_between hlt
  obtain ⟨q, hq1, hq2⟩ := exists_between hp2
  have hinfle1 : (⨅ k, pcSlab d k) ≤ 1 :=
    (ciInf_le (OrderBot.bddBelow _) 0).trans (pcInSet_le_one d _)
  have hp_le1 : p ≤ 1 := hp2.le.trans hinfle1
  have hq_le1 : q ≤ 1 := hq2.le.trans hinfle1
  have hpos : 0 < theta d p hp_le1 := by
    by_contra hnp
    have hp0 : theta d p hp_le1 = 0 :=
      le_antisymm (not_lt.mp hnp) (theta_nonneg d p hp_le1)
    exact (not_le_of_gt hp1) (le_pc_of_mem_subcriticalSet ⟨hp_le1, hp0⟩)
  obtain ⟨K, hslab⟩ := hgm p q hp_le1 hq_le1 hpos hq1
  have hK : pcSlab d K ≤ q := pcInSet_le_of_thetaInSet_pos hq_le1 hslab
  have hinf : (⨅ k, pcSlab d k) ≤ q := (ciInf_le (OrderBot.bddBelow _) K).trans hK
  exact (not_le_of_gt hq2) hinf

/-- `p_c(ℍ_d) = p_c(ℤ^d)` under Grimmett–Marstrand sprinkling. -/
theorem pcHalfSpace_eq_pc {d : ℕ} (hgm : GrimmettMarstrandSprinkling d) :
    pcHalfSpace d = pc d := by
  apply le_antisymm _ (pc_le_pcHalfSpace d)
  rw [← iInf_pcSlab_eq_pc hgm]
  exact pcHalfSpace_le_iInf_pcSlab d

/-- `lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)` under Grimmett–Marstrand sprinkling. -/
theorem tendsto_pcSlab_pc {d : ℕ} (hgm : GrimmettMarstrandSprinkling d) :
    Tendsto (pcSlab d) atTop (nhds (pc d)) := by
  rw [← iInf_pcSlab_eq_pc hgm]
  exact tendsto_pcSlab_iInf d

/-- **Combined Grimmett–Marstrand (1990) & Barsky–Grimmett–Newman (1991) Master Theorem:**
equality of bulk, half-space, and limiting slab critical probabilities together with critical
half-space continuity `θ_{ℍ_d}(p_c(ℤ^d)) = 0`. -/
theorem barsky_grimmett_newman_master {d : ℕ}
    (hopen : HalfSpaceSupercriticalOpen d)
    (hgm : GrimmettMarstrandSprinkling d) :
    pcHalfSpace d = pc d ∧
      Tendsto (pcSlab d) atTop (nhds (pc d)) ∧
      thetaHalfSpace d (pc d) pc_le_one = 0 :=
  ⟨pcHalfSpace_eq_pc hgm, tendsto_pcSlab_pc hgm, thetaHalfSpace_pc_eq_zero hopen⟩

end Percolation
end StatMech
