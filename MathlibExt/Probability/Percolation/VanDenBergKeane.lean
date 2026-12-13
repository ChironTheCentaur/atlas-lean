/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.BurtonKeane
public import MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification
public import MathlibExt.Probability.Percolation.ThetaContinuity
public import MathlibExt.Probability.Percolation.BarskyGrimmettNewman
public import MathlibExt.Probability.Percolation.PcLowerNonBacktracking
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuity of the percolation probability off `p_c(d)` (van den Berg–Keane 1984)

This module proves the classic van den Berg–Keane continuity theorem for Bernoulli bond
percolation on `ℤ^d` in all dimensions `d ≥ 1` (including `d = 3`):

* For every `d ≥ 1` and every `p ∈ [0, 1]` with `θ_d(p) > 0`, there is almost surely a unique
  infinite open cluster (`numInfiniteClusters d ω = 1` a.s.).
* Via the standard i.i.d. `Uniform[0, 1]` monotone coupling on edges of `ℤ^d`, uniqueness of the
  infinite cluster at `p₀ > p_c(d)` forces left-continuity of `θ_d` at `p₀`.
* Combined with right-continuity on `[0, 1]` (`thetaInSet_continuousWithinAt_right`) and
  vanishing on `[0, p_c(d))`, `p ↦ θ_d(p)` is continuous at every `p ≠ p_c(d)`.
* Consequently, global continuity of `θ_d` on `[0, 1]` is unconditionally equivalent to critical
  continuity `θ_d(p_c(d)) = 0` (`Continuous (thetaOnUnit d) ↔ theta d (pc d) pc_le_one = 0`).

## Main results

* `StatMech.Percolation.numInfiniteClusters_eq_one_ae_of_theta_pos`: a.s. existence and
  uniqueness of the infinite open cluster whenever `d ≥ 1` and `θ_d(p) > 0`.
* `StatMech.Percolation.theta_continuousWithinAt_Iic_of_gt_pc`: left-continuity of `θ_d` at
  every supercritical density `p₀ > p_c(d)` (van den Berg–Keane 1984).
* `StatMech.Percolation.theta_continuousAt_of_ne_pc`: continuity of `θ_d` at every `p ≠ p_c(d)`
  in all dimensions `d ≥ 1`.
* `StatMech.Percolation.continuous_thetaOnUnit_iff_theta_pc_eq_zero`:
  `Continuous (thetaOnUnit d) ↔ theta d (pc d) pc_le_one = 0`.

## References

* J. van den Berg and M. Keane, *On the continuity of the percolation probability function*,
  Contemp. Math. 26 (1984), 61–65.
* R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121
  (1989), 501–505.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Theorem 8.8.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace
open MathlibExt.Probability.Percolation.BurtonKeaneWanted
open MathlibExt.Probability.Percolation.ThetaContinuityWanted

/-! ## A. Almost-sure unique infinite open cluster in the supercritical regime -/

private lemma numInfiniteClusters_le_one_iff (d : ℕ) (ω : ConfigSpace (Sym2 (Site d))) :
    numInfiniteClusters d ω ≤ 1 ↔
      ∀ x y, (cluster d ω x).Infinite → (cluster d ω y).Infinite → Connected d ω x y := by
  rw [numInfiniteClusters, Set.encard_le_one_iff_subsingleton]
  constructor
  · intro h x y hx hy
    have heq := h (show cluster d ω x ∈ infiniteClusters d ω from ⟨hx, x, rfl⟩)
      (show cluster d ω y ∈ infiniteClusters d ω from ⟨hy, y, rfl⟩)
    exact mem_cluster.mp (heq ▸ self_mem_cluster ω y : y ∈ cluster d ω x)
  · rintro h _ ⟨hx, x, rfl⟩ _ ⟨hy, y, rfl⟩
    exact cluster_eq_of_connected (h x y hx hy)

private lemma exists_infinite_cluster_of_num_eq_one {d : ℕ}
    {ω : ConfigSpace (Sym2 (Site d))} (h : numInfiniteClusters d ω = 1) :
    ∃ x : Site d, (cluster d ω x).Infinite := by
  have hne : (infiniteClusters d ω).Nonempty := by
    rw [← Set.encard_pos]
    change 0 < numInfiniteClusters d ω
    rw [h]
    exact zero_lt_one
  rcases hne with ⟨C, hCinf, x, rfl⟩
  exact ⟨x, hCinf⟩

/-- In any positive dimension `d ≥ 1`, if `θ_d(p) > 0`, then almost surely under the Bernoulli(`p`)
product measure there is a unique infinite open cluster (`numInfiniteClusters d ω = 1`). -/
theorem numInfiniteClusters_eq_one_ae_of_theta_pos {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0} (hp : p ≤ 1) (hpos : 0 < theta d p hp) :
    ∀ᵐ ω ∂(bernoulliProductMeasure (E := Sym2 (Site d)) p hp),
      numInfiniteClusters d ω = 1 := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p hp
  have herg := bernoulli_lattice_ergodic hd p hp
  obtain ⟨k, hk⟩ := numInfiniteClusters_ae_const μ herg
  have hae_k : ∀ᵐ ω ∂μ, numInfiniteClusters d ω = k :=
    (mem_ae_iff_prob_eq_one (measurable_numInfiniteClusters (measurableSet_singleton k))).mpr hk
  have hae_le : ∀ᵐ ω ∂μ, numInfiniteClusters d ω ≤ 1 :=
    burton_keane_bernoulli d p hp
  have hk_ne_zero : k ≠ 0 := by
    rintro rfl
    have hsub : percolationEvent d ⊆ {ω | numInfiniteClusters d ω = 0}ᶜ := by
      intro ω hω h0
      have hmem : cluster d ω (origin d) ∈ infiniteClusters d ω := ⟨hω, origin d, rfl⟩
      have hpos_card : 0 < numInfiniteClusters d ω := Set.encard_pos.mpr ⟨_, hmem⟩
      rw [h0] at hpos_card
      exact lt_irrefl _ hpos_card
    have hcompl0 : μ {ω | numInfiniteClusters d ω = 0}ᶜ = 0 := by
      have hmeas : MeasurableSet {ω | numInfiniteClusters d ω = 0} :=
        measurable_numInfiniteClusters (d := d) (measurableSet_singleton (0 : ℕ∞))
      rw [prob_compl_eq_one_sub hmeas, hk, tsub_self]
    have hp0 : μ (percolationEvent d) = 0 :=
      le_antisymm ((measure_mono hsub).trans hcompl0.le) bot_le
    have hth0 : theta d p hp = 0 := by
      rw [theta, Measure.real, hp0, ENNReal.toReal_zero]
    linarith
  have hk_le_one : k ≤ 1 := by
    have hae_both : ∀ᵐ ω ∂μ, numInfiniteClusters d ω = k ∧ numInfiniteClusters d ω ≤ 1 :=
      hae_k.and hae_le
    obtain ⟨ω, hωk, hωle⟩ := hae_both.exists
    rwa [← hωk]
  have hk_eq_one : k = 1 := by
    cases k with
    | top => exact absurd hk_le_one (by simp)
    | coe n =>
      have hn0 : n ≠ 0 := fun h => hk_ne_zero (by simp [h])
      have hn1 : n ≤ 1 := Nat.cast_le.mp hk_le_one
      have : n = 1 := by omega
      simp [this]
  filter_upwards [hae_k] with ω hω
  exact hω.trans hk_eq_one

/-! ## B. Standard i.i.d. `Uniform[0, 1]` monotone coupling on edges of `ℤ^d` -/

/-- Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform where
  measure_univ := by
    simp [unitUniform, Real.volume_Icc]

/-- The i.i.d. `Uniform[0, 1]` product measure on edge weights of `ℤ^d`. -/
noncomputable def uniformProduct (d : ℕ) : Measure (Sym2 (Site d) → ℝ) :=
  Measure.infinitePi (fun _ : Sym2 (Site d) => unitUniform)

instance isProbabilityMeasure_uniformProduct (d : ℕ) : IsProbabilityMeasure (uniformProduct d) := by
  unfold uniformProduct
  infer_instance

/-- Thresholding i.i.d. edge weights `u : E → ℝ` at density `p` gives a bond configuration. -/
noncomputable def threshConfig {d : ℕ} (p : ℝ≥0) (u : Sym2 (Site d) → ℝ) :
    ConfigSpace (Sym2 (Site d)) :=
  fun e => decide (u e ≤ (p : ℝ))

lemma threshConfig_mono {d : ℕ} {p q : ℝ≥0} (hpq : p ≤ q) (u : Sym2 (Site d) → ℝ) :
    threshConfig p u ≤ threshConfig q u := by
  intro e
  unfold threshConfig
  by_cases h : u e ≤ (p : ℝ)
  · have hq : u e ≤ (q : ℝ) := h.trans (by exact_mod_cast hpq)
    simp [h, hq]
  · simp [h]

lemma measurable_threshEdge (p : ℝ≥0) : Measurable (fun x : ℝ => decide (x ≤ (p : ℝ))) := by
  classical
  intro s _
  have hpre : (fun x : ℝ => decide (x ≤ (p : ℝ))) ⁻¹' s =
      (if true ∈ s then Set.Iic (p : ℝ) else ∅) ∪
      (if false ∈ s then (Set.Iic (p : ℝ))ᶜ else ∅) := by
    ext x
    by_cases hx : x ≤ (p : ℝ)
    · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [hx, ht, hf]
    · have hlt : (p : ℝ) < x := lt_of_not_ge hx
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [hx, hlt, ht, hf]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_Iic
    · exact MeasurableSet.empty
  · split_ifs
    · exact measurableSet_Iic.compl
    · exact MeasurableSet.empty

lemma measurable_threshConfig {d : ℕ} (p : ℝ≥0) :
    Measurable (threshConfig (d := d) p) := by
  rw [measurable_pi_iff]
  intro e
  exact (measurable_threshEdge p).comp (measurable_pi_apply e)

lemma map_unitUniform_threshEdge {p : ℝ≥0} (hp : p ≤ 1) :
    unitUniform.map (fun x : ℝ => decide (x ≤ (p : ℝ))) = bernoulliMeasure p hp := by
  classical
  have htrue :
      (unitUniform.map (fun x : ℝ => decide (x ≤ (p : ℝ)))) {true} = (p : ℝ≥0∞) := by
    rw [Measure.map_apply (measurable_threshEdge p) (measurableSet_singleton true)]
    have hpre : (fun x : ℝ => decide (x ≤ (p : ℝ))) ⁻¹' {true} = Set.Iic (p : ℝ) := by
      ext x; simp
    rw [hpre, unitUniform, Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (p : ℝ) := by
      ext x
      have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨hx1, hx0, _⟩; exact ⟨hx0, hx1⟩
      · rintro ⟨hx0, hxp⟩; exact ⟨hxp, hx0, hxp.trans hp1⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]
  have hfalse :
      (unitUniform.map (fun x : ℝ => decide (x ≤ (p : ℝ)))) {false} = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    have : IsProbabilityMeasure (unitUniform.map (fun x : ℝ => decide (x ≤ (p : ℝ)))) :=
      ⟨by rw [Measure.map_apply (measurable_threshEdge p) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b; cases b <;> simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
    rw [ENNReal.coe_sub, ENNReal.coe_one]
  refine Measure.ext fun s _ => ?_
  have hs : s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b; cases b <;> by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]
  have hdisj : Disjoint (if true ∈ s then ({true} : Set Bool) else ∅)
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    by_cases ht : true ∈ s
    · by_cases hf : false ∈ s <;> simp [ht, hf]
    · simp [ht]
  rw [hs, measure_union hdisj (MeasurableSet.of_discrete),
    measure_union hdisj (MeasurableSet.of_discrete)]
  congr 1
  · by_cases ht : true ∈ s
    · simp only [ht, ↓reduceIte, htrue, bernoulliMeasure_apply_true]
    · simp [ht]
  · by_cases hf : false ∈ s
    · simp only [hf, ↓reduceIte, hfalse, bernoulliMeasure_apply_false]
    · simp [hf]

/-- Pushing `uniformProduct d` forward by `threshConfig p` yields `bernoulliProductMeasure p hp`. -/
theorem map_uniformProduct_threshConfig {d : ℕ} {p : ℝ≥0} (hp : p ≤ 1) :
    (uniformProduct d).map (threshConfig (d := d) p) =
      bernoulliProductMeasure (E := Sym2 (Site d)) p hp := by
  have hpush := Measure.infinitePi_map_pi (μ := fun _ : Sym2 (Site d) => unitUniform)
    (f := fun _ : Sym2 (Site d) => fun x : ℝ => decide (x ≤ (p : ℝ)))
    (fun _ => measurable_threshEdge p)
  change (Measure.infinitePi (fun _ : Sym2 (Site d) => unitUniform)).map
      (fun u e => decide (u e ≤ (p : ℝ))) = _
  rw [hpush]
  simp only [map_unitUniform_threshEdge hp]
  rfl

/-- For any fixed real threshold `c`, almost surely no edge weight equals `c`. -/
lemma ae_forall_edge_ne_uniformProduct (d : ℕ) (c : ℝ) :
    ∀ᵐ u ∂(uniformProduct d), ∀ e : Sym2 (Site d), u e ≠ c := by
  rw [ae_all_iff]
  intro e
  rw [ae_iff]
  have hset : {u : Sym2 (Site d) → ℝ | ¬ u e ≠ c} = (fun u => u e) ⁻¹' {c} := by
    ext u; simp
  rw [hset]
  have heval : (uniformProduct d).map (fun u => u e) = unitUniform := by
    simpa [uniformProduct] using
      Measure.infinitePi_map_eval (μ := fun _ : Sym2 (Site d) => unitUniform) (i := e)
  rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton c), heval]
  have hle : unitUniform {c} ≤ volume ({c} : Set ℝ) := Measure.restrict_apply_le _ _
  rw [Real.volume_singleton] at hle
  exact le_antisymm hle bot_le

/-! ## C. Left-continuity in the supercritical phase (van den Berg–Keane 1984) -/

private lemma connected_mono_config {d : ℕ} {ω₁ ω₂ : ConfigSpace (Sym2 (Site d))}
    (hle : ω₁ ≤ ω₂) {x y : Site d} (h : Connected d ω₁ x y) : Connected d ω₂ x y := by
  let f : openSubgraph d ω₁ →g openSubgraph d ω₂ :=
    { toFun := id
      map_rel' := fun {a b} hab => by
        rw [openSubgraph_adj] at hab ⊢
        refine ⟨hab.1, ?_⟩
        have hb := hle s(a, b)
        rw [hab.2] at hb
        cases hc : ω₂ s(a, b)
        · rw [hc] at hb; exact (Bool.false_ne_true (le_antisymm (Bool.false_le true) hb)).elim
        · change ω₂ s(a, b) = true; exact hc }
  exact h.map f

private lemma cluster_mono_config {d : ℕ} {ω₁ ω₂ : ConfigSpace (Sym2 (Site d))}
    (hle : ω₁ ≤ ω₂) (x : Site d) : cluster d ω₁ x ⊆ cluster d ω₂ x :=
  fun _ hy => connected_mono_config hle hy

private lemma exists_fin_stage_open_walk {d : ℕ} {q : ℕ → ℝ≥0} (hq_mono : Monotone q)
    {p₀ : ℝ≥0} (hq_tendsto : Tendsto q atTop (nhds p₀))
    {u : Sym2 (Site d) → ℝ} (hne : ∀ e, u e ≠ (p₀ : ℝ)) :
    ∀ {x y : Site d}, (openSubgraph d (threshConfig p₀ u)).Walk x y →
      ∃ n : ℕ, Connected d (threshConfig (q n) u) x y
  | x, _, .nil => ⟨0, SimpleGraph.Reachable.refl x⟩
  | x, z, .cons (v := y) hxy p => by
    obtain ⟨n₁, hconn₁⟩ := exists_fin_stage_open_walk hq_mono hq_tendsto hne p
    rw [openSubgraph_adj] at hxy
    have hle_p₀ : u s(x, y) ≤ (p₀ : ℝ) := by
      simpa [threshConfig] using hxy.2
    have hlt_p₀ : u s(x, y) < (p₀ : ℝ) := lt_of_le_of_ne hle_p₀ (hne s(x, y))
    have hqtR : Tendsto (fun n => (q n : ℝ)) atTop (nhds (p₀ : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp hq_tendsto
    obtain ⟨n₂, hn₂⟩ := (hqtR.eventually (eventually_gt_nhds hlt_p₀)).exists
    let N := max n₁ n₂
    have hxyN : (openSubgraph d (threshConfig (q N) u)).Adj x y := by
      rw [openSubgraph_adj]
      refine ⟨hxy.1, ?_⟩
      have hqN : (q n₂ : ℝ) ≤ (q N : ℝ) := by exact_mod_cast hq_mono (le_max_right n₁ n₂)
      have huxy : u s(x, y) ≤ (q N : ℝ) := le_trans hn₂.le hqN
      simp [threshConfig, huxy]
    have hconnN : Connected d (threshConfig (q N) u) y z :=
      connected_mono_config (threshConfig_mono (hq_mono (le_max_left n₁ n₂)) u) hconn₁
    exact ⟨N, (SimpleGraph.Adj.reachable hxyN).trans hconnN⟩

/-- Sequential left-continuity of `θ_d` at any supercritical density `p₀ > p_c(d)`. -/
theorem tendsto_theta_of_monotone_gt_pc {d : ℕ} (hd : 1 ≤ d)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1)
    {q : ℕ → ℝ≥0} (hq_mono : Monotone q) (hq_le : ∀ n, q n ≤ p₀)
    (hq0_gt : pc d < q 0) (hq_tendsto : Tendsto q atTop (nhds p₀)) :
    Tendsto (fun n => theta d (q n) ((hq_le n).trans hp₀)) atTop (nhds (theta d p₀ hp₀)) := by
  let P := uniformProduct d
  have hq1 : ∀ n, q n ≤ 1 := fun n => (hq_le n).trans hp₀
  have htheta_q0_pos : 0 < theta d (q 0) (hq1 0) := by
    by_contra h0
    push Not at h0
    have heq : theta d (q 0) (hq1 0) = 0 := le_antisymm h0 (theta_nonneg d (q 0) (hq1 0))
    have hle : q 0 ≤ pc d := le_pc_of_mem_subcriticalSet ⟨hq1 0, heq⟩
    exact not_lt_of_ge hle hq0_gt
  -- Almost-sure properties under the monotone coupling `P`
  have hae_q0 : ∀ᵐ u ∂P, ∃ x : Site d, (cluster d (threshConfig (q 0) u) x).Infinite := by
    have h1 := numInfiniteClusters_eq_one_ae_of_theta_pos hd (hq1 0) htheta_q0_pos
    rw [← map_uniformProduct_threshConfig (hq1 0)] at h1
    have h2 := ae_of_ae_map (measurable_threshConfig (q 0)).aemeasurable h1
    filter_upwards [h2] with u hu
    exact exists_infinite_cluster_of_num_eq_one hu
  have hae_bk : ∀ᵐ u ∂P, numInfiniteClusters d (threshConfig p₀ u) ≤ 1 := by
    have h1 := burton_keane_bernoulli d p₀ hp₀
    rw [← map_uniformProduct_threshConfig hp₀] at h1
    exact ae_of_ae_map (measurable_threshConfig p₀).aemeasurable h1
  have hae_ne : ∀ᵐ u ∂P, ∀ e : Sym2 (Site d), u e ≠ (p₀ : ℝ) :=
    ae_forall_edge_ne_uniformProduct d (p₀ : ℝ)
  -- Coupled percolation events
  let E (p : ℝ≥0) : Set (Sym2 (Site d) → ℝ) :=
    (threshConfig (d := d) p) ⁻¹' percolationEvent d
  have hE_mono : Monotone fun n => E (q n) := fun i j hij u hu =>
    hu.mono (cluster_mono_config (threshConfig_mono (hq_mono hij) u) (origin d))
  have hE_sub : (⋃ n, E (q n)) ⊆ E p₀ :=
    Set.iUnion_subset fun n u hu =>
      hu.mono (cluster_mono_config (threshConfig_mono (hq_le n) u) (origin d))
  -- Core van den Berg–Keane step: `E p₀ ⊆ ⋃ n, E (q n)` a.e.
  have hae_mem : ∀ᵐ u ∂P, u ∈ E p₀ → u ∈ ⋃ n, E (q n) := by
    filter_upwards [hae_q0, hae_bk, hae_ne] with u hq0 hbk hne hu0
    rcases hq0 with ⟨x, hx_inf_q0⟩
    have hx_inf_p₀ : (cluster d (threshConfig p₀ u) x).Infinite :=
      hx_inf_q0.mono (cluster_mono_config (threshConfig_mono (hq_le 0) u) x)
    have h0_inf_p₀ : (cluster d (threshConfig p₀ u) (origin d)).Infinite := hu0
    have hconn_p₀ : Connected d (threshConfig p₀ u) (origin d) x :=
      (numInfiniteClusters_le_one_iff d _).mp hbk (origin d) x h0_inf_p₀ hx_inf_p₀
    rcases hconn_p₀ with ⟨γ⟩
    obtain ⟨n, hconn_qn⟩ := exists_fin_stage_open_walk hq_mono hq_tendsto hne γ
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hx_inf_qn : (cluster d (threshConfig (q n) u) x).Infinite :=
      hx_inf_q0.mono (cluster_mono_config (threshConfig_mono (hq_mono (Nat.zero_le n)) u) x)
    have hcl_eq : cluster d (threshConfig (q n) u) (origin d) =
        cluster d (threshConfig (q n) u) x :=
      cluster_eq_of_connected hconn_qn
    change (cluster d (threshConfig (q n) u) (origin d)).Infinite
    rwa [hcl_eq]
  have hP_eq : P (⋃ n, E (q n)) = P (E p₀) := by
    apply le_antisymm (measure_mono hE_sub)
    have hnull : P (E p₀ \ ⋃ n, E (q n)) = 0 := by
      have hdiff_eq :
          (E p₀ \ ⋃ n, E (q n)) = {u | ¬ (u ∈ E p₀ → u ∈ ⋃ n, E (q n))} := by
        ext u
        simp [not_imp]
      rw [hdiff_eq, ← ae_iff]
      exact hae_mem
    have hsub : E p₀ ⊆ (⋃ n, E (q n)) ∪ (E p₀ \ ⋃ n, E (q n)) := fun u hu => by
      by_cases hmem : u ∈ ⋃ n, E (q n)
      · exact Or.inl hmem
      · exact Or.inr ⟨hu, hmem⟩
    calc P (E p₀)
        ≤ P ((⋃ n, E (q n)) ∪ (E p₀ \ ⋃ n, E (q n))) := measure_mono hsub
      _ ≤ P (⋃ n, E (q n)) + P (E p₀ \ ⋃ n, E (q n)) := measure_union_le _ _
      _ = P (⋃ n, E (q n)) := by rw [hnull, add_zero]
  have hmeas_perc : MeasurableSet (percolationEvent d) := by
    rw [← percolationEventInSet_univ]
    exact measurableSet_percolationEventInSet d Set.univ
  have hP_theta : ∀ (p : ℝ≥0) (hp : p ≤ 1), (P (E p)).toReal = theta d p hp := by
    intro p hp
    rw [theta, Measure.real, ← map_uniformProduct_threshConfig hp,
      Measure.map_apply (measurable_threshConfig p) hmeas_perc]
  have htend_enn := tendsto_measure_iUnion_atTop (μ := P) hE_mono
  rw [hP_eq] at htend_enn
  have htend_real := (ENNReal.tendsto_toReal (measure_ne_top P (E p₀))).comp htend_enn
  rw [hP_theta p₀ hp₀] at htend_real
  exact htend_real.congr fun n => hP_theta (q n) (hq1 n)

private lemma continuousWithinAt_Iic_of_monotone_seq (f : {r : ℝ≥0 // r ≤ 1} → ℝ)
    (hmono : Monotone f) (p₀ : {r : ℝ≥0 // r ≤ 1})
    (q : ℕ → {r : ℝ≥0 // r ≤ 1}) (hq_lt : ∀ n, (q n).1 < p₀.1)
    (hseq : Tendsto (fun n => f (q n)) atTop (nhds (f p₀))) :
    ContinuousWithinAt f (Set.Iic p₀) p₀ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
  have hopen : IsOpen {x : {r : ℝ≥0 // r ≤ 1} | (q N).1 < x.1} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hgt_mem : {x : {r : ℝ≥0 // r ≤ 1} | (q N).1 < x.1} ∈ nhdsWithin p₀ (Set.Iic p₀) :=
    nhdsWithin_le_nhds (hopen.mem_nhds (hq_lt N))
  filter_upwards [hgt_mem, self_mem_nhdsWithin] with x hx_gt hx_le
  have hlo : f (q N) ≤ f x := hmono (Subtype.mk_le_mk.mpr (le_of_lt hx_gt))
  have hhi : f x ≤ f p₀ := hmono hx_le
  have hN_eps : |f (q N) - f p₀| < ε := by
    simpa [Real.dist_eq] using hN N le_rfl
  have h1 := (abs_lt.mp hN_eps).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Left-continuity of `θ_d` in the supercritical phase (van den Berg–Keane 1984):**
for every `d ≥ 1` and every `p₀ > p_c(d)`, `thetaOnUnit d` is left-continuous at `p₀`. -/
theorem theta_continuousWithinAt_Iic_of_gt_pc {d : ℕ} (hd : 1 ≤ d)
    (p₀ : {q : ℝ≥0 // q ≤ 1}) (hgt : pc d < p₀.1) :
    ContinuousWithinAt (thetaOnUnit d) (Set.Iic p₀) p₀ := by
  have hmono : Monotone (thetaOnUnit d) := fun a b hab => by
    change theta d a.1 a.2 ≤ theta d b.1 b.2
    rw [← thetaInSet_univ d a.1 a.2, ← thetaInSet_univ d b.1 b.2]
    exact thetaInSet_mono_p d Set.univ a.2 b.2 hab
  let m : ℝ≥0 := (pc d + p₀.1) / 2
  have hpcR : (pc d : ℝ) < (p₀.1 : ℝ) := NNReal.coe_lt_coe.mpr hgt
  have hm_coe : (m : ℝ) = ((pc d : ℝ) + (p₀.1 : ℝ)) / 2 := by
    simp [m]
  have hm_gt : pc d < m := NNReal.coe_lt_coe.mp (by rw [hm_coe]; linarith)
  have hm_lt : m < p₀.1 := NNReal.coe_lt_coe.mp (by rw [hm_coe]; linarith)
  let q : ℕ → ℝ≥0 := fun n =>
    ⟨max (m : ℝ) ((p₀.1 : ℝ) - 1 / ((n : ℝ) + 1)), le_trans (m.coe_nonneg) (le_max_left _ _)⟩
  have hq_mono : Monotone q := fun i j hij => by
    apply NNReal.coe_le_coe.mp
    change max (m : ℝ) ((p₀.1 : ℝ) - 1 / ((i : ℝ) + 1)) ≤
      max (m : ℝ) ((p₀.1 : ℝ) - 1 / ((j : ℝ) + 1))
    apply max_le_max_left
    have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hq_le : ∀ n, q n ≤ p₀.1 := fun n =>
    NNReal.coe_le_coe.mp (max_le (NNReal.coe_le_coe.mpr hm_lt.le) (sub_le_self _ (by positivity)))
  have hq_lt : ∀ n, q n < p₀.1 := fun n =>
    NNReal.coe_lt_coe.mp (max_lt (NNReal.coe_lt_coe.mpr hm_lt) (sub_lt_self _ (by positivity)))
  have hq0_gt : pc d < q 0 :=
    lt_of_lt_of_le hm_gt (NNReal.coe_le_coe.mp (le_max_left _ _))
  have hq_tendsto : Tendsto q atTop (nhds p₀.1) := by
    rw [← NNReal.tendsto_coe]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Tendsto (fun n : ℕ => (p₀.1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (p₀.1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv
    have hmax : Tendsto (fun n : ℕ => max (m : ℝ) ((p₀.1 : ℝ) - 1 / ((n : ℝ) + 1)))
        atTop (nhds (max (m : ℝ) (p₀.1 : ℝ))) :=
      tendsto_const_nhds.max hsub
    rwa [max_eq_right (NNReal.coe_le_coe.mpr hm_lt.le)] at hmax
  have hseq := tendsto_theta_of_monotone_gt_pc hd p₀.2 hq_mono hq_le hq0_gt hq_tendsto
  exact continuousWithinAt_Iic_of_monotone_seq (thetaOnUnit d) hmono p₀
    (fun n => ⟨q n, (hq_le n).trans p₀.2⟩) hq_lt hseq

/-! ## D. Right-continuity everywhere, continuity off `p_c(d)`, and global criterion -/

/-- Right-continuity of `thetaOnUnit d` at every point `p₀ ∈ [0, 1]`. -/
theorem theta_continuousWithinAt_Ici (d : ℕ) (p₀ : {q : ℝ≥0 // q ≤ 1}) :
    ContinuousWithinAt (thetaOnUnit d) (Set.Ici p₀) p₀ := by
  have hr := thetaInSet_continuousWithinAt_right d Set.univ p₀
  have heq : (fun p : {q : ℝ≥0 // q ≤ 1} => thetaInSet d Set.univ p.1 p.2) = thetaOnUnit d := by
    funext p; exact thetaInSet_univ d p.1 p.2
  rw [heq] at hr
  have hset : ({p : {q : ℝ≥0 // q ≤ 1} | p₀.1 ≤ p.1} : Set {q : ℝ≥0 // q ≤ 1}) = Set.Ici p₀ := by
    ext p; rfl
  rwa [hset] at hr

/-- Continuity of `thetaOnUnit d` at every subcritical density `p₀ < p_c(d)`. -/
theorem theta_continuousAt_of_lt_pc (d : ℕ) (p₀ : {q : ℝ≥0 // q ≤ 1}) (hlt : p₀.1 < pc d) :
    ContinuousAt (thetaOnUnit d) p₀ := by
  have hzero : ∀ p : {q : ℝ≥0 // q ≤ 1}, p.1 < pc d → thetaOnUnit d p = 0 := by
    intro p hp
    change theta d p.1 p.2 = 0
    rw [← thetaInSet_univ d p.1 p.2]
    exact thetaInSet_eq_zero_of_lt_pcInSet p.2 (by rw [pcInSet_univ]; exact hp)
  have hopen : IsOpen {p : {q : ℝ≥0 // q ≤ 1} | p.1 < pc d} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hnhds : {p : {q : ℝ≥0 // q ≤ 1} | p.1 < pc d} ∈ nhds p₀ :=
    hopen.mem_nhds hlt
  have hev : thetaOnUnit d =ᶠ[nhds p₀] fun _ => (0 : ℝ) := by
    filter_upwards [hnhds] with p hp
    exact hzero p hp
  exact continuousAt_const.congr hev.symm

/-- **van den Berg–Keane theorem (1984) / Grimmett Theorem 8.8:**
for every dimension `d ≥ 1` and every `p₀ ∈ [0, 1]` with `p₀ ≠ p_c(d)`, the percolation
probability `p ↦ θ_d(p)` is continuous at `p₀`. -/
theorem theta_continuousAt_of_ne_pc {d : ℕ} (hd : 1 ≤ d)
    (p₀ : {q : ℝ≥0 // q ≤ 1}) (hne : p₀.1 ≠ pc d) :
    ContinuousAt (thetaOnUnit d) p₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact theta_continuousAt_of_lt_pc d p₀ hlt
  · exact continuousAt_iff_continuous_left_right.mpr
      ⟨theta_continuousWithinAt_Iic_of_gt_pc hd p₀ hgt,
       theta_continuousWithinAt_Ici d p₀⟩

/-- **Global continuity equivalence:** in every dimension `d ≥ 1` (in particular `d = 3`),
`p ↦ θ_d(p)` is continuous on all of `[0, 1]` if and only if `θ_d(p_c(d)) = 0`. -/
theorem continuous_thetaOnUnit_iff_theta_pc_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    Continuous (thetaOnUnit d) ↔ theta d (pc d) pc_le_one = 0 := by
  constructor
  · intro hcont
    have hpc_pos : (0 : ℝ≥0) < pc d := by
      have hlb := one_div_two_mul_sub_one_le_pc (d := d) (by omega)
      have hpos : (0 : ℝ≥0) < 1 / ((2 * d - 1 : ℕ) : ℝ≥0) := by
        apply div_pos one_pos
        exact_mod_cast (by omega : 0 < 2 * d - 1)
      exact lt_of_lt_of_le hpos hlb
    let q : ℕ → {r : ℝ≥0 // r ≤ 1} := fun n =>
      ⟨⟨max 0 ((pc d : ℝ) - 1 / ((n : ℝ) + 1)), le_max_left _ _⟩, by
        have hlt : max (0 : ℝ) ((pc d : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (pc d : ℝ) :=
          max_le (pc d).coe_nonneg (sub_le_self _ (by positivity))
        exact le_trans (by exact_mod_cast hlt) pc_le_one⟩
    have hq_lt : ∀ n, (q n).1 < pc d := fun n => by
      change max (0 : ℝ) ((pc d : ℝ) - 1 / ((n : ℝ) + 1)) < (pc d : ℝ)
      exact max_lt (by exact_mod_cast hpc_pos) (sub_lt_self _ (by positivity))
    have hq_zero : ∀ n, thetaOnUnit d (q n) = 0 := fun n => by
      change theta d (q n).1 (q n).2 = 0
      rw [← thetaInSet_univ d (q n).1 (q n).2]
      exact thetaInSet_eq_zero_of_lt_pcInSet (q n).2 (by rw [pcInSet_univ]; exact hq_lt n)
    have hq_tendsto : Tendsto q atTop (nhds ⟨pc d, pc_le_one⟩) := by
      rw [tendsto_subtype_rng, ← NNReal.tendsto_coe]
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub :
          Tendsto (fun n : ℕ => (pc d : ℝ) - 1 / ((n : ℝ) + 1)) atTop (nhds (pc d : ℝ)) := by
        simpa using tendsto_const_nhds.sub hinv
      have hmax := tendsto_const_nhds (x := (0 : ℝ)).max hsub
      rwa [max_eq_right (pc d).coe_nonneg] at hmax
    have ht0 :
        Tendsto (fun n => thetaOnUnit d (q n)) atTop (nhds (thetaOnUnit d ⟨pc d, pc_le_one⟩)) :=
      (hcont.tendsto ⟨pc d, pc_le_one⟩).comp hq_tendsto
    have htconst : Tendsto (fun n => thetaOnUnit d (q n)) atTop (nhds 0) := by
      simpa only [hq_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique ht0 htconst
  · intro hzero
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hpc : p₀.1 = pc d
    · have hp₀_eq : p₀ = ⟨pc d, pc_le_one⟩ := Subtype.ext hpc
      subst hp₀_eq
      refine continuousAt_iff_continuous_left_right.mpr ⟨?_, theta_continuousWithinAt_Ici d _⟩
      -- On `Set.Iic ⟨pc d, pc_le_one⟩`, `thetaOnUnit d` is identically `0`
      have hconst : EqOn (thetaOnUnit d) (fun _ => (0 : ℝ)) (Set.Iic ⟨pc d, pc_le_one⟩) := by
        intro p hp
        rcases lt_or_eq_of_le (show p.1 ≤ pc d from hp) with hlt | heq
        · change theta d p.1 p.2 = 0
          rw [← thetaInSet_univ d p.1 p.2]
          exact thetaInSet_eq_zero_of_lt_pcInSet p.2 (by rw [pcInSet_univ]; exact hlt)
        · have : p = ⟨pc d, pc_le_one⟩ := Subtype.ext heq
          subst this
          exact hzero
      exact continuousWithinAt_const.congr hconst hzero
    · exact theta_continuousAt_of_ne_pc hd p₀ hpc

end Percolation
end StatMech
