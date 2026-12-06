/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Mountain Pass Theorem (Ambrosetti–Rabinowitz 1973)

We prove the Ambrosetti–Rabinowitz Mountain Pass Theorem in real Banach spaces via Ekeland's
variational principle:

1. `ekeland_variational_principle`: on any complete metric space `X`, a continuous functional `Φ`
   bounded below satisfies that for every `x₀ ∈ X` and `δ > 0`, there is `y ∈ X` with
   `Φ y ≤ Φ x₀` and `Φ y - δ * dist y z ≤ Φ z` for all `z ∈ X`.
2. Applying Ekeland's principle to `Φ(γ) = ⨆ t : I, f (γ t)` on the complete metric space of
   continuous paths from `a` to `b` yields paths `η_n` with `Φ(η_n) < c + 1 / (n + 1)` and
   slope bound `δ_n = 1 / (n + 1)`.
3. For each Ekeland minimizer `η` with slope `δ > 0`, we show there is a maximizing time
   `t ∈ K(η) = {t ∈ I | f (η t) = Φ(η)}` where `‖fderiv ℝ f (η t)‖ ≤ 2 * δ`. Otherwise, a
   finite partition of unity built from `Metric.infDist` gives a continuous perturbation field
   `w : C(I, E)` with `w 0 = w 1 = 0`, `‖w‖ ≤ 1`, and `f'(η t)(w t) < -2 * δ` on `K(η)`.
   Applying the Mean Value Theorem to `γ_h = η + h • w` contradicts the Ekeland inequality.
4. The resulting Palais–Smale sequence `u_n = η_n t_n` has `f(u_n) → c ≥ ε` and `f'(u_n) → 0`,
   so the Palais–Smale condition yields a critical point `x` with `f x = c`.
-/

namespace MathlibExt.Analysis.MountainPass

open Set Filter Topology
open scoped unitInterval

/-- **Ekeland's variational principle** for continuous functionals bounded below on a complete
metric space. -/
private lemma ekeland_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    {Φ : X → ℝ} (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, B ≤ Φ x)
    (x₀ : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : X, Φ y ≤ Φ x₀ ∧ ∀ z : X, Φ y - δ * dist y z ≤ Φ z := by
  let S : X → Set X := fun x => {z : X | Φ z + δ * dist x z ≤ Φ x}
  have hmem_self : ∀ x : X, x ∈ S x := fun x => by simp [S]
  have hS_bdd : ∀ x : X, BddBelow (Φ '' S x) := fun x => ⟨B, by rintro _ ⟨z, _, rfl⟩; exact hB z⟩
  have hstep : ∀ x : X, ∃ x' ∈ S x, Φ x' ≤ (Φ x + sInf (Φ '' S x)) / 2 := by
    intro x
    let m := sInf (Φ '' S x)
    have hm_le : m ≤ Φ x := csInf_le (hS_bdd x) ⟨x, hmem_self x, rfl⟩
    by_cases hlt : m < Φ x
    · have hmid : sInf (Φ '' S x) < (Φ x + m) / 2 := by dsimp [m]; linarith
      have hne_im : (Φ '' S x).Nonempty := ⟨Φ x, x, hmem_self x, rfl⟩
      obtain ⟨_, ⟨x', hx', rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne_im hmid
      exact ⟨x', hx', hlt'.le⟩
    · have hmeq : m = Φ x := le_antisymm hm_le (not_lt.mp hlt)
      exact ⟨x, hmem_self x, by linarith⟩
  choose next hnext_mem hnext_le using hstep
  let u : ℕ → X := fun n => next^[n] x₀
  have hu_step : ∀ n : ℕ, Φ (u (n + 1)) + δ * dist (u n) (u (n + 1)) ≤ Φ (u n) := by
    intro n
    have h := hnext_mem (u n)
    simpa only [S, Set.mem_ofPred_eq, u, Function.iterate_succ_apply'] using h
  have hu_half : ∀ n : ℕ, Φ (u (n + 1)) ≤ (Φ (u n) + sInf (Φ '' S (u n))) / 2 := by
    intro n
    simpa only [u, Function.iterate_succ_apply'] using hnext_le (u n)
  have hu_dist : ∀ n k : ℕ, n ≤ k → Φ (u k) + δ * dist (u n) (u k) ≤ Φ (u n) := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => simp
    | succ k hnk ih =>
      have htri : dist (u n) (u (k + 1)) ≤ dist (u n) (u k) + dist (u k) (u (k + 1)) :=
        dist_triangle _ _ _
      have h1 := hu_step k
      nlinarith
  have hΦ_anti : Antitone (fun n => Φ (u n)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have := hu_step n
    have hnn : 0 ≤ δ * dist (u n) (u (n + 1)) := mul_nonneg hδ.le dist_nonneg
    linarith
  have hΦ_tendsto : Tendsto (fun n => Φ (u n)) atTop (nhds (⨅ n, Φ (u n))) :=
    tendsto_atTop_ciInf hΦ_anti ⟨B, by rintro _ ⟨n, rfl⟩; exact hB (u n)⟩
  have hΦ_cauchy : CauchySeq (fun n => Φ (u n)) := hΦ_tendsto.cauchySeq
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hΦ_cauchy (δ * η) (mul_pos hδ hη)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    have hd := hu_dist m n hmn
    have hdiff : dist (Φ (u m)) (Φ (u n)) < δ * η := hN m hm n hn
    rw [Real.dist_eq] at hdiff
    have hsub : Φ (u m) - Φ (u n) < δ * η := lt_of_le_of_lt (le_abs_self _) hdiff
    have : δ * dist (u m) (u n) < δ * η := by linarith
    exact lt_of_mul_lt_mul_left this hδ.le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hy_in_S : ∀ n : ℕ, y ∈ S (u n) := by
    intro n
    have hlim : Tendsto (fun k => Φ (u k) + δ * dist (u n) (u k)) atTop
        (nhds (Φ y + δ * dist (u n) y)) :=
      (hΦ.continuousAt.tendsto.comp hy).add
        (tendsto_const_nhds.mul
          ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hy))
    have hev : ∀ᶠ k in atTop, Φ (u k) + δ * dist (u n) (u k) ≤ Φ (u n) :=
      Filter.eventually_atTop.mpr ⟨n, fun k hnk => hu_dist n k hnk⟩
    exact le_of_tendsto hlim hev
  refine ⟨y, ?_, ?_⟩
  · have h0 := hy_in_S 0
    have hnn : 0 ≤ δ * dist x₀ y := mul_nonneg hδ.le dist_nonneg
    simp only [S, Set.mem_ofPred_eq, u, Function.iterate_zero_apply] at h0
    linarith
  · intro z
    by_contra hlt
    push Not at hlt
    have hz_in_S : ∀ n : ℕ, z ∈ S (u n) := by
      intro n
      have hyn : Φ y + δ * dist (u n) y ≤ Φ (u n) := hy_in_S n
      have htri : dist (u n) z ≤ dist (u n) y + dist y z := dist_triangle _ _ _
      change Φ z + δ * dist (u n) z ≤ Φ (u n)
      nlinarith
    have hinf_le : ∀ n : ℕ, sInf (Φ '' S (u n)) ≤ Φ z := fun n =>
      csInf_le (hS_bdd (u n)) ⟨z, hz_in_S n, rfl⟩
    have hstep_z : ∀ n : ℕ, Φ (u (n + 1)) ≤ (Φ (u n) + Φ z) / 2 := fun n => by
      linarith [hu_half n, hinf_le n]
    have hlimL : Tendsto (fun n => Φ (u (n + 1))) atTop (nhds (Φ y)) :=
      (hΦ.continuousAt.tendsto.comp hy).comp (tendsto_add_atTop_nat 1)
    have hlimR : Tendsto (fun n => (Φ (u n) + Φ z) / 2) atTop (nhds ((Φ y + Φ z) / 2)) :=
      ((hΦ.continuousAt.tendsto.comp hy).add tendsto_const_nhds).div_const 2
    have hle : Φ y ≤ (Φ y + Φ z) / 2 := le_of_tendsto_of_tendsto hlimL hlimR
      (Filter.Eventually.of_forall hstep_z)
    have hnn : 0 ≤ δ * dist y z := mul_nonneg hδ.le dist_nonneg
    linarith

private abbrev PathSpace {E : Type*} [TopologicalSpace E] (a b : E) : Type _ :=
  {γ : C(I, E) // γ 0 = a ∧ γ 1 = b}

private lemma isClosed_pathSpace {E : Type*} [MetricSpace E] (a b : E) :
    IsClosed {γ : C(I, E) | γ 0 = a ∧ γ 1 = b} := by
  have hev : ∀ t : I, Continuous (fun γ : C(I, E) => γ t) := fun t =>
    Metric.continuous_iff.mpr fun γ₀ ε hε =>
      ⟨ε, hε, fun γ hγ => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hγ⟩
  exact (isClosed_eq (hev 0) continuous_const).inter (isClosed_eq (hev 1) continuous_const)

private lemma bddAbove_comp_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) (γ : C(I, E)) :
    BddAbove (Set.range fun t : I => f (γ t)) :=
  (isCompact_univ.image (hf.comp γ.continuous)).bddAbove.mono (by
    rintro _ ⟨t, rfl⟩; exact ⟨t, Set.mem_univ t, rfl⟩)

private lemma continuous_pathSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) (a b : E) :
    Continuous (fun γ : PathSpace a b => ⨆ t : I, f (γ.1 t)) := by
  rw [Metric.continuous_iff]
  intro γ₀ η hη
  have hpt : ∀ t : I, ∃ δ > 0, ∀ y : E, dist y (γ₀.1 t) < δ → |f y - f (γ₀.1 t)| < η / 3 := by
    intro t
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (η / 3) (by positivity)
    exact ⟨δ, hδ, fun y hy => by simpa [Real.dist_eq] using hball hy⟩
  choose δ hδ_pos hδ_spec using hpt
  let U : I → Set I := fun t => {s : I | dist (γ₀.1 s) (γ₀.1 t) < δ t / 2}
  have hU_open : ∀ t : I, IsOpen (U t) := fun t =>
    isOpen_lt (γ₀.1.continuous.dist continuous_const) continuous_const
  have hcover : (Set.univ : Set I) ⊆ ⋃ t : I, U t := fun t _ =>
    Set.mem_iUnion.mpr ⟨t, by simp [U, hδ_pos t]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := hs (Set.mem_univ (0 : I))
    simp [hempty] at h0
  let ρ : ℝ := s.inf' hs_ne fun t => δ t / 2
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_inf'_iff]
    intro t _
    exact half_pos (hδ_pos t)
  refine ⟨ρ, hρ_pos, fun γ hγ => ?_⟩
  have hclose : ∀ t : I, |f (γ.1 t) - f (γ₀.1 t)| ≤ 2 * η / 3 := by
    intro t
    have ht : t ∈ ⋃ u ∈ s, U u := hs (Set.mem_univ t)
    simp only [Set.mem_iUnion] at ht
    obtain ⟨u, hu_mem, htu⟩ := ht
    simp only [U, Set.mem_ofPred_eq] at htu
    have hρ_le : ρ ≤ δ u / 2 := Finset.inf'_le (fun v => δ v / 2) hu_mem
    have hdist_pt : dist (γ.1 t) (γ₀.1 t) < ρ := by
      have h1 : dist (γ.1 t) (γ₀.1 t) ≤ dist γ.1 γ₀.1 := ContinuousMap.dist_apply_le_dist t
      exact lt_of_le_of_lt h1 hγ
    have hdist_u : dist (γ.1 t) (γ₀.1 u) < δ u := by
      have htri := dist_triangle (γ.1 t) (γ₀.1 t) (γ₀.1 u)
      linarith
    have hdist_u0 : dist (γ₀.1 t) (γ₀.1 u) < δ u := by linarith [hδ_pos u]
    have h1 := hδ_spec u (γ.1 t) hdist_u
    have h2 := hδ_spec u (γ₀.1 t) hdist_u0
    have htri_abs : |f (γ.1 t) - f (γ₀.1 t)| ≤
        |f (γ.1 t) - f (γ₀.1 u)| + |f (γ₀.1 t) - f (γ₀.1 u)| := by
      have heq : f (γ.1 t) - f (γ₀.1 t) =
          (f (γ.1 t) - f (γ₀.1 u)) - (f (γ₀.1 t) - f (γ₀.1 u)) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  have hle1 : (⨆ t : I, f (γ.1 t)) ≤ (⨆ t : I, f (γ₀.1 t)) + 2 * η / 3 := by
    refine ciSup_le fun t => ?_
    have h1 := hclose t
    have h2 : f (γ₀.1 t) ≤ ⨆ s : I, f (γ₀.1 s) := le_ciSup (bddAbove_comp_path hf γ₀.1) t
    linarith [(abs_le.mp h1).2]
  have hle2 : (⨆ t : I, f (γ₀.1 t)) ≤ (⨆ t : I, f (γ.1 t)) + 2 * η / 3 := by
    refine ciSup_le fun t => ?_
    have h1 := hclose t
    have h2 : f (γ.1 t) ≤ ⨆ s : I, f (γ.1 s) := le_ciSup (bddAbove_comp_path hf γ.1) t
    linarith [(abs_le.mp h1).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma pathSup_ge_of_mountainRange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) {a b : E} {ε r : ℝ}
    (hr : 0 < r) (hsphere : ∀ y ∈ Metric.sphere a r, ε ≤ f y) (hb_far : r < ‖b - a‖)
    (γ : Path a b) : ε ≤ ⨆ t : I, f (γ t) := by
  let g : I → ℝ := fun t => ‖γ t - a‖
  have hg_cont : Continuous g := (γ.continuous.sub continuous_const).norm
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = ‖b - a‖ := by simp [g]
  have hmem : r ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
  have hmem' : r ∈ g '' Set.Icc (0 : I) 1 := by
    have hIcc : Set.Icc (g 0) (g 1) ⊆ g '' Set.Icc (0 : I) 1 :=
      intermediate_value_Icc zero_le_one hg_cont.continuousOn
    exact hIcc hmem
  rcases hmem' with ⟨t₀, _, ht₀⟩
  have hsph : γ t₀ ∈ Metric.sphere a r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    exact ht₀
  exact le_trans (hsphere _ hsph) (le_ciSup (bddAbove_comp_path hf γ.toContinuousMap) t₀)

private lemma exists_near_critical_on_ekeland_path
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a b : E} {ε : ℝ}
    (hfa : f a = 0) (hε : 0 < ε) (hfb : f b ≤ 0)
    (η : PathSpace a b) (hη_ge : ε ≤ ⨆ t : I, f (η.1 t))
    {δ : ℝ} (hδ : 0 < δ)
    (hekeland : ∀ γ : PathSpace a b,
      (⨆ t : I, f (η.1 t)) - δ * dist η γ ≤ ⨆ t : I, f (γ.1 t)) :
    ∃ t : I, f (η.1 t) = ⨆ s : I, f (η.1 s) ∧ ‖fderiv ℝ f (η.1 t)‖ ≤ 2 * δ := by
  let M : ℝ := ⨆ s : I, f (η.1 s)
  let K : Set I := {t : I | f (η.1 t) = M}
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hK_closed : IsClosed K := isClosed_eq (hf_cont.comp η.1.continuous) continuous_const
  have hK_comp : IsCompact K := isCompact_univ.of_isClosed_subset hK_closed (Set.subset_univ _)
  have hK_ne : K.Nonempty := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn ⟨0, Set.mem_univ _⟩
      (hf_cont.comp η.1.continuous).continuousOn
    refine ⟨t₀, le_antisymm (le_ciSup (bddAbove_comp_path hf_cont η.1) t₀) ?_⟩
    exact ciSup_le fun s => ht₀ (Set.mem_univ s)
  have h0_not_K : (0 : I) ∉ K := by
    intro h0
    have : f a = M := by simpa [K, η.2.1] using h0
    linarith
  have h1_not_K : (1 : I) ∉ K := by
    intro h1
    have : f b = M := by simpa [K, η.2.2] using h1
    linarith
  by_contra hno
  push Not at hno
  have hvec : ∀ t : I, t ∈ K → ∃ v : E, ‖v‖ = 1 ∧ fderiv ℝ f (η.1 t) v < -2 * δ := by
    intro t ht
    have hgt : 2 * δ < ‖fderiv ℝ f (η.1 t)‖ := hno t ht
    have hnot_le : ¬ ‖fderiv ℝ f (η.1 t)‖ ≤ 2 * δ := not_le.mpr hgt
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)] at hnot_le
    push Not at hnot_le
    obtain ⟨x, hx⟩ := hnot_le
    have hx_ne : x ≠ 0 := by
      intro hx0; subst hx0; simp at hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u : E := (‖x‖⁻¹) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hLu : 2 * δ < |fderiv ℝ f (η.1 t) u| := by
      have h1 : fderiv ℝ f (η.1 t) u = ‖x‖⁻¹ * fderiv ℝ f (η.1 t) x := by
        simp [u, map_smul, smul_eq_mul]
      rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hnx)]
      have h2 : 2 * δ * ‖x‖ < |fderiv ℝ f (η.1 t) x| := by
        simpa [Real.norm_eq_abs] using hx
      exact (lt_inv_mul_iff₀' hnx).mpr (by linarith)
    rcases lt_or_ge (fderiv ℝ f (η.1 t) u) 0 with hneg | hnonneg
    · rw [abs_of_neg hneg] at hLu
      exact ⟨u, hu_norm, by linarith⟩
    · rw [abs_of_nonneg hnonneg] at hLu
      exact ⟨-u, by simpa using hu_norm, by simp only [map_neg]; linarith⟩
  have hopen_cover : ∀ t : I, ∃ U : Set I, ∃ v : E,
      IsOpen U ∧ (0 : I) ∉ U ∧ (1 : I) ∉ U ∧ ‖v‖ = 1 ∧
      (t ∈ K → t ∈ U) ∧ (∀ s ∈ U, fderiv ℝ f (η.1 s) v < -2 * δ) := by
    intro t
    by_cases ht : t ∈ K
    · obtain ⟨v, hv_norm, hv_lt⟩ := hvec t ht
      let U : Set I := {s : I | fderiv ℝ f (η.1 s) v < -2 * δ} ∩ ({0, 1} : Set I)ᶜ
      have hcont_ev : Continuous (fun s : I => fderiv ℝ f (η.1 s) v) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp (hf'_cont.comp η.1.continuous)
      have hopen_pair : IsOpen ({0, 1} : Set I)ᶜ :=
        ((Set.finite_singleton (1 : I)).insert 0).isClosed.isOpen_compl
      refine ⟨U, v, (isOpen_lt hcont_ev continuous_const).inter hopen_pair,
        by simp [U], by simp [U], hv_norm,
        fun _ => ⟨hv_lt, by rintro (rfl | rfl); exacts [h0_not_K ht, h1_not_K ht]⟩,
        fun s hs => hs.1⟩
    · have hnt : ∃ v : E, ‖v‖ = 1 := by
        obtain ⟨v, hv_norm, _⟩ := hvec hK_ne.some hK_ne.some_mem
        exact ⟨v, hv_norm⟩
      obtain ⟨v, hv_norm⟩ := hnt
      exact ⟨∅, v, isOpen_empty, Set.notMem_empty _, Set.notMem_empty _, hv_norm,
        fun h => absurd h ht, fun _ hs => False.elim hs⟩
  choose U v hU_open h0_not_U h1_not_U hv_norm ht_mem_U hU_lt using hopen_cover
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover U hU_open (fun t ht =>
    Set.mem_iUnion.mpr ⟨t, ht_mem_U t ht⟩)
  let dK : I → ℝ := fun u => Metric.infDist u K
  let dU : I → I → ℝ := fun j u => Metric.infDist u (U j)ᶜ
  let denom : I → ℝ := fun u => dK u + ∑ j ∈ s, dU j u
  have hdK_nonneg : ∀ u, 0 ≤ dK u := fun _ => Metric.infDist_nonneg
  have hdU_nonneg : ∀ j u, 0 ≤ dU j u := fun _ _ => Metric.infDist_nonneg
  have hdU_pos_iff : ∀ j u, 0 < dU j u ↔ u ∈ U j := by
    intro j u
    dsimp only [dU]
    have hne : ((U j)ᶜ : Set I).Nonempty := ⟨0, Set.mem_compl (h0_not_U j)⟩
    rw [← Metric.infDist_pos_iff_notMem_closure hne, (hU_open j).isClosed_compl.closure_eq,
      Set.mem_compl_iff, not_not]
  have hdenom_pos : ∀ u : I, 0 < denom u := by
    intro u
    by_cases hu : u ∈ K
    · have hu_cov := hs hu
      simp only [Set.mem_iUnion] at hu_cov
      obtain ⟨j, hj_mem, huj⟩ := hu_cov
      have hpos : 0 < dU j u := (hdU_pos_iff j u).mpr huj
      have hsum_ge : dU j u ≤ ∑ k ∈ s, dU k u :=
        Finset.single_le_sum (fun k _ => hdU_nonneg k u) hj_mem
      dsimp only [denom]
      linarith [hdK_nonneg u]
    · have hpos : 0 < dK u := by
        dsimp only [dK]
        rw [← Metric.infDist_pos_iff_notMem_closure hK_ne, hK_closed.closure_eq]
        exact hu
      have hsum_nn : 0 ≤ ∑ k ∈ s, dU k u := Finset.sum_nonneg fun k _ => hdU_nonneg k u
      dsimp only [denom]
      linarith
  have hdenom_c : Continuous denom := by
    have hsum_c : ∀ t : Finset I, Continuous (fun u : I => ∑ k ∈ t, dU k u) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : I => (0 : ℝ)))
      | @insert a t ha ih =>
        have hfun : (fun u : I => ∑ k ∈ insert a t, dU k u) =
            fun u : I => dU a u + ∑ k ∈ t, dU k u := by
          funext u; exact Finset.sum_insert ha
        rw [hfun]
        exact (Metric.continuous_infDist_pt (U a)ᶜ).add ih
    exact (Metric.continuous_infDist_pt K).add (hsum_c s)
  let w : I → E := fun u => ∑ j ∈ s, (dU j u / denom u) • v j
  have hw_cont : Continuous w := by
    have hsum_c : ∀ t : Finset I,
        Continuous (fun u : I => ∑ j ∈ t, (dU j u / denom u) • v j) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : I => (0 : E)))
      | @insert a t ha ih =>
        have hfun : (fun u : I => ∑ j ∈ insert a t, (dU j u / denom u) • v j) =
            fun u : I => (dU a u / denom u) • v a + ∑ j ∈ t, (dU j u / denom u) • v j := by
          funext u; exact Finset.sum_insert ha
        rw [hfun]
        exact (((Metric.continuous_infDist_pt (U a)ᶜ).div hdenom_c
          fun u => (hdenom_pos u).ne').smul continuous_const).add ih
    exact hsum_c s
  have hw0 : w 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : dU j 0 = 0 := Metric.infDist_zero_of_mem (h0_not_U j)
    simp [h0]
  have hw1 : w 1 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : dU j 1 = 0 := Metric.infDist_zero_of_mem (h1_not_U j)
    simp [h1]
  have hsum_div_eq : ∀ u : I, ∑ j ∈ s, dU j u / denom u = (∑ j ∈ s, dU j u) / denom u := by
    intro u
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hw_norm : ∀ u : I, ‖w u‖ ≤ 1 := by
    intro u
    calc
      ‖w u‖ ≤ ∑ j ∈ s, ‖(dU j u / denom u) • v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ s, dU j u / denom u := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, hv_norm j, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (hdU_nonneg j u) (hdenom_pos u).le)]
      _ = (∑ j ∈ s, dU j u) / denom u := hsum_div_eq u
      _ ≤ 1 := by
          rw [div_le_one (hdenom_pos u)]
          dsimp only [denom]
          linarith [hdK_nonneg u]
  have hw_deriv_K : ∀ u ∈ K, fderiv ℝ f (η.1 u) (w u) < -2 * δ := by
    intro u hu
    have hdK0 : dK u = 0 := Metric.infDist_zero_of_mem hu
    have hsum_wt : ∑ j ∈ s, dU j u / denom u = 1 := by
      rw [hsum_div_eq u]
      have hden_eq : denom u = ∑ j ∈ s, dU j u := by simp [denom, hdK0]
      rw [← hden_eq, div_self (hdenom_pos u).ne']
    have hterm_le : ∀ j ∈ s,
        (dU j u / denom u) * fderiv ℝ f (η.1 u) (v j) ≤ (dU j u / denom u) * (-2 * δ) := by
      intro j _
      by_cases hpos : 0 < dU j u
      · have huj : u ∈ U j := (hdU_pos_iff j u).mp hpos
        exact mul_le_mul_of_nonneg_left (hU_lt j u huj).le
          (div_nonneg (hdU_nonneg j u) (hdenom_pos u).le)
      · have h0 : dU j u = 0 := le_antisymm (not_lt.mp hpos) (hdU_nonneg j u)
        simp [h0]
    have hex_lt : ∃ j ∈ s,
        (dU j u / denom u) * fderiv ℝ f (η.1 u) (v j) < (dU j u / denom u) * (-2 * δ) := by
      have hu_cov := hs hu
      simp only [Set.mem_iUnion] at hu_cov
      obtain ⟨j, hj_mem, huj⟩ := hu_cov
      have hpos : 0 < dU j u := (hdU_pos_iff j u).mpr huj
      exact ⟨j, hj_mem,
        mul_lt_mul_of_pos_left (hU_lt j u huj) (div_pos hpos (hdenom_pos u))⟩
    calc
      fderiv ℝ f (η.1 u) (w u)
        = ∑ j ∈ s, (dU j u / denom u) * fderiv ℝ f (η.1 u) (v j) := by
            simp only [w, map_sum, map_smul, smul_eq_mul]
      _ < ∑ j ∈ s, (dU j u / denom u) * (-2 * δ) :=
            Finset.sum_lt_sum hterm_le hex_lt
      _ = (∑ j ∈ s, dU j u / denom u) * (-2 * δ) := (Finset.sum_mul _ _ _).symm
      _ = -2 * δ := by rw [hsum_wt, one_mul]
  let D : I × ℝ → ℝ := fun p => fderiv ℝ f (η.1 p.1 + p.2 • w p.1) (w p.1)
  have hD_cont : Continuous D := by
    have harg : Continuous (fun p : I × ℝ => η.1 p.1 + p.2 • w p.1) :=
      (η.1.continuous.comp continuous_fst).add
        (continuous_snd.smul (hw_cont.comp continuous_fst))
    exact (hf'_cont.comp harg).clm_apply (hw_cont.comp continuous_fst)
  have hnbhd_K : ∀ u ∈ K, ∃ V : Set I, ∃ h₀ > 0, IsOpen V ∧ u ∈ V ∧
      ∀ t ∈ V, ∀ r : ℝ, |r| < h₀ → D (t, r) < -3 / 2 * δ := by
    intro u hu
    have hlt0 : D (u, 0) < -3 / 2 * δ := by
      have := hw_deriv_K u hu
      dsimp only [D]; simp only [zero_smul, add_zero]; linarith
    have hopen_D : IsOpen {p : I × ℝ | D p < -3 / 2 * δ} :=
      isOpen_lt hD_cont continuous_const
    obtain ⟨V, W', hV_open, hW'_open, huV, h0W', hsub⟩ :=
      isOpen_prod_iff.mp hopen_D u 0 hlt0
    obtain ⟨h₀, hh₀_pos, hball⟩ := Metric.isOpen_iff.mp hW'_open 0 h0W'
    refine ⟨V, h₀, hh₀_pos, hV_open, huV, fun t ht r hr => hsub ⟨ht, hball ?_⟩⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hr
  have hnbhd_all : ∀ u : I, ∃ V : Set I, ∃ h₀ > 0, IsOpen V ∧ (u ∈ K → u ∈ V) ∧
      ∀ t ∈ V, ∀ r : ℝ, |r| < h₀ → D (t, r) < -3 / 2 * δ := by
    intro u
    by_cases hu : u ∈ K
    · obtain ⟨V, h₀, hh₀, hVo, huV, hspec⟩ := hnbhd_K u hu
      exact ⟨V, h₀, hh₀, hVo, fun _ => huV, hspec⟩
    · exact ⟨∅, 1, zero_lt_one, isOpen_empty, fun h => absurd h hu, fun _ ht => False.elim ht⟩
  choose V hV hV_pos hV_open hu_mem_V hV_lt using hnbhd_all
  obtain ⟨sV, hsV⟩ := hK_comp.elim_finite_subcover V hV_open (fun u hu =>
    Set.mem_iUnion.mpr ⟨u, hu_mem_V u hu⟩)
  have hsV_ne : sV.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := hsV hK_ne.some_mem
    simp [hempty] at h0
  let Vtot : Set I := ⋃ u ∈ sV, V u
  have hVtot_open : IsOpen Vtot := isOpen_biUnion fun u _ => hV_open u
  let h₁ : ℝ := sV.inf' hsV_ne hV
  have hh₁_pos : 0 < h₁ := (Finset.lt_inf'_iff hsV_ne).mpr fun u _ => hV_pos u
  have hVtot_D : ∀ t ∈ Vtot, ∀ r : ℝ, |r| < h₁ → D (t, r) < -3 / 2 * δ := by
    intro t ht r hr
    simp only [Vtot, Set.mem_iUnion] at ht
    obtain ⟨u, hu_mem, htu⟩ := ht
    exact hV_lt u t htu r (lt_of_lt_of_le hr (Finset.inf'_le hV hu_mem))
  have hchoose_h : ∃ h > 0, h < h₁ ∧ ∀ t ∈ Vtotᶜ, f (η.1 t + h • w t) ≤ M - 3 / 2 * δ * h := by
    by_cases hcompl : Vtotᶜ.Nonempty
    · have hcompl_comp : IsCompact Vtotᶜ :=
        isCompact_univ.of_isClosed_subset hVtot_open.isClosed_compl (Set.subset_univ _)
      obtain ⟨t₁, ht₁_mem, ht₁_max⟩ :=
        hcompl_comp.exists_isMaxOn hcompl (hf_cont.comp η.1.continuous).continuousOn
      have ht₁_lt : f (η.1 t₁) < M := by
        have hle := le_ciSup (bddAbove_comp_path hf_cont η.1) t₁
        have hne : f (η.1 t₁) ≠ M := fun heq => ht₁_mem (hsV heq)
        exact lt_of_le_of_ne hle hne
      let gap : ℝ := M - f (η.1 t₁)
      have hgap_pos : 0 < gap := by dsimp [gap]; linarith
      let G : I × ℝ → ℝ := fun p => f (η.1 p.1 + p.2 • w p.1) - f (η.1 p.1)
      have hG_cont : Continuous G :=
        (hf_cont.comp ((η.1.continuous.comp continuous_fst).add
          (continuous_snd.smul (hw_cont.comp continuous_fst)))).sub
          (hf_cont.comp (η.1.continuous.comp continuous_fst))
      have hG_nbhd : ∀ u : I, ∃ W : Set I, ∃ r₀ > 0, IsOpen W ∧ u ∈ W ∧
          ∀ t ∈ W, ∀ r : ℝ, |r| < r₀ → |G (t, r)| < gap / 2 := by
        intro u
        have h0 : |G (u, 0)| < gap / 2 := by simpa [G] using half_pos hgap_pos
        have hopen_G : IsOpen {p : I × ℝ | |G p| < gap / 2} :=
          isOpen_lt hG_cont.abs continuous_const
        obtain ⟨W, W', hWo, hW'o, huW, h0W', hsub⟩ := isOpen_prod_iff.mp hopen_G u 0 h0
        obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hW'o 0 h0W'
        exact ⟨W, r₀, hr₀, hWo, huW, fun t ht r hr => hsub ⟨ht, hball (by
          simpa [Metric.mem_ball, Real.dist_eq] using hr)⟩⟩
      choose W rW hrW_pos hW_open hu_mem_W hW_lt using hG_nbhd
      obtain ⟨sW, hsW⟩ := isCompact_univ.elim_finite_subcover W hW_open (fun u _ =>
        Set.mem_iUnion.mpr ⟨u, hu_mem_W u⟩)
      have hsW_ne : sW.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 := hsW (Set.mem_univ (0 : I))
        simp [hempty] at h0
      let h₂ : ℝ := sW.inf' hsW_ne rW
      have hh₂_pos : 0 < h₂ := (Finset.lt_inf'_iff hsW_ne).mpr fun u _ => hrW_pos u
      let h : ℝ := min (h₁ / 2) (min (h₂ / 2) (gap / (3 * δ)))
      have hh_pos : 0 < h :=
        lt_min (half_pos hh₁_pos) (lt_min (half_pos hh₂_pos) (div_pos hgap_pos (by positivity)))
      refine ⟨h, hh_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₁_pos), fun t ht => ?_⟩
      have ht_cov := hsW (Set.mem_univ t)
      simp only [Set.mem_iUnion] at ht_cov
      obtain ⟨u, hu_mem, htu⟩ := ht_cov
      have hh_lt_rW : |h| < rW u := by
        rw [abs_of_pos hh_pos]
        have hle1 : h ≤ h₂ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hle2 : h₂ ≤ rW u := Finset.inf'_le rW hu_mem
        linarith
      have hGt : |f (η.1 t + h • w t) - f (η.1 t)| < gap / 2 := hW_lt u t htu h hh_lt_rW
      have hft_le : f (η.1 t) ≤ f (η.1 t₁) := ht₁_max ht
      have hh_gap : 3 / 2 * δ * h ≤ gap / 2 := by
        have hle : h ≤ gap / (3 * δ) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 3 / 2 * δ by positivity)
        have hsimp : 3 / 2 * δ * (gap / (3 * δ)) = gap / 2 := by field_simp
        linarith
      linarith [(abs_lt.mp hGt).2]
    · rw [Set.not_nonempty_iff_eq_empty] at hcompl
      exact ⟨h₁ / 2, half_pos hh₁_pos, half_lt_self hh₁_pos, fun t ht => by
        rw [hcompl] at ht; exact False.elim ht⟩
  obtain ⟨h, hh_pos, hh_lt, hcompl_bound⟩ := hchoose_h
  let γh_fun : C(I, E) :=
    ⟨fun t => η.1 t + h • w t, η.1.continuous.add (continuous_const.smul hw_cont)⟩
  let γh : PathSpace a b := ⟨γh_fun, by simp [γh_fun, hw0, η.2.1], by simp [γh_fun, hw1, η.2.2]⟩
  have hdist_γh : dist η γh ≤ h := by
    change dist η.1 γh.1 ≤ h
    rw [ContinuousMap.dist_le hh_pos.le]
    intro t
    rw [dist_eq_norm]
    have hsub : η.1 t - γh.1 t = -(h • w t) := by simp [γh, γh_fun]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
    calc
      h * ‖w t‖ ≤ h * 1 := mul_le_mul_of_nonneg_left (hw_norm t) hh_pos.le
      _ = h := mul_one h
  have hall_bound : ∀ t : I, f (γh.1 t) ≤ M - 3 / 2 * δ * h := by
    intro t
    by_cases ht : t ∈ Vtot
    · let φ : ℝ → ℝ := fun r => f (η.1 t + r • w t)
      have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (D (t, r)) r := fun r => by
        have hlin : HasDerivAt (fun s : ℝ => η.1 t + s • w t) (w t) r := by
          simpa using ((hasDerivAt_id r).smul_const (w t)).const_add (η.1 t)
        exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hlin
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun r => D (t, r)) hh_pos
        (fun r _ => (hφ_deriv r).continuousAt.continuousWithinAt)
        (fun r _ => hφ_deriv r)
      have hDc : D (t, c) < -3 / 2 * δ := by
        apply hVtot_D t ht c
        rw [abs_of_pos hc.1]
        exact lt_trans hc.2 hh_lt
      have hdiff : φ h - φ 0 = D (t, c) * h := by
        rw [hslope, sub_zero, div_mul_cancel₀ _ hh_pos.ne']
      have hφ0 : φ 0 ≤ M := by
        simpa [φ] using le_ciSup (bddAbove_comp_path hf_cont η.1) t
      have hφh : φ h = f (γh.1 t) := rfl
      nlinarith
    · exact hcompl_bound t ht
  have hsup_le : (⨆ t : I, f (γh.1 t)) ≤ M - 3 / 2 * δ * h := ciSup_le hall_bound
  have hek := hekeland γh
  nlinarith

@[expose] public section

/-- **Mountain Pass Theorem (Ambrosetti–Rabinowitz 1973).** A `C¹` functional on a real Banach
space satisfying the Palais–Smale condition with mountain range geometry has a critical point at
the minimax level `c ≥ ε > 0`. -/
public theorem mountain_pass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (hps : ∀ u : ℕ → E, (∃ M : ℝ, ∀ k, |f (u k)| ≤ M) →
      Tendsto (fun k => fderiv ℝ f (u k)) atTop (nhds 0) →
      ∃ (x : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds x))
    {a b : E} {ε r : ℝ}
    (hfa : f a = 0) (hε : 0 < ε) (hr : 0 < r)
    (hsphere : ∀ y ∈ Metric.sphere a r, ε ≤ f y) (hb_far : r < ‖b - a‖) (hfb : f b ≤ 0) :
    ∃ x : E, fderiv ℝ f x = 0 ∧
      f x = (⨅ γ : Path a b, ⨆ t : I, f (γ t)) ∧
      ε ≤ (⨅ γ : Path a b, ⨆ t : I, f (γ t)) := by
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  let c : ℝ := ⨅ γ : Path a b, ⨆ t : I, f (γ t)
  have hpath_ne : Nonempty (Path a b) :=
    ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b,
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)⟩,
      by simp, by simp⟩⟩
  have hpath_ge : ∀ γ : Path a b, ε ≤ ⨆ t : I, f (γ t) :=
    pathSup_ge_of_mountainRange hf_cont hr hsphere hb_far
  have hc_ge : ε ≤ c := le_ciInf hpath_ge
  have hbdd : BddBelow (Set.range fun γ : Path a b => ⨆ t : I, f (γ t)) :=
    ⟨ε, by rintro _ ⟨γ, rfl⟩; exact hpath_ge γ⟩
  have hcomp_ps : CompleteSpace (PathSpace a b) :=
    (isClosed_pathSpace a b).completeSpace_coe
  have hps_ge : ∀ γ : PathSpace a b, ε ≤ ⨆ t : I, f (γ.1 t) := fun γ =>
    hpath_ge ⟨γ.1, γ.2.1, γ.2.2⟩
  have hekeland_seq : ∀ n : ℕ, ∃ x : E,
      c ≤ f x ∧ f x < c + 1 / ((n : ℝ) + 1) ∧ ‖fderiv ℝ f x‖ ≤ 2 / ((n : ℝ) + 1) := by
    intro n
    have hδ_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨γ₀, hγ₀⟩ := exists_lt_of_ciInf_lt (show c < c + 1 / ((n : ℝ) + 1) by linarith)
    let γ₀' : PathSpace a b := ⟨γ₀.toContinuousMap, γ₀.source, γ₀.target⟩
    obtain ⟨η, hη_le, hη_ek⟩ := ekeland_variational_principle (X := PathSpace a b)
      (Φ := fun γ => ⨆ t : I, f (γ.1 t))
      (continuous_pathSup hf_cont a b) hps_ge γ₀' hδ_pos
    have hη_ge_c : c ≤ ⨆ t : I, f (η.1 t) :=
      ciInf_le hbdd ⟨η.1, η.2.1, η.2.2⟩
    have hγ₀' : (⨆ t : I, f (γ₀'.1 t)) < c + 1 / ((n : ℝ) + 1) := hγ₀
    obtain ⟨t, ht_eq, ht_norm⟩ := exists_near_critical_on_ekeland_path hf hfa hε hfb η
      (le_trans hc_ge hη_ge_c) hδ_pos hη_ek
    refine ⟨η.1 t, by linarith, by linarith, ?_⟩
    rwa [mul_one_div] at ht_norm
  choose u hu_ge hu_lt hu_deriv using hekeland_seq
  have hu_bdd : ∃ M : ℝ, ∀ k : ℕ, |f (u k)| ≤ M := by
    refine ⟨|c| + 1, fun k => ?_⟩
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le c, hu_ge k]
    · linarith [le_abs_self c, hu_lt k]
  have hu_deriv_tendsto : Tendsto (fun k => fderiv ℝ f (u k)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_zero_right]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt : 2 / ((k : ℝ) + 1) < η := by
      rw [div_lt_iff₀ hk_pos]
      have h1 : 2 / η < (k : ℝ) + 1 := by
        have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact (div_lt_iff₀ hη).mp h1 |>.trans_eq (mul_comm _ _)
    exact lt_of_le_of_lt (hu_deriv k) hlt
  obtain ⟨x, φ, hφ_mono, hx_tendsto⟩ := hps u hu_bdd hu_deriv_tendsto
  have hfx_tendsto : Tendsto (fun k => f (u (φ k))) atTop (nhds (f x)) :=
    hf_cont.continuousAt.tendsto.comp hx_tendsto
  have hfc_tendsto : Tendsto (fun k => f (u (φ k))) atTop (nhds c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => hu_ge (φ k)) (fun k => (hu_lt (φ k)).le)
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hφ_ge : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hlt : 1 / η < (φ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ hη).mp hlt |>.trans_eq (mul_comm _ _)
    simpa using tendsto_const_nhds.add hinv
  have hfx_eq : f x = c := tendsto_nhds_unique hfx_tendsto hfc_tendsto
  have hf'x_eq : fderiv ℝ f x = 0 :=
    tendsto_nhds_unique (hf'_cont.continuousAt.tendsto.comp hx_tendsto)
      (hu_deriv_tendsto.comp hφ_mono.tendsto_atTop)
  exact ⟨x, hf'x_eq, hfx_eq, hc_ge⟩

end

end MathlibExt.Analysis.MountainPass
