/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ThinCapDefs3D
public import MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

/-!
# Transfer and cover for the thin-cap route (`BR-13`, piece `A7`)

PARTIAL. Proved so far:

* `a7_measurable : A7MeasurableStatement`: the step of `lensCapInjectivity_of_coercivity` (#1541)
  for a bounded measurable `F` supported in the cap: coercivity plus vanishing cone-chord integrals
  give `F = 0` a.e. on `{capDepth > 0}`.

Not yet done: `a7`. Plan (notes kept here, on the branch):

1. Extend the collar bounds of `G` a little past `S_R`: from `SmoothMetric G` and the convexity
   condition, some `R' > R` with `CollarMetricBounds G _ r₀ R'` and `3/(2c₀') M' R' < 1`
   (radial projection plus `DerivLipschitz`, `MetricDerivLipschitz3D`). Then near `p ∈ S_R` the
   pulled-back chords are still shell geodesics, convex in `|·|²`, and unique.
2. At `p ∈ S_r`: chart `e`, metric `g` from `A5ChartStatement`; `d = 1`; `η₀` from `A6Statement`;
   `η` small so that the cap lies in `O = target ∩ e⁻¹'(ball p ε)`, `ball p ε ⊆ {r₀ < |·| < R'}`.
3. `F = 1_cap · 1_{|e⁻¹ y| < r} · f ∘ e⁻¹` (strict cut-off; `f` is never read outside the shell).
4. Chords: by `capDepth_ge` and the cone condition the depth is positive along the whole `g`-chord
   `γ`, so `{|γ| ≤ ρ}` is an interval inside the cap. On a slightly larger interval `J` with
   `γ(J) ⊆ O`, `ζ = e⁻¹ ∘ γ` is a `G`-shell geodesic (`A5GeodesicStatement`). At the minimum `t*`
   of `|ζ|` (if `< r`), `⟪ζ, ζ'⟫ = 0`, so `exists_shell_chord_of_cone` gives a `G`-chord `ξ`, and
   `ShellGeodesicOn.unique` gives `ξ = ζ(t* + ·)` on the overlap. Convexity past the minimum shows
   that `{|ζ| < r}` and `{|ξ| < r}` correspond, so `∫ F ∘ γ = ∫ f ∘ ξ = 0` (`{|ξ| = r}` has at most
   two points).
5. `A7MeasurableStatement` then gives `F = 0` a.e. on `{capDepth > 0}`; continuity of `f` on the
   open set `e⁻¹(U ∩ {|e⁻¹| < r})` and a limit `s • z → z` give `f = 0` near `p`, which is
   `IsLocalVanishingStep`; `outer_shell_vanishing_of_continuousOn_3D` finishes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

/-- **`A7`, first step.** For a bounded measurable `F` supported in the cap, coercivity on the cap
and vanishing integrals over the cone chords give `F = 0` a.e. above the lower face. This is the
middle of `lensCapInjectivity_of_coercivity` (#1541), which needs no continuity of `F`. -/
theorem a7_measurable : A7MeasurableStatement := by
  intro g ρ x₁ c₀ C M K d η hgm hd0 hd1 hη0 hη hco F hF hI
  obtain ⟨hFme, ⟨m₀, hm₀⟩, hF0⟩ := hF
  have hc₀ := hgm.c₀_pos
  have hC := hgm.C_pos
  have hM := hgm.M_nonneg
  have hρ := hgm.ρ_pos
  have hx := hgm.norm_x₁
  have hg := hgm.bounds
  have hd : 0 ≤ d := hd0.le
  have hrR : ρ ≤ 2 * ρ := by linarith
  have hconv : 3 / (2 * c₀) * M * ((1 + d) * (2 * ρ)) < 1 := by
    have h1 : (1 + d) * (2 * ρ) ≤ 4 * ρ := by nlinarith
    have h2 : 0 ≤ 3 / (2 * c₀) * M := by positivity
    calc 3 / (2 * c₀) * M * ((1 + d) * (2 * ρ)) ≤ 3 / (2 * c₀) * M * (4 * ρ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ < 1 := hgm.convex
  obtain ⟨S, B, h₀, c, k, W, hh₀, hc, hW, hWs, hco⟩ := hco
  have hind : (lensCap x₁ d ρ η).indicator F = F := by
    funext z
    by_cases hz : z ∈ lensCap x₁ d ρ η
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hF0 z hz]
  have hFm : ∀ z, |F z| ≤ max m₀ 0 := fun z => (hm₀ z).trans (le_max_left _ _)
  have hFm' : ∀ z, |(lensCap x₁ d ρ η).indicator F z| ≤ max m₀ 0 := by rw [hind]; exact hFm
  have hI' : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b →
      ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b →
      ‖γ a‖ = 2 * ρ → ‖γ b‖ = 2 * ρ → s ∈ Icc a b → γ s ∈ lensCap x₁ d ρ η →
      InCapCone x₁ d ρ η (convexConst c₀ C M ((1 + d) * (2 * ρ))) (γ s) (γ' s) →
      ∫ t in a..b, (lensCap x₁ d ρ η).indicator F (γ t) = 0 := by
    rw [hind]; exact hI
  have hFi : Integrable F := by
    refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (C := max m₀ 0)
        (isCompact_closedBall (0 : E3) ρ).measure_lt_top.ne)).mono'
      hFme.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ lensCap x₁ d ρ η
    · rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) ρ by simpa using hz.1)]
      exact hFm z
    · rw [hF0 z hz, norm_zero]
      exact indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hbd := fun h (hh : h ∈ Ioo 0 h₀) =>
    abs_capForm_le (f := F) hc₀ hC hM hd hx hrR hconv hg hh.1 hW (hWs h hh) hFm' hI'
  rw [hind] at hbd
  set Q := ∫ z, (Metric.closedBall (0 : E3) ρ).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * (2 * ρ))) * max m₀ 0 *
          (B * (max m₀ 0 * (2 * ((1 + d) * (2 * ρ) /
            √(convexConst c₀ C M ((1 + d) * (2 * ρ)))))) *
            ((volume : Measure E3).toSphere.real univ))) z
  set U : Set E3 := {z | 0 < capDepth x₁ d ρ η z}
  have hUo : IsOpen U := isOpen_lt continuous_const contDiff_capDepth.continuous
  have htest : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ z, ψ z • F z = 0 := by
    intro ψ hψ hψs hψU
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ z ∈ tsupport ψ, δ ≤ capDepth x₁ d ρ η z := by
      rcases (tsupport ψ).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨z, hz, hz'⟩ := hψs.isCompact.exists_isMinOn h
          contDiff_capDepth.continuous.continuousOn
        exact ⟨_, hψU hz, fun y hy => hz' hy⟩
    have h1 := nonpos_of_forall_le_exp (X := (∫ z, ψ z • F z) ^ 2) (Q := Q)
      (A₁ := (∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2))
      (A₂ := 2 * (∫ z, (ψ z * ‖z + d • x₁‖) ^ 2)) k hc hδ hh₀ fun h hh => by
        have h2 := hco h hh F hFme ⟨_, hFm⟩ hF0
          (fun z => Real.exp (-capDepth x₁ d ρ η z / h) * ψ z)
          ((contDiff_capDepth.neg.div_const h).exp.mul hψ) (hψs.mul_left)
        have h3 : ∀ z, Real.exp (capDepth x₁ d ρ η z / h) * F z *
            (Real.exp (-capDepth x₁ d ρ η z / h) * ψ z) = ψ z • F z := fun z => by
          have : Real.exp (capDepth x₁ d ρ η z / h) * Real.exp (-capDepth x₁ d ρ η z / h) = 1 := by
            rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
          rw [smul_eq_mul]; linear_combination (F z * ψ z) * this
        simp only [h3] at h2
        have hN := sobolev_damped_le hψ hψs hh.1 hδ'
        refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd h hh)) ?_).trans
          (mul_le_mul_of_nonneg_right hN ?_))
        · exact add_nonneg (integral_nonneg fun _ => by positivity)
            (integral_nonneg fun _ => by positivity)
        · exact (abs_nonneg _).trans (hbd h hh)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  have hae := hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := F) (μ := volume)
    (hFi.locallyIntegrable.locallyIntegrableOn U) htest
  exact hae

/-! ## Functions above parabolas

Along a shell geodesic, `ψ = |γ|²/2` satisfies `ψ s + ψ' s (t - s) + κ/2 (t - s)² ≤ ψ t`
(`capDepth_ge` with `x₀ = 0`, `d = 0`). Three consequences. -/

section Parabola

variable {ψ ψ' : ℝ → ℝ} {κ a b : ℝ}

/-- Past a critical point, `ψ` is nondecreasing. -/
lemma le_of_above_parabola (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ψ s + ψ' s * (t - s) + κ / 2 * (t - s) ^ 2 ≤ ψ t)
    {s₀ s t : ℝ} (hs₀ : s₀ ∈ Icc a b) (h0 : ψ' s₀ = 0) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h1 : s₀ ≤ s) (h2 : s ≤ t) : ψ s ≤ ψ t := by
  have q1 := hQ s hs s₀ hs₀
  have q2 := hQ s₀ hs₀ s hs
  have q3 := hQ s hs t ht
  rw [h0, zero_mul, add_zero] at q2
  have hd : 0 ≤ ψ' s := by
    rcases h1.lt_or_eq with h1 | h1
    · have : κ * (s - s₀) ^ 2 ≤ ψ' s * (s - s₀) := by nlinarith
      have hp : 0 < s - s₀ := by linarith
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) hp
      nlinarith [sq_nonneg (s - s₀)]
    · subst h1; rw [h0]
  nlinarith [mul_nonneg hd (show 0 ≤ t - s by linarith), sq_nonneg (t - s)]

/-- Before a critical point, `ψ` is nonincreasing. -/
lemma le_of_above_parabola_left (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ψ s + ψ' s * (t - s) + κ / 2 * (t - s) ^ 2 ≤ ψ t)
    {s₀ s t : ℝ} (hs₀ : s₀ ∈ Icc a b) (h0 : ψ' s₀ = 0) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h1 : s ≤ s₀) (h2 : t ≤ s) : ψ s ≤ ψ t := by
  have q1 := hQ s hs s₀ hs₀
  have q2 := hQ s₀ hs₀ s hs
  have q3 := hQ s hs t ht
  rw [h0, zero_mul, add_zero] at q2
  have hd : ψ' s ≤ 0 := by
    rcases h1.lt_or_eq with h1 | h1
    · have : κ * (s - s₀) ^ 2 ≤ ψ' s * (s - s₀) := by nlinarith
      have hp : s - s₀ < 0 := by linarith
      by_contra hneg
      have := mul_neg_of_pos_of_neg (not_le.1 hneg) hp
      nlinarith [sq_nonneg (s - s₀)]
    · subst h1; rw [h0]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hd (show t - s ≤ 0 by linarith), sq_nonneg (t - s)]

/-- Between two times, `ψ` is at most the larger endpoint value. -/
lemma le_max_of_above_parabola (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ψ s + ψ' s * (t - s) + κ / 2 * (t - s) ^ 2 ≤ ψ t)
    {t₁ t₂ t : ℝ} (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) :
    ψ t ≤ max (ψ t₁) (ψ t₂) := by
  have ht : t ∈ Icc a b := ⟨h₁.1.trans h1, h2.trans h₂.2⟩
  have q1 := hQ t ht t₁ h₁
  have q2 := hQ t ht t₂ h₂
  have e1 : ψ t + ψ' t * (t₁ - t) ≤ ψ t₁ := by nlinarith [sq_nonneg (t₁ - t)]
  have e2 : ψ t + ψ' t * (t₂ - t) ≤ ψ t₂ := by nlinarith [sq_nonneg (t₂ - t)]
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · have : (t₂ - t₁) * ψ t ≤ (t₂ - t) * ψ t₁ + (t - t₁) * ψ t₂ := by nlinarith
      have hm1 := le_max_left (ψ t₁) (ψ t₂)
      have hm2 := le_max_right (ψ t₁) (ψ t₂)
      nlinarith
    · rw [h2]; exact le_max_right _ _
  · rw [← h1]; exact le_max_left _ _

/-- `ψ` takes no value three times. -/
lemma not_three_of_above_parabola (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ψ s + ψ' s * (t - s) + κ / 2 * (t - s) ^ 2 ≤ ψ t)
    {c t₁ t₂ t₃ : ℝ} (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (h₃ : t₃ ∈ Icc a b)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (e₁ : ψ t₁ = c) (e₂ : ψ t₂ = c) (e₃ : ψ t₃ = c) : False := by
  have q1 := hQ t₂ h₂ t₁ h₁
  have q3 := hQ t₂ h₂ t₃ h₃
  rw [e₁, e₂] at q1
  rw [e₂, e₃] at q3
  have p1 : 0 < (t₁ - t₂) ^ 2 := by have : t₁ - t₂ ≠ 0 := by linarith
                                    positivity
  have p3 : 0 < (t₃ - t₂) ^ 2 := by have : t₃ - t₂ ≠ 0 := by linarith
                                    positivity
  rcases le_or_gt (ψ' t₂) 0 with h | h
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h (show t₁ - t₂ ≤ 0 by linarith)]
  · nlinarith [mul_pos h (show 0 < t₃ - t₂ by linarith)]

/-- A level set of a continuous `ψ` above parabolas is null. -/
lemma volume_level_eq_zero (hκ : 0 < κ) (hc : ContinuousOn ψ (Icc a b))
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ψ s + ψ' s * (t - s) + κ / 2 * (t - s) ^ 2 ≤ ψ t)
    (c : ℝ) : volume {t ∈ Icc a b | ψ t = c} = 0 := by
  set S := {t ∈ Icc a b | ψ t = c}
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, measure_empty]
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun t ht => ht.1
  have hsub : S ⊆ {sInf S, sSup S} := by
    intro t ht
    have h1 : sInf S ≤ t := csInf_le hSc.bddBelow ht
    have h2 : t ≤ sSup S := le_csSup hSc.bddAbove ht
    have hi := hSc.sInf_mem hne
    have hs := hSc.sSup_mem hne
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (not_three_of_above_parabola hκ hQ hi.1 ht.1 hs.1 h1 h2 hi.2 ht.2 hs.2).elim
      · exact Or.inr h2
    · exact Or.inl h1.symm
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero _)

end Parabola

/-! ## Shell geodesics -/

section Shell

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R c₀ C M a b : ℝ}

/-- `‖γ‖²/2` lies above parabolas along a shell geodesic. -/
lemma ShellGeodesicOn.normSq_above (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ s‖ ^ 2 / 2 + inner ℝ (γ s) (γ' s) * (t - s) +
      convexConst c₀ C M R / 2 * (t - s) ^ 2 ≤ ‖γ t‖ ^ 2 / 2 := by
  intro s hs t ht
  have hc : 3 / (2 * c₀) * M * ((1 + 0) * R) < 1 := by rwa [add_zero, one_mul]
  have h1 := capDepth_ge (x₀ := 0) (r := 0) (η := 0) hc₀ hC hM le_rfl norm_zero hR hc hg h hs ht
  simp only [capDepth, smul_zero, add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul] at h1
  linarith

lemma ShellGeodesicOn.toGeodesicOn (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) :
    GeodesicOn g Dg γ γ' γ'' a b :=
  ⟨h.hasDeriv_γ, h.hasDeriv_γ', h.ode, h.unit⟩

lemma GeodesicOn.toShell (h : GeodesicOn g Dg γ γ' γ'' a b)
    (hin : ∀ t ∈ Icc a b, γ t ∈ outerShell3D r₀ R) : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b :=
  ⟨hin, h.hasDeriv_γ, h.hasDeriv_γ', h.ode, h.unit⟩

lemma ShellGeodesicOn.mono_radius {R' : ℝ} (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    (hRR : R ≤ R') : ShellGeodesicOn g Dg γ γ' γ'' r₀ R' a b :=
  ⟨fun t ht => ⟨(h.in_shell t ht).1, (h.in_shell t ht).2.trans hRR⟩, h.hasDeriv_γ, h.hasDeriv_γ',
    h.ode, h.unit⟩

/-- At an interior minimum of `‖γ‖`, the radial speed is zero. -/
lemma ShellGeodesicOn.inner_eq_zero_of_min (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    {t : ℝ} (ht : t ∈ Ioo a b) (hmin : ∀ u ∈ Icc a b, ‖γ t‖ ≤ ‖γ u‖) :
    inner ℝ (γ t) (γ' t) = 0 := by
  have htc := Ioo_subset_Icc_self ht
  have hd : HasDerivAt (fun u => ‖γ u‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t :=
    ((h.hasDeriv_γ t htc).norm_sq).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hloc : IsLocalMin (fun u => ‖γ u‖ ^ 2) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin u hu) 2
  have := hloc.hasDerivAt_eq_zero hd
  linarith

end Shell

/-! ## The collar bounds of `G` extend a little past `S_R` -/

section Extend

variable {G : Form3D} {r₀ R c₀ C M K δ : ℝ}

/-- Radial projection to `S_R` keeps the direction: `(R/|x|) x` has norm `R`. -/
lemma norm_radial (hR : 0 ≤ R) {x : E3} (hx : x ≠ 0) : ‖(R / ‖x‖) • x‖ = R := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hR, abs_of_pos hn,
    div_mul_cancel₀ _ hn.ne']

/-- Points of the segment from `(R/|x|) x` to `x` have norm between `R` and `|x|`. -/
lemma norm_mem_segment_radial (hR : 0 < R) {x y : E3} (hRx : R ≤ ‖x‖)
    (hy : y ∈ segment ℝ ((R / ‖x‖) • x) x) : R ≤ ‖y‖ ∧ ‖y‖ ≤ ‖x‖ := by
  have hn : 0 < ‖x‖ := hR.trans_le hRx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have e : a • ((R / ‖x‖) • x) + b • x = (a * (R / ‖x‖) + b) • x := by
    rw [smul_smul, ← add_smul]
  have hc : 0 ≤ a * (R / ‖x‖) + b := by positivity
  rw [e, norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
  constructor <;> nlinarith

/-- The derivative bound past `S_R`, by `DerivLipschitz` from the radial projection. -/
lemma derivBd_ext (hR : 0 < R) (hr₀R : r₀ ≤ R) (hK0 : 0 ≤ K) (hδ : 0 ≤ δ)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hK : DerivLipschitz (metricDeriv G) (R + δ) K) {x : E3} (hx : x ∈ outerShell3D r₀ (R + δ))
    (u v w : E3) : |metricDeriv G x u v w| ≤ (M + K * δ) * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hp : 0 ≤ ‖u‖ * ‖v‖ * ‖w‖ := by positivity
  by_cases hxR : ‖x‖ ≤ R
  · have h := hg.deriv_bd x ⟨hx.1, hxR⟩ u v w
    have : M * ‖u‖ * ‖v‖ * ‖w‖ ≤ (M + K * δ) * ‖u‖ * ‖v‖ * ‖w‖ := by
      have := mul_nonneg hK0 hδ
      nlinarith
    linarith
  · rw [not_le] at hxR
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxR; linarith
    set y := (R / ‖x‖) • x
    have hy : ‖y‖ = R := norm_radial hR.le hx0
    have hdist : ‖x - y‖ ≤ δ := by
      rw [← dist_eq_norm, dist_radialProj hx0, abs_of_pos (by linarith)]; linarith [hx.2]
    have h1 := hg.deriv_bd y ⟨hy ▸ hr₀R, hy.le⟩ u v w
    have h2 := hK y (by simpa [hy] using (by linarith : R ≤ R + δ))
      x (by simpa using hx.2) u v w
    have h3 : K * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖ ≤ K * δ * ‖u‖ * ‖v‖ * ‖w‖ := by
      have := mul_le_mul_of_nonneg_left hdist hK0
      nlinarith
    have h4 := abs_sub_abs_le_abs_sub (metricDeriv G x u v w) (metricDeriv G y u v w)
    nlinarith [abs_nonneg (metricDeriv G y u v w)]

/-- The metric moves by at most `(M + Kδ) δ |w|²` from the radial projection. -/
lemma metric_sub_ext (hG : SmoothMetric G) (hR : 0 < R) (hr₀R : r₀ ≤ R) (hK0 : 0 ≤ K)
    (hδ : 0 ≤ δ) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hK : DerivLipschitz (metricDeriv G) (R + δ) K) {x : E3} (hxR : R < ‖x‖)
    (hx : ‖x‖ ≤ R + δ) (w : E3) :
    |G x w w - G ((R / ‖x‖) • x) w w| ≤ (M + K * δ) * δ * ‖w‖ ^ 2 := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxR; linarith
  set y := (R / ‖x‖) • x
  have hdist : ‖x - y‖ ≤ δ := by
    rw [← dist_eq_norm, dist_radialProj hx0, abs_of_pos (by linarith)]; linarith
  have hM' : 0 ≤ M + K * δ := by
    have := hg.deriv_bd y ⟨(norm_radial hR.le hx0).symm ▸ hr₀R, (norm_radial hR.le hx0).le⟩ 0 0 0
    have h0 : 0 ≤ M := by
      have h5 := hg.deriv_bd y ⟨(norm_radial hR.le hx0).symm ▸ hr₀R, (norm_radial hR.le hx0).le⟩
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨e, he⟩ : ∃ e : E3, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
      have := h5 e e e
      rw [he] at this
      linarith [abs_nonneg (metricDeriv G y e e e)]
    positivity
  have hdiff : ∀ z ∈ segment ℝ y x,
      HasFDerivWithinAt (fun z => G z w w) (metricDeriv G z w w) (segment ℝ y x) z :=
    fun z _ => (hasFDerivAt_metric_apply
      ((hG.smooth.differentiable (by norm_num)) z) w w).hasFDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ y x, ‖metricDeriv G z w w‖ ≤ (M + K * δ) * ‖w‖ ^ 2 := by
    intro z hz
    obtain ⟨h1, h2⟩ := norm_mem_segment_radial hR hxR.le hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [Real.norm_eq_abs]
    have := derivBd_ext hR hr₀R hK0 hδ hg hK ⟨hr₀R.trans h1, h2.trans hx⟩ w w u
    calc _ ≤ _ := this
      _ = (M + K * δ) * ‖w‖ ^ 2 * ‖u‖ := by ring
  have h := (convex_segment y x).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [← Real.norm_eq_abs]
  calc ‖G x w w - G y w w‖ ≤ (M + K * δ) * ‖w‖ ^ 2 * ‖x - y‖ := h
    _ ≤ (M + K * δ) * ‖w‖ ^ 2 * δ := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by ring

lemma derivLipschitz_mono {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r r' : ℝ} (hrr : r ≤ r')
    (hK : DerivLipschitz Dg r' K) : DerivLipschitz Dg r K := fun x hx y hy =>
  hK x (closedBall_subset_closedBall hrr hx) y (closedBall_subset_closedBall hrr hy)

/-- **The collar bounds extend past `S_R`.** For a `C³` metric with the collar bounds and the
convexity condition on `r₀ ≤ |x| ≤ R`, the same hold, with other constants, on `r₀ ≤ |x| ≤ R'` for
some `R' > R`. -/
theorem exists_collar_extend (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) :
    ∃ R' c₀' C' M' : ℝ, R < R' ∧ 0 < c₀' ∧ 0 < C' ∧ 0 ≤ M' ∧
      CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M' ∧ 3 / (2 * c₀') * M' * R' < 1 := by
  have hR : 0 < R := hr₀.trans hrR
  obtain ⟨K, hK0, hK⟩ :=
    MetricDerivLipschitz3D.exists_derivLipschitz_metricDeriv_of_contDiff_three hG.smooth (R + 1)
  set φ : ℝ → ℝ := fun δ => 3 / (2 * (c₀ - (M + K * δ) * δ)) * (M + K * δ) * (R + δ)
  set ψ : ℝ → ℝ := fun δ => c₀ - (M + K * δ) * δ
  have hψc : Continuous ψ := by fun_prop
  have hφc : ContinuousAt φ 0 := by
    have h0 : ψ 0 ≠ 0 := by simp only [ψ, mul_zero, sub_zero]; exact hc₀.ne'
    have : ContinuousAt (fun δ => 3 / (2 * ψ δ)) 0 :=
      continuousAt_const.div (continuousAt_const.mul hψc.continuousAt) (by simpa using h0)
    exact (this.mul (by fun_prop)).mul (by fun_prop)
  have hφ0 : φ 0 < 1 := by simpa [φ] using hconv
  have hψ0 : 0 < ψ 0 := by simpa [ψ] using hc₀
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
    ((hφc.eventually (gt_mem_nhds hφ0)).and (hψc.continuousAt.eventually (lt_mem_nhds hψ0)))
  set δ := min (ε / 2) 1 with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨hφδ, hψδ⟩ := hεP (show dist δ 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [min_le_left (ε / 2) 1])
  have hK' : DerivLipschitz (metricDeriv G) (R + δ) K := derivLipschitz_mono (by linarith) hK
  have hMK : 0 ≤ (M + K * δ) * δ := by positivity
  refine ⟨R + δ, ψ δ, C + (M + K * δ) * δ, M + K * δ, by linarith, hψδ, by positivity,
    by positivity, ?_, hφδ⟩
  have hdiff := hG.smooth.differentiable (by norm_num)
  refine ⟨fun x _ u w => hG.symm x u w, hG.smooth.continuous.continuousOn,
    fun x _ a b => (hasFDerivAt_metric_apply (hdiff x) a b).hasFDerivWithinAt, ?_, ?_,
    fun x hx u v w => derivBd_ext hR hrR.le hK0 hδ0.le hg hK' hx u v w⟩
  · intro x hx w
    have hw := sq_nonneg ‖w‖
    by_cases hxR : ‖x‖ ≤ R
    · have := hg.lower x ⟨hx.1, hxR⟩ w
      have : (M + K * δ) * δ * ‖w‖ ^ 2 ≥ 0 := by positivity
      simp only [ψ]; nlinarith
    · rw [not_le] at hxR
      have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxR; linarith
      have h1 := metric_sub_ext hG hR hrR.le hK0 hδ0.le hg hK' hxR hx.2 w
      have hy := norm_radial hR.le hx0
      have h2 := hg.lower ((R / ‖x‖) • x) ⟨by rw [hy]; exact hrR.le, by rw [hy]⟩ w
      simp only [ψ]
      have := (abs_le.1 h1).1
      nlinarith
  · intro x hx w
    by_cases hxR : ‖x‖ ≤ R
    · have := hg.upper x ⟨hx.1, hxR⟩ w
      have : (M + K * δ) * δ * ‖w‖ ^ 2 ≥ 0 := by positivity
      nlinarith
    · rw [not_le] at hxR
      have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxR; linarith
      have h1 := metric_sub_ext hG hR hrR.le hK0 hδ0.le hg hK' hxR hx.2 w
      have hy := norm_radial hR.le hx0
      have h2 := hg.upper ((R / ‖x‖) • x) ⟨by rw [hy]; exact hrR.le, by rw [hy]⟩ w
      have := (abs_le.1 h1).2
      nlinarith

end Extend

end MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
