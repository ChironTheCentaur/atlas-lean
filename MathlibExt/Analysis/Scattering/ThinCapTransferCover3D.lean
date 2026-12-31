/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D
public import MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

/-!
# Transfer and cover for the thin-cap route (`BR-13`, piece `A7`)

* `a7_measurable : A7MeasurableStatement`: the step of `lensCapInjectivity_of_coercivity` (#1541)
  for a bounded measurable `F` supported in the cap: coercivity plus vanishing cone-chord integrals
  give `F = 0` a.e. on `{capDepth > 0}`.
* `a7 (h5 : A5ChartStatement) (h5g : A5GeodesicStatement) (h6 : A6Statement) : A7Statement`:
  injectivity of the shell X-ray transform on continuous functions, for a `C³` metric with the
  collar bounds and convex spheres, FROM the chart (`A5`) and the thin-cap coercivity (`A6`),
  which enter as hypotheses.

Route.

1. `exists_collar_extend`: the collar bounds of `G` hold a little past `S_R`, on `r₀ ≤ |z| ≤ R'`
   (radial projection plus `DerivLipschitz` from `MetricDerivLipschitz3D`), with the convexity
   condition kept. So pulled-back chords near `S_R` are still shell geodesics, and unique.
2. At `p ∈ S_r`: chart `e` and metric `g` from `A5ChartStatement`, `d = 1`, `η₀` from
   `A6Statement`, and `η` so small that the cap lies in `target ∩ e⁻¹'{r₀ < |·| < R'}`.
3. `capF`: `F = 1_cap · 1_{|e⁻¹ y| < r} · f ∘ e⁻¹` (strict cut-off; `f` is never read outside the
   shell).
4. `chord_transfer_cases`: the depth is positive along a `g`-chord launched in the cone
   (`capDepth_ge`), so `{|γ| ≤ ρ}` is an interval inside the cap; on a slightly larger interval
   `ζ = e⁻¹ ∘ γ` is a `G`-shell geodesic (`A5GeodesicStatement`). At the minimum of `|ζ|`,
   `⟪ζ, ζ'⟫ = 0`, so `exists_shell_chord_of_cone` gives a `G`-chord `ξ`, equal to a shift of `ζ` on
   the overlap (`ShellGeodesicOn.unique` on the extended shell). Convexity of `|·|²` past the
   minimum shows that `{|ζ| < r}` and `{|ξ| < r}` correspond, so `∫ F ∘ γ = ∫ f ∘ ξ` (the level set
   `{|ξ| = r}` is null). Stated for one chord and one chart, for integrands in any real normed
   space.
5. `a7`: `a7_measurable` gives `F = 0` a.e. on `{capDepth > 0}`; continuity of `f` on an open set
   gives `f ∘ e⁻¹ = 0` there; openness of `e` maps `{|z| < r}` near `p` into it; a radial limit
   covers `|z| = r`. That is `IsLocalVanishingStep`, and `outer_shell_vanishing_of_continuousOn_3D`
   finishes.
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
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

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
lemma shell_normSq_above (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 ≤ R)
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

lemma shell_toGeodesicOn (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) :
    GeodesicOn g Dg γ γ' γ'' a b :=
  ⟨h.hasDeriv_γ, h.hasDeriv_γ', h.ode, h.unit⟩

lemma geodesicOn_toShell (h : GeodesicOn g Dg γ γ' γ'' a b)
    (hin : ∀ t ∈ Icc a b, γ t ∈ outerShell3D r₀ R) : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b :=
  ⟨hin, h.hasDeriv_γ, h.hasDeriv_γ', h.ode, h.unit⟩

lemma shell_mono_radius {R' : ℝ} (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    (hRR : R ≤ R') : ShellGeodesicOn g Dg γ γ' γ'' r₀ R' a b :=
  ⟨fun t ht => ⟨(h.in_shell t ht).1, (h.in_shell t ht).2.trans hRR⟩, h.hasDeriv_γ, h.hasDeriv_γ',
    h.ode, h.unit⟩

/-- At an interior minimum of `‖γ‖`, the radial speed is zero. -/
lemma shell_inner_eq_zero_of_min (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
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

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pulled-back function: `f ∘ e⁻¹` on the cap, cut off at `|e⁻¹ y| < r`. The values may lie in
any real normed space `E` (scalar or vector integrands). -/
noncomputable def capF (e : OpenPartialHomeomorph E3 E3) (r : ℝ) (f : E3 → E) (x₁ : E3)
    (ρ η : ℝ) : E3 → E :=
  (lensCap x₁ 1 ρ η).indicator fun y => if ‖e.symm y‖ < r then f (e.symm y) else 0

/-- Along a chord launched in the cone the depth stays positive. -/
lemma depth_pos_of_cone {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
    {x₀ : E3} {r₀ R r c₀ C M d η a b s : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    (hs : s ∈ Icc a b)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s)) :
    ∀ t ∈ Icc a b, 0 < capDepth x₀ d r η (γ t) := by
  intro t ht
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  have h1 := capDepth_ge (η := η) hc₀ hC hM hd hx hrR hconv hg h hs ht
  set κ := convexConst c₀ C M ((1 + d) * R)
  set D := capDepth x₀ d r η (γ s)
  set P := inner ℝ (γ s + d • x₀) (γ' s)
  have hcone' : P ^ 2 < 2 * κ * D := hcone
  have hD : 0 < D := by nlinarith [sq_nonneg P]
  have : 0 < D + P * (t - s) + κ / 2 * (t - s) ^ 2 := by
    nlinarith [sq_nonneg (κ * (t - s) + P), sq_nonneg P]
  linarith

/-- **Shift and cut-off.** If the times `t ∈ [a, b]` with `P t` are exactly the shifts `u + ts` of
the times `u ∈ [a', b']` with `Q u` (and these land in `(a, b]`), then the integral over `[a, b]`
of `Φ (t - ts)` cut to `P` is the integral over `[a', b']` of `Φ` cut to `Q`, and of any `Ψ`
equal to it almost everywhere. -/
private theorem integral_shift_cut {a b a' b' ts : ℝ} (hab : a ≤ b) (ha'b' : a' ≤ b')
    {P Q : ℝ → Prop}
    [DecidablePred P] [DecidablePred Q] (Φ Ψ : ℝ → E)
    (hfwd : ∀ t ∈ Icc a b, P t → t - ts ∈ Icc a' b' ∧ Q (t - ts))
    (hbwd : ∀ u ∈ Icc a' b', Q u → u + ts ∈ Ioc a b ∧ P (u + ts))
    (hΨ : ∀ᵐ u, u ∈ Ioc a' b' → Ψ u = if Q u then Φ u else 0) :
    ∫ t in a..b, (if P t then Φ (t - ts) else 0) = ∫ u in a'..b', Ψ u := by
  set Hc : ℝ → E := fun u => if Q u then Φ u else 0 with hHc
  set Kf : ℝ → E := (Icc a' b').indicator Hc with hKf
  have hpt : ∀ t ∈ Icc a b, (if P t then Φ (t - ts) else 0) = Kf (t - ts) := by
    intro t ht
    by_cases hP : P t
    · obtain ⟨hm, hq⟩ := hfwd t ht hP
      simp only [hP, ↓reduceIte, hKf, indicator_of_mem hm, hHc, hq]
    · simp only [hP, ↓reduceIte]
      by_cases hm : t - ts ∈ Icc a' b'
      · rw [hKf, indicator_of_mem hm]
        by_cases hq : Q (t - ts)
        · exfalso
          have := (hbwd _ hm hq).2
          rw [show t - ts + ts = t by ring] at this
          exact hP this
        · simp only [hHc, hq, ↓reduceIte]
      · rw [hKf, indicator_of_notMem hm]
  have step1 : ∫ t in a..b, (if P t then Φ (t - ts) else 0) = ∫ t in a..b, Kf (t - ts) :=
    intervalIntegral.integral_congr fun t ht => hpt t (by rwa [uIcc_of_le hab] at ht)
  rw [step1, intervalIntegral.integral_comp_sub_right (fun u => Kf u) ts,
    intervalIntegral.integral_of_le (by linarith)]
  have hKout : ∀ u ∉ Ioc (a - ts) (b - ts), Kf u = 0 := by
    intro u hu
    by_cases hm : u ∈ Icc a' b'
    · rw [hKf, indicator_of_mem hm]
      by_cases hq : Q u
      · exfalso
        have h1 := (hbwd u hm hq).1
        exact hu ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · simp only [hHc, hq, ↓reduceIte]
    · rw [hKf, indicator_of_notMem hm]
  have hBig1 : ∫ u in Ioc (a - ts) (b - ts), Kf u =
      ∫ u in Ioc (a - ts) (b - ts) ∪ Icc a' b', Kf u :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.union measurableSet_Icc)
      subset_union_left fun u hu => hKout u hu.2).symm
  have hBig2 : ∫ u in Ioc (a - ts) (b - ts) ∪ Icc a' b', Kf u = ∫ u in Icc a' b', Kf u :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.union measurableSet_Icc)
      subset_union_right fun u hu => by rw [hKf, indicator_of_notMem hu.2]
  have hKH : ∫ u in Icc a' b', Kf u = ∫ u in a'..b', Hc u := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := Hc) fun u hu => by
      rw [hKf, indicator_of_mem hu], integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ha'b']
  rw [hBig1, hBig2, hKH]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hΨ] with u hu hmem
  rw [uIoc_of_le ha'b'] at hmem
  exact (hu hmem).symm

/-- **The integral of `capF` along a chord matched to a `G`-chord.** If the cap times of `γ` with
`|e⁻¹ γ| < r` are exactly the shifts of the times where `|ξ| < r`, with `ξ (t - ts) = e⁻¹ (γ t)`,
then `∫ capF ∘ γ = ∫ f ∘ ξ` for `f` vanishing past `|z| = r` (the level set `{|ξ| = r}` is null
by the convexity of `|ξ|²`). -/
private theorem capF_integral_eq {G : Form3D} {r₀ R r c₀ C M ρ η a b a' b' ts : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → E} {γ γ' ξ ξ' ξ'' : ℝ → E3}
    (hab : a ≤ b) (hab' : a' ≤ b') (hκR : 0 < convexConst c₀ C M R)
    (hξ : ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a' b')
    (hQξ : ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ‖ξ s‖ ^ 2 / 2 + inner ℝ (ξ s) (ξ' s) * (t - s) +
      convexConst c₀ C M R / 2 * (t - s) ^ 2 ≤ ‖ξ t‖ ^ 2 / 2)
    (hf0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0)
    (hmatch : ∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
      t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t))
    (hback : ∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧
      (γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ (u + ts))‖ < r)) :
    ∫ t in a..b, capF e r f (e p) ρ η (γ t) = ∫ u in a'..b', f (ξ u) := by
  classical
  have hcongr : ∫ t in a..b, capF e r f (e p) ρ η (γ t) =
      ∫ t in a..b, (if γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r then
        f (ξ (t - ts)) else 0) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [capF]
    by_cases hc : γ t ∈ lensCap (e p) 1 ρ η
    · rw [indicator_of_mem hc]
      by_cases hr : ‖e.symm (γ t)‖ < r
      · simp only [hc, hr, and_self, ↓reduceIte, (hmatch t ht hc hr).2.1]
      · simp only [hc, hr, and_false, ↓reduceIte]
    · rw [indicator_of_notMem hc]
      simp only [hc, false_and, ↓reduceIte]
  rw [hcongr]
  have hξc : ContinuousOn ξ (Icc a' b') := fun u hu => (hξ.hasDeriv_γ u hu).continuousWithinAt
  have hnull := volume_level_eq_zero (ψ := fun u => ‖ξ u‖ ^ 2 / 2)
    (ψ' := fun u => inner ℝ (ξ u) (ξ' u)) hκR ((hξc.norm.pow 2).div_const 2) hQξ (r ^ 2 / 2)
  refine integral_shift_cut hab hab' (Q := fun u => ‖ξ u‖ < r) (fun u => f (ξ u))
    (fun u => f (ξ u)) (fun t ht hP => ?_) hback ?_
  · obtain ⟨h0, h1, -⟩ := hmatch t ht hP.1 hP.2
    exact ⟨h0, by rw [h1]; exact hP.2⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu hmem
    have hmem' : u ∈ Icc a' b' := Ioc_subset_Icc_self hmem
    split_ifs with hξr
    · rfl
    · have hne : ‖ξ u‖ ≠ r := fun h => hu ⟨hmem', by simp only [h]⟩
      exact hf0 _ (hξ.in_shell u hmem') (lt_of_le_of_ne (not_lt.1 hξr) hne.symm)

/-- **A window around the ball times.** If a continuous curve with `|γ|²/2` above a parabola
starts and ends outside the closed ball `B_ρ` and meets it, then there is a window `[j₁, j₂]` with
ends outside `B_ρ`, containing every time in `B_ρ`, on which the curve stays in any open set `W`
that holds the curve's points in `B_ρ`. -/
private theorem exists_chord_window {γ γ' : ℝ → E3} {a b ρ κ t₀ : ℝ} {W : Set E3} (hρ : 0 < ρ)
    (hγc : ContinuousOn γ (Icc a b)) (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ s‖ ^ 2 / 2 + inner ℝ (γ s) (γ' s) * (t - s) +
      κ / 2 * (t - s) ^ 2 ≤ ‖γ t‖ ^ 2 / 2)
    (hγa : ρ < ‖γ a‖) (hγb : ρ < ‖γ b‖) (hWo : IsOpen W)
    (hW : ∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ → γ t ∈ W) (ht₀ : t₀ ∈ Icc a b) (ht₀ρ : ‖γ t₀‖ ≤ ρ) :
    ∃ j₁ j₂, a ≤ j₁ ∧ j₁ < j₂ ∧ j₂ ≤ b ∧ t₀ ∈ Icc j₁ j₂ ∧ ρ < ‖γ j₁‖ ∧ ρ < ‖γ j₂‖ ∧
      (∀ t ∈ Icc j₁ j₂, γ t ∈ W) ∧ (∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ → t ∈ Icc j₁ j₂) := by
  set T := {t ∈ Icc a b | ‖γ t‖ ≤ ρ} with hTdef
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hγc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun t ht => ht.1
  have ht₀T : t₀ ∈ T := ⟨ht₀, ht₀ρ⟩
  have hTne : T.Nonempty := ⟨t₀, ht₀T⟩
  set t₁ := sInf T
  set t₂ := sSup T
  have ht₁ := hTc.sInf_mem hTne
  have ht₂ := hTc.sSup_mem hTne
  have hTsub : ∀ t ∈ T, t₁ ≤ t ∧ t ≤ t₂ := fun t ht =>
    ⟨csInf_le hTc.bddBelow ht, le_csSup hTc.bddAbove ht⟩
  have hTint : ∀ t, t₁ ≤ t → t ≤ t₂ → t ∈ T := fun t h1 h2 => by
    have hm := le_max_of_above_parabola hκ hQ ht₁.1 ht₂.1 h1 h2
    refine ⟨⟨ht₁.1.1.trans h1, h2.trans ht₂.1.2⟩, ?_⟩
    have e1 : ‖γ t₁‖ ^ 2 / 2 ≤ ρ ^ 2 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ht₁.2 2; linarith
    have e2 : ‖γ t₂‖ ^ 2 / 2 ≤ ρ ^ 2 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ht₂.2 2; linarith
    have : ‖γ t‖ ^ 2 ≤ ρ ^ 2 := by have := max_le e1 e2; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 this
  have hat₁ : a < t₁ := by
    refine lt_of_le_of_ne ht₁.1.1 fun h => ?_
    have h2 : ‖γ t₁‖ ≤ ρ := ht₁.2
    rw [← h] at h2; linarith
  have ht₂b : t₂ < b := by
    refine lt_of_le_of_ne ht₂.1.2 fun h => ?_
    have h2 : ‖γ t₂‖ ≤ ρ := ht₂.2
    rw [h] at h2; linarith
  have hwin : ∀ t ∈ T, ∃ τ > 0, ∀ u ∈ Icc a b, dist u t < τ → γ u ∈ W := fun t ht => by
    have hmem : W ∈ 𝓝 (γ t) := hWo.mem_nhds (hW t ht.1 ht.2)
    obtain ⟨τ, hτ, hτW⟩ := Metric.mem_nhdsWithin_iff.1 ((hγc t ht.1).preimage_mem_nhdsWithin hmem)
    exact ⟨τ, hτ, fun u hu hd => hτW ⟨hd, hu⟩⟩
  obtain ⟨τ₁, hτ₁, hW₁⟩ := hwin t₁ ht₁
  obtain ⟨τ₂, hτ₂, hW₂⟩ := hwin t₂ ht₂
  set j₁ := max a (t₁ - τ₁ / 2)
  set j₂ := min b (t₂ + τ₂ / 2)
  have hj₁ : j₁ < t₁ := max_lt hat₁ (by linarith)
  have hj₂ : t₂ < j₂ := lt_min ht₂b (by linarith)
  have haj₁ : a ≤ j₁ := le_max_left _ _
  have hj₂b : j₂ ≤ b := min_le_left _ _
  have ht₁₂ : t₁ ≤ t₂ := (hTsub t₀ ht₀T).1.trans (hTsub t₀ ht₀T).2
  have hJab : ∀ t ∈ Icc j₁ j₂, t ∈ Icc a b := fun t ht => ⟨haj₁.trans ht.1, ht.2.trans hj₂b⟩
  refine ⟨j₁, j₂, haj₁, by linarith, hj₂b,
    ⟨hj₁.le.trans (hTsub t₀ ht₀T).1, (hTsub t₀ ht₀T).2.trans hj₂.le⟩, ?_, ?_, ?_,
    fun t ht hρt => ⟨hj₁.le.trans (hTsub t ⟨ht, hρt⟩).1, (hTsub t ⟨ht, hρt⟩).2.trans hj₂.le⟩⟩
  · by_contra h
    linarith [(hTsub j₁ ⟨hJab j₁ (left_mem_Icc.2 (by linarith)), not_lt.1 h⟩).1]
  · by_contra h
    linarith [(hTsub j₂ ⟨hJab j₂ (right_mem_Icc.2 (by linarith)), not_lt.1 h⟩).2]
  · intro t ht
    rcases lt_or_ge t t₁ with h1 | h1
    · refine hW₁ t (hJab t ht) ?_
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : t₁ - τ₁ / 2 ≤ t := (le_max_right _ _).trans ht.1
      linarith
    rcases le_or_gt t t₂ with h2 | h2
    · have := hTint t h1 h2; exact hW t this.1 this.2
    · refine hW₂ t (hJab t ht) ?_
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : t ≤ t₂ + τ₂ / 2 := ht.2.trans (min_le_right _ _)
      linarith

/-- **The two chords see `|·| < r` at the same times.** If `ζ` on `[j₁, j₂]` (minimal at `ts`,
ends outside `B_r`) and `ξ` on `[a', b']` (ends on `S_R`, `R ≥ r`) have `|·|²/2` above parabolas
and agree after the shift by `ts` on the overlap, then `|ζ t| < r` puts `t - ts` in `[a', b']` and
`|ξ u| < r` puts `u + ts` in `[j₁, j₂]`. -/
private theorem chord_overlap_times {ζ ζ' ξ ξ' : ℝ → E3} {j₁ j₂ a' b' ts κ κ' r R : ℝ}
    (hκ' : 0 < κ') (hκR : 0 < κ)
    (hQζ : ∀ s ∈ Icc j₁ j₂, ∀ t ∈ Icc j₁ j₂, ‖ζ s‖ ^ 2 / 2 + inner ℝ (ζ s) (ζ' s) * (t - s) +
      κ' / 2 * (t - s) ^ 2 ≤ ‖ζ t‖ ^ 2 / 2)
    (hQξ : ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ‖ξ s‖ ^ 2 / 2 + inner ℝ (ξ s) (ξ' s) * (t - s) +
      κ / 2 * (t - s) ^ 2 ≤ ‖ξ t‖ ^ 2 / 2)
    (hts : ts ∈ Icc j₁ j₂) (htsI : ts ∈ Ioo j₁ j₂) (hts0 : inner ℝ (ζ ts) (ζ' ts) = 0)
    (hξin0 : (0 : ℝ) ∈ Icc a' b') (hξd0 : inner ℝ (ξ 0) (ξ' 0) = 0) (ha' : a' < 0) (hb' : 0 < b')
    (huniq : ∀ u ∈ Icc (max a' (j₁ - ts)) (min b' (j₂ - ts)), ξ u = ζ (u + ts))
    (hξa : ‖ξ a'‖ = R) (hξb : ‖ξ b'‖ = R) (hrR : r ≤ R) (hj₁r : r < ‖ζ j₁‖)
    (hj₂r : r < ‖ζ j₂‖) :
    (∀ t ∈ Icc j₁ j₂, ‖ζ t‖ < r → t - ts ∈ Icc a' b') ∧
      (∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Icc j₁ j₂) := by
  set L := max a' (j₁ - ts)
  set U := min b' (j₂ - ts)
  have hL0 : L ≤ 0 := max_le ha'.le (by linarith [htsI.1])
  have hU0 : 0 ≤ U := le_min hb'.le (by linarith [htsI.2])
  have hsqlt : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 / 2 ≤ y ^ 2 / 2 → x ≤ y := fun {x y} hy h => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  -- (i) where `|ζ| < r` on `J`, the time is in `ξ`'s interval
  have hi : ∀ t ∈ Icc j₁ j₂, ‖ζ t‖ < r → t - ts ∈ Icc a' b' := by
    intro t ht hζt
    refine ⟨?_, ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      have haU : a' ∈ Icc L U := ⟨max_le le_rfl (by linarith [ht.1]), ha'.le.trans hU0⟩
      have h1 := huniq a' haU
      have hmon := le_of_above_parabola_left hκ' hQζ hts hts0
        (show a' + ts ∈ Icc j₁ j₂ from ⟨by linarith [ht.1], by linarith [htsI.2]⟩) ht
        (by linarith) (by linarith)
      rw [← h1, hξa] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
    · by_contra hcon
      rw [not_le] at hcon
      have hbU : b' ∈ Icc L U := ⟨hL0.trans hb'.le, le_min le_rfl (by linarith [ht.2])⟩
      have h1 := huniq b' hbU
      have hmon := le_of_above_parabola hκ' hQζ hts hts0
        (show b' + ts ∈ Icc j₁ j₂ from ⟨by linarith [htsI.1], by linarith [ht.2]⟩) ht
        (by linarith) (by linarith)
      rw [← h1, hξb] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
  -- (ii) where `|ξ| < r`, the time is in `J`
  have hii : ∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Icc j₁ j₂ := by
    intro u hu hξu
    refine ⟨?_, ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      set v := j₁ - ts
      have hvU : v ∈ Icc L U := ⟨max_le (by linarith [hu.1]) le_rfl,
        (by linarith [htsI.1] : v ≤ 0).trans hU0⟩
      have hva : v ∈ Icc a' b' := ⟨by linarith [hu.1], by linarith [htsI.1]⟩
      have h1 := huniq v hvU
      have hmon := le_of_above_parabola_left hκR hQξ hξin0 hξd0 hva hu
        (by linarith [htsI.1]) (by linarith)
      rw [h1, show v + ts = j₁ by ring] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
    · by_contra hcon
      rw [not_le] at hcon
      set v := j₂ - ts
      have hvU : v ∈ Icc L U := ⟨hL0.trans (by linarith [htsI.2]),
        le_min (by linarith [hu.2]) le_rfl⟩
      have hvb : v ∈ Icc a' b' := ⟨by linarith [htsI.2], by linarith [hu.2]⟩
      have h1 := huniq v hvU
      have hmon := le_of_above_parabola hκR hQξ hξin0 hξd0 hvb hu (by linarith [htsI.2])
        (by linarith)
      rw [h1, show v + ts = j₂ by ring] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
  exact ⟨hi, hii⟩

/-- **Chord transfer, one chord and one chart, any integrand.** A `g`-chord `γ` of the chart
metric launched in the cap cone either sees `capF` with zero integral (it never meets the cap
where `|e⁻¹ γ| < r`), or there is a `G`-chord `ξ` of the shell `r₀ ≤ |z| ≤ R`, with both ends on
`S_R`, such that `e⁻¹ ∘ γ = ξ (· - ts)` with matching velocities at every time where `γ` is in the
cap with `|e⁻¹ γ| < r`, and `∫ capF ∘ γ = ∫ f ∘ ξ`. Conversely, every time of `ξ` where
`|ξ| < r` comes from such a cap time of `γ`. The values of `f` lie in any real normed space, so
vector integrands of position pass through unchanged. -/
theorem chord_transfer_cases_back (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → E}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hf0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    (∫ t in a..b, capF e r f (e p) ρ η (γ t) = 0) ∨
    ∃ (ξ ξ' ξ'' : ℝ → E3) (a' b' ts : ℝ), a' < b' ∧
      ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a' b' ∧ ‖ξ a'‖ = R ∧ ‖ξ b'‖ = R ∧
      (∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
        t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t)) ∧
      (∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧
        (γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ (u + ts))‖ < r)) ∧
      ∫ t in a..b, capF e r f (e p) ρ η (γ t) = ∫ u in a'..b', f (ξ u) := by
  have hρ := hgm.ρ_pos
  have hcg := hgm.c₀_pos
  have hCg := hgm.C_pos
  have hMg := hgm.M_nonneg
  have hgb := hgm.bounds
  have hconvg : 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) < 1 := by
    have := hgm.convex; ring_nf; ring_nf at this; linarith
  set W : Set E3 := e.target ∩ e.symm ⁻¹' {z | r₀ < ‖z‖ ∧ ‖z‖ < R'} with hWdef
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hcapW' : lensCap (e p) 1 ρ η ⊆ W := fun y hy =>
    ⟨(hcapW y hy).1, (hcapW y hy).2.1, (hcapW y hy).2.2⟩
  -- the depth is positive along the whole chord
  have hdep : ∀ t ∈ Icc a b, 0 < capDepth (e p) 1 ρ η (γ t) :=
    depth_pos_of_cone hcg hCg hMg zero_le_one hgm.norm_x₁ (by linarith) hconvg hgb hγ hs hcone
  have hcapof : ∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ → γ t ∈ lensCap (e p) 1 ρ η := fun t ht hρt => by
    refine ⟨hρt, ?_⟩
    have := hdep t ht
    simp only [capDepth] at this
    have h0 : 0 ≤ (1 + 1) * ρ - η := by linarith
    nlinarith [norm_nonneg (γ t + (1 : ℝ) • e p)]
  -- the integrand vanishes unless the chord is in the cap and `|e⁻¹ γ| < r`
  set B := {t ∈ Icc a b | γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r}
  rcases B.eq_empty_or_nonempty with hB | hB
  · left
    refine intervalIntegral.integral_congr_ae ?_ |>.trans intervalIntegral.integral_zero
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hab.le] at ht
    simp only [capF]
    by_cases hc : γ t ∈ lensCap (e p) 1 ρ η
    · rw [indicator_of_mem hc]
      split_ifs with hr
      · exact absurd (show t ∈ B from ⟨Ioc_subset_Icc_self ht, hc, hr⟩) (hB ▸ notMem_empty t)
      · rfl
    · rw [indicator_of_notMem hc]
  obtain ⟨t₀, ht₀⟩ := hB
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hγ.hasDeriv_γ t ht).continuousWithinAt
  have hκg : 0 < convexConst cg Cg Mg (2 * ρ) := by
    have : 3 / (2 * cg) * Mg * (2 * ρ) < 1 := by
      have h1 : 3 / (2 * cg) * Mg * (2 * ρ) ≤ 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact div_pos (by linarith) hCg
  have hconvg2 : 3 / (2 * cg) * Mg * (2 * ρ) < 1 := by
    have h1 : 3 / (2 * cg) * Mg * (2 * ρ) ≤ 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hQγ := shell_normSq_above hcg hCg hMg (by linarith) hconvg2 hgb hγ
  obtain ⟨j₁, j₂, haj₁, hj₁₂, hj₂b, ht₀J, hj₁ρ, hj₂ρ, hJW, hJin⟩ :=
    exists_chord_window hρ hγc hκg hQγ (by rw [hγa]; linarith) (by rw [hγb]; linarith) hWo
      (fun t ht hρt => hcapW' (hcapof t ht hρt)) ht₀.1 ht₀.2.1.1
  have hJab : ∀ t ∈ Icc j₁ j₂, t ∈ Icc a b := fun t ht => ⟨haj₁.trans ht.1, ht.2.trans hj₂b⟩
  -- the pulled-back curve is a `G`-geodesic of the extended shell on `J`
  have hj₁₂ : j₁ < j₂ := by linarith
  have hJg : GeodesicOn g (metricDeriv g) γ γ' γ'' j₁ j₂ :=
    shell_toGeodesicOn (hγ.mono haj₁ hj₂b)
  obtain ⟨ζ'', hζG⟩ := h5g G g r ρ p e hG hgm.toSmoothMetric hch γ γ' γ'' j₁ j₂ hj₁₂ hJg
    fun t ht => (hJW t ht).1
  set ζ : ℝ → E3 := fun t => e.symm (γ t) with hζdef
  set ζ' : ℝ → E3 := fun t => fderiv ℝ e.symm (γ t) (γ' t) with hζ'def
  have hζ : ShellGeodesicOn G (metricDeriv G) ζ ζ' ζ'' r₀ R' j₁ j₂ :=
    geodesicOn_toShell hζG fun t ht => ⟨(hJW t ht).2.1.le, (hJW t ht).2.2.le⟩
  have hζsrc : ∀ t ∈ Icc j₁ j₂, ζ t ∈ e.source := fun t ht => e.map_target (hJW t ht).1
  have hζe : ∀ t ∈ Icc j₁ j₂, e (ζ t) = γ t := fun t ht => e.right_inv (hJW t ht).1
  -- `|ζ| ≤ r` forces `|γ| ≤ ρ`
  have hζin : ∀ t ∈ Icc j₁ j₂, ‖ζ t‖ ≤ r → ‖γ t‖ ≤ ρ := fun t ht h => by
    rw [← hζe t ht]; exact hch.inside _ (hζsrc t ht) h
  have hj₁r : r < ‖ζ j₁‖ := by
    by_contra hcon
    have h1 := hζin j₁ (left_mem_Icc.2 hj₁₂.le) (not_lt.1 hcon)
    linarith
  have hj₂r : r < ‖ζ j₂‖ := by
    by_contra hcon
    have h1 := hζin j₂ (right_mem_Icc.2 hj₁₂.le) (not_lt.1 hcon)
    linarith
  -- the minimum of `|ζ|` on `J`
  have hζc : ContinuousOn ζ (Icc j₁ j₂) := fun t ht => (hζ.hasDeriv_γ t ht).continuousWithinAt
  obtain ⟨ts, hts, htsmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hj₁₂.le)
    hζc.norm
  have htsr : ‖ζ ts‖ < r := (htsmin ht₀J).trans_lt ht₀.2.2
  have htsI : ts ∈ Ioo j₁ j₂ := by
    refine ⟨lt_of_le_of_ne hts.1 fun h => ?_, lt_of_le_of_ne hts.2 fun h => ?_⟩
    · rw [h] at hj₁r; linarith
    · rw [← h] at hj₂r; linarith
  have hts0 : inner ℝ (ζ ts) (ζ' ts) = 0 :=
    shell_inner_eq_zero_of_min hζ htsI fun u hu => htsmin hu
  have htsr₀ : r₀ < ‖ζ ts‖ := (hJW ts hts).2.1
  -- the `G`-chord through `ζ ts` with velocity `ζ' ts`
  have hR : 0 < R := hr₀.trans_le (hr₀r.le.trans hrR)
  set x₀ : E3 := R • EuclideanSpace.single 0 1
  have hx₀ : ‖x₀‖ = R := by simp [x₀, norm_smul, abs_of_pos hR]
  have hκ : 0 < convexConst c₀ C M ((1 + 0) * R) := by
    rw [add_zero, one_mul]; exact div_pos (by linarith) hC
  obtain ⟨ξ, ξ', ξ'', a', b', ha', hb', hξ, hξ0, hξ'0, hξa, hξb⟩ :=
    exists_shell_chord_of_cone (η := R - r₀) hR hc₀ hC hM hK0 le_rfl hx₀ le_rfl le_rfl
      (by rwa [add_zero, one_mul]) hg hK (htsr.trans_le hrR) (hζG.unit ts hts) (by
        change inner ℝ (ζ ts + (0 : ℝ) • x₀) (ζ' ts) ^ 2 < 2 * convexConst c₀ C M ((1 + 0) * R) *
          capDepth x₀ 0 R (R - r₀) (ζ ts)
        rw [zero_smul, add_zero, hts0]
        simp only [capDepth, zero_smul, add_zero, one_mul]
        have : r₀ ^ 2 < ‖ζ ts‖ ^ 2 := pow_lt_pow_left₀ htsr₀ hr₀.le two_ne_zero
        have e1 : (R - (R - r₀)) = r₀ := by ring
        have hκR : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
        rw [e1]
        nlinarith)
  -- `ξ = ζ (· + ts)` on the overlap of the two intervals
  set L := max a' (j₁ - ts)
  set U := min b' (j₂ - ts)
  have hL0 : L ≤ 0 := max_le ha'.le (by linarith [htsI.1])
  have hU0 : 0 ≤ U := le_min hb'.le (by linarith [htsI.2])
  have hξL : ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R' L U :=
    shell_mono_radius (hξ.mono (le_max_left _ _) (min_le_left _ _)) hRR'
  have hζL : ShellGeodesicOn G (metricDeriv G) (fun u => ζ (u + ts)) (fun u => ζ' (u + ts))
      (fun u => ζ'' (u + ts)) r₀ R' L U :=
    (hζ.shift ts (a' := j₁ - ts) (b' := j₂ - ts) (by ring) (by ring)).mono (le_max_right _ _)
      (min_le_right _ _)
  have hR' : 0 < R' := hR.trans_le hRR'
  have huniq2 : ∀ u ∈ Icc L U, ξ u = ζ (u + ts) ∧ ξ' u = ζ' (u + ts) := fun u hu =>
    ShellGeodesicOn.unique hR' hc₀' hM' hK0' hg' hK' hξL hζL ⟨hL0, hU0⟩
      (by rw [hξ0, zero_add]) (by rw [hξ'0, zero_add]) hu
  have huniq : ∀ u ∈ Icc L U, ξ u = ζ (u + ts) := fun u hu => (huniq2 u hu).1
  -- convexity of `|ζ|²` on `J` and of `|ξ|²` on `[a', b']`
  have hκ' : 0 < convexConst c₀' C' M' R' := div_pos (by linarith) hC'
  have hκR : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hQζ := shell_normSq_above hc₀' hC' hM' hR'.le hconv' hg' hζ
  have hQξ := shell_normSq_above hc₀ hC hM hR.le hconv hg hξ
  have hξin0 : (0 : ℝ) ∈ Icc a' b' := ⟨ha'.le, hb'.le⟩
  have hξd0 : inner ℝ (ξ 0) (ξ' 0) = 0 := by rw [hξ0, hξ'0]; exact hts0
  obtain ⟨hi, hii⟩ := chord_overlap_times hκ' hκR hQζ hQξ hts htsI (by rw [hζdef]; exact hts0)
    hξin0 hξd0 ha' hb' huniq hξa hξb hrR hj₁r hj₂r
  -- the integrand, written along `ξ`
  have hmatch : ∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
      t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t) := by
    intro t ht hc hr
    have htJ : t ∈ Icc j₁ j₂ := hJin t ht hc.1
    have hmem := hi t htJ hr
    have htU : t - ts ∈ Icc L U := ⟨max_le hmem.1 (by linarith [htJ.1]),
      le_min hmem.2 (by linarith [htJ.2])⟩
    have he := huniq2 (t - ts) htU
    rw [show t - ts + ts = t by ring] at he
    exact ⟨hmem, he.1, he.2⟩
  have hback : ∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧
      (γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ (u + ts))‖ < r) := by
    intro u hmem hξr
    have htJ := hii u hmem hξr
    have htU : u ∈ Icc L U := ⟨max_le hmem.1 (by linarith [htJ.1]),
      le_min hmem.2 (by linarith [htJ.2])⟩
    have hζr : ‖ζ (u + ts)‖ < r := by rw [← huniq u htU]; exact hξr
    have h1 := hζin _ htJ hζr.le
    have hab' := hJab _ htJ
    refine ⟨⟨lt_of_le_of_ne hab'.1 fun h => ?_, hab'.2⟩, hcapof _ hab' h1, hζr⟩
    rw [← h, hγa] at h1
    linarith
  right
  refine ⟨ξ, ξ', ξ'', a', b', ts, by linarith, hξ, hξa, hξb, hmatch, hback, ?_⟩
  exact capF_integral_eq hab.le (by linarith) hκR hξ hQξ hf0 hmatch hback

/-- **Chord transfer, the two cases.** `chord_transfer_cases_back` without the converse
matching. -/
theorem chord_transfer_cases (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → E}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hf0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    (∫ t in a..b, capF e r f (e p) ρ η (γ t) = 0) ∨
    ∃ (ξ ξ' ξ'' : ℝ → E3) (a' b' ts : ℝ), a' < b' ∧
      ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a' b' ∧ ‖ξ a'‖ = R ∧ ‖ξ b'‖ = R ∧
      (∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
        t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t)) ∧
      ∫ t in a..b, capF e r f (e p) ρ η (γ t) = ∫ u in a'..b', f (ξ u) := by
  rcases chord_transfer_cases_back h5g hG hgm hch hr₀ hr₀r hrR hRR' hc₀ hC hM hg hconv hK0 hK hc₀'
    hC' hM' hg' hconv' hK0' hK' hη hcapW hf0 γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    h | ⟨ξ, ξ', ξ'', a', b', ts, hab', hξ, hξa, hξb, hmatch, -, hint⟩
  · exact Or.inl h
  · exact Or.inr ⟨ξ, ξ', ξ'', a', b', ts, hab', hξ, hξa, hξb, hmatch, hint⟩

/-- **Chord transfer.** A `g`-chord launched in the cap cone sees the pulled-back function `capF`
with zero integral, when `f` has zero `G`-X-ray over the shell chords and vanishes past
`|z| = r`. -/
theorem chord_transfer (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → ℝ}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hf0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0)
    (hI : ShellXRayVanishes G (metricDeriv G) r₀ R f)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    ∫ t in a..b, capF e r f (e p) ρ η (γ t) = 0 := by
  rcases chord_transfer_cases h5g hG hgm hch hr₀ hr₀r hrR hRR' hc₀ hC hM hg hconv hK0 hK hc₀' hC'
    hM' hg' hconv' hK0' hK' hη hcapW hf0 γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    h | ⟨ξ, ξ', ξ'', a', b', -, hab', hξ, hξa, hξb, -, hint⟩
  · exact h
  · rw [hint]; exact hI ξ ξ' ξ'' a' b' hab' hξ hξa hξb

end Transfer

/-! ## `A7`: the cover

For each radius `r ∈ (r₀, R]` and each `x₀ ∈ S_r`, the chart of `A5` at `x₀` and the coercivity of
`A6` on a thin cap give, through `a7_measurable` and `chord_transfer`, `f = 0` on a ball around
`x₀` inside the shell. The outer-shell loop `outer_shell_vanishing_of_continuousOn_3D` turns these
local steps into `f = 0` on the whole shell. -/

/-- **`A7`.** Given the chart (`A5`), the geodesic transfer (`A5`) and the coercivity on thin caps
(`A6`), the X-ray transform of the shell `r₀ ≤ |z| ≤ R` is injective on continuous functions, for
a `C³` metric `G` with the collar bounds and convex spheres. -/
theorem a7 (h5 : A5ChartStatement) (h5g : A5GeodesicStatement) (h6 : A6Statement) :
    A7Statement := by
  classical
  intro G r₀ R c₀ C M hG hr₀ hr₀R hc₀ hC hM hg hconv f hfc hI
  obtain ⟨R', c₀', C', M', hRR', hc₀', hC', hM', hg', hconv'⟩ :=
    exists_collar_extend hG hr₀ hr₀R hc₀ hC hM hg hconv
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R
  obtain ⟨K', hK0', hK'⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R'
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hr₀R hfc fun r hr => ?_
  intro hf0 x₀ hx₀
  have hx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.1 hx₀
  obtain ⟨e, g, ρ, cg, Cg, Mg, Kg, hch, hgm⟩ :=
    h5 G r₀ R r c₀ C M x₀ hG hr₀ hr.1 hr.2 hx hc₀ hC hM hg hconv
  obtain ⟨η₀, hη₀, hcoer⟩ := h6 g ρ (e x₀) cg Cg Mg Kg 1 hgm one_pos le_rfl
  have hρ := hgm.ρ_pos
  have hx₁ : ‖e x₀‖ = ρ := hgm.norm_x₁
  -- a small cap whose pull-back lies in the extended shell
  set W : Set E3 := e.target ∩ e.symm ⁻¹' {z | r₀ < ‖z‖ ∧ ‖z‖ < R'} with hWdef
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hxW : e x₀ ∈ W := ⟨e.map_source hch.mem, by
    simp only [mem_preimage, mem_ofPred_eq, e.left_inv hch.mem, hx]
    exact ⟨hr.1, hr.2.trans_lt hRR'⟩⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo _ hxW
  set η := min (min (η₀ / 2) (ρ / 2)) (ε ^ 2 / (4 * ρ)) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hηρ : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : 4 * ρ * η ≤ ε ^ 2 := by
    have h1 : η ≤ ε ^ 2 / (4 * ρ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hcapW : ∀ y ∈ lensCap (e x₀) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R' := by
    intro y hy
    have h1 := lensCap_subset_ball one_pos hx₁ (by linarith) hy
    have h2 : ‖y - e x₀‖ < ε := by
      have : ‖y - e x₀‖ ^ 2 < ε ^ 2 := by linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 this
    have := hεW (show y ∈ ball (e x₀) ε by rwa [mem_ball, dist_eq_norm])
    exact ⟨this.1, this.2.1, this.2.2⟩
  -- the pulled-back function and its properties
  set V : Set E3 := e.target ∩ e.symm ⁻¹' ball 0 r with hVdef
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm isOpen_ball
  set S := lensCap (e x₀) 1 ρ η ∩ V with hSdef
  set F := capF e r f (e x₀) ρ η with hFdef
  have hFeq : F = S.indicator (fun y => f (e.symm y)) := by
    funext y
    simp only [hFdef, capF]
    by_cases hy : y ∈ lensCap (e x₀) 1 ρ η
    · rw [indicator_of_mem hy]
      by_cases hr' : ‖e.symm y‖ < r
      · have hyS : y ∈ S := ⟨hy, (hcapW y hy).1, mem_ball_zero_iff.2 hr'⟩
        simp only [hr', ↓reduceIte, indicator_of_mem hyS]
      · have hyS : y ∉ S := fun (h : y ∈ S) => hr' (mem_ball_zero_iff.1 h.2.2)
        simp only [hr', ↓reduceIte, indicator_of_notMem hyS]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun (h : y ∈ S) => hy h.1]
  have hsh : ∀ y ∈ S, e.symm y ∈ outerShell3D r₀ R := fun y hy =>
    ⟨(hcapW y hy.1).2.1.le, (mem_ball_zero_iff.1 hy.2.2).le.trans hr.2⟩
  have hFc : ContinuousOn (fun y => f (e.symm y)) S :=
    hfc.comp (e.continuousOn_symm.mono fun y hy => hy.2.1) hsh
  have hSm : MeasurableSet S := measurableSet_lensCap.inter hVo.measurableSet
  have hshc : IsCompact (outerShell3D r₀ R) := (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  obtain ⟨m, hm⟩ := hshc.exists_bound_of_continuousOn hfc
  have hCF : CapFn (e x₀) 1 ρ η F := by
    refine ⟨?_, ⟨max m 0, fun y => ?_⟩, fun y hy => ?_⟩
    · rw [hFeq, ← piecewise_eq_indicator]
      exact hFc.measurable_piecewise continuousOn_const hSm
    · rw [hFeq]
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, ← Real.norm_eq_abs]
        exact (hm _ (hsh y hy)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy, abs_zero]; exact le_max_right _ _
    · simp only [hFdef, capF, indicator_of_notMem hy]
  have hae := a7_measurable g ρ (e x₀) cg Cg Mg Kg 1 η hgm one_pos le_rfl hη0 hηρ
    (hcoer η ⟨hη0, hηη₀⟩) F hCF fun γ γ' γ'' a b s hab hγ hγa hγb hs _ hcone =>
      chord_transfer h5g hG hgm hch hr₀ hr.1 hr.2 hRR'.le hc₀ hC hM hg hconv hK0 hK hc₀' hC'
        hM' hg' hconv' hK0' hK' hηρ hcapW hf0 hI γ γ' γ'' a b s hab hγ hγa hγb hs hcone
  -- from almost everywhere to everywhere on an open set
  set O : Set E3 := {y | 0 < capDepth (e x₀) 1 ρ η y} ∩ ball 0 ρ ∩ V with hOdef
  have hOo : IsOpen O :=
    ((isOpen_lt continuous_const contDiff_capDepth.continuous).inter isOpen_ball).inter hVo
  have hOS : O ⊆ S := fun y hy => by
    refine ⟨⟨(mem_ball_zero_iff.1 hy.1.2).le, ?_⟩, hy.2⟩
    have h1 : 0 < capDepth (e x₀) 1 ρ η y := hy.1.1
    simp only [capDepth] at h1
    have h0 : 0 ≤ (1 + 1) * ρ - η := by linarith
    nlinarith [norm_nonneg (y + (1 : ℝ) • e x₀)]
  have hOF : EqOn F 0 O := by
    have h1 : F =ᵐ[volume.restrict O] 0 := by
      rw [EventuallyEq, ae_restrict_iff' hOo.measurableSet]
      filter_upwards [hae] with y hy hyO using hy hyO.1.1
    refine Measure.eqOn_open_of_ae_eq h1 hOo ?_ continuousOn_const
    rw [hFeq]
    exact (hFc.mono hOS).congr fun y hy => indicator_of_mem (hOS hy) _
  have hfO : ∀ y ∈ O, f (e.symm y) = 0 := fun y hy => by
    have := hOF hy
    rw [hFeq, indicator_of_mem (hOS hy)] at this
    exact this
  -- a ball around `x₀` that the chart maps into `O` below radius `r`
  have hdep0 : 0 < capDepth (e x₀) 1 ρ η (e x₀) := by
    simp only [capDepth, one_smul]
    rw [← two_smul ℝ (e x₀), norm_smul, hx₁, Real.norm_two]
    nlinarith
  have hev : ∀ᶠ z in 𝓝 x₀, z ∈ e.source ∧ 0 < capDepth (e x₀) 1 ρ η (e z) :=
    (e.open_source.eventually_mem hch.mem).and
      ((contDiff_capDepth.continuous.continuousAt.comp (e.continuousAt hch.mem)).eventually
        (lt_mem_nhds hdep0))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hin : ∀ z ∈ e.source, ‖z‖ < r → ‖e z‖ < ρ := by
    intro z hz hzr
    have hopen : IsOpen (e '' (e.source ∩ ball 0 r)) := e.isOpen_image_source_inter isOpen_ball
    have hsub : e '' (e.source ∩ ball 0 r) ⊆ closedBall 0 ρ := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_closedBall_zero_iff.2 (hch.inside w hw.1 (mem_ball_zero_iff.1 hw.2).le)
    have := interior_maximal hsub hopen ⟨z, ⟨hz, mem_ball_zero_iff.2 hzr⟩, rfl⟩
    rw [interior_closedBall _ hρ.ne'] at this
    exact mem_ball_zero_iff.1 this
  have key : ∀ z ∈ ball x₀ δ, ‖z‖ < r → f z = 0 := by
    intro z hz hzr
    obtain ⟨hzs, hzd⟩ := hδs z hz
    have := hfO (e z) ⟨⟨hzd, mem_ball_zero_iff.2 (hin z hzs hzr)⟩, e.map_source hzs, by
      simp only [mem_preimage, e.left_inv hzs, mem_ball_zero_iff]; exact hzr⟩
    rwa [e.left_inv hzs] at this
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rcases lt_trichotomy ‖z‖ r with h | h | h
  · exact key z hz.1 h
  · -- on the sphere `S_r`: approach `z` radially from inside
    have hpath : Tendsto (fun ε : ℝ => (1 - ε) • z) (𝓝[>] 0) (𝓝 z) :=
      ((show Continuous fun ε : ℝ => (1 - ε) • z by fun_prop).tendsto' 0 z (by simp)).mono_left
        nhdsWithin_le_nhds
    have hrpos : 0 < r := hr₀.trans hr.1
    have hin2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 - ε) • z ∈ ball x₀ δ ∧
        (1 - ε) • z ∈ outerShell3D r₀ R ∧ ‖(1 - ε) • z‖ < r := by
      filter_upwards [hpath.eventually (isOpen_ball.mem_nhds hz.1),
        hpath.norm.eventually (lt_mem_nhds (show r₀ < ‖z‖ by rw [h]; exact hr.1)),
        Ioo_mem_nhdsGT one_pos] with ε h1 h2 h3
      have h4 : ‖(1 - ε) • z‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [h3.2]), h]
        nlinarith [h3.1]
      exact ⟨h1, ⟨h2.le, h4.le.trans hr.2⟩, h4⟩
    have h1 : Tendsto (fun ε : ℝ => f ((1 - ε) • z)) (𝓝[>] 0) (𝓝 (f z)) :=
      (hfc z hz.2).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hpath, hin2.mono fun ε h => h.2.1⟩)
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr' (hin2.mono fun ε h => (key _ h.1 h.2.2).symm))
  · exact hf0 z hz.2 h

end MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
