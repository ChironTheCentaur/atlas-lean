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
5. `A7MeasurableStatement` then gives `F = 0` a.e. on `{capDepth > 0}`; continuity of `f` on the open
   set `e⁻¹(U ∩ {|e⁻¹| < r})` and a limit `s • z → z` give `f = 0` near `p`, which is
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

end MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
