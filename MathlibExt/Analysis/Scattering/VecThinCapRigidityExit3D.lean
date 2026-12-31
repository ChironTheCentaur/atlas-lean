/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapDefs3D
public import MathlibExt.Analysis.Scattering.ShellLensDataExtend3D

/-!
# Linear conformal rigidity with exits on a larger sphere (`V7` wiring)

#1579's `conditional_conformal_outer_shell_rigidity_linear_3D` asks for injectivity of the weighted
transform at every level up to the radius `R` of its shell, with chords exiting on `S_R`. The
thin-cap line (`VecThinCapDefs3D`) proves the injectivity with chords exiting on a larger sphere
`S_{R'}` and only for the levels `r_c ∈ (r₀, R]` (`CollarGradInjectivityExit`). This file runs
#1579's proof with the metrics, the flow and the convexity on the shell up to `R'`.

* The layer peeling is #1579's, on the shell `r₀ ≤ ‖x‖ ≤ R`: it starts at the level `R` and uses
  only the levels in `(r₀, R]`. The levels in `(R, R']` are not needed, since `f = 0` there.
* The chord step is #1579's `chordTransform_grad_eq_zero`, taken on the shell up to `R'`, so it
  needs the lens data with exits on `S_{R'}`.

## Main results

* `v7_of_lensData_exit`: the conclusion of `V7Statement`, from the lens data on `S_{R'}` in place
  of the lens data on `S_R`.
* `v7`: `V7Statement`. The lens data on `S_R` give those on `S_{R'}` by
  `ShellLensDataExtend3D.sameShellLensData_extend` (outside `S_R` the two metrics agree, and a
  `g₁`-chord meets the ball of radius `R` in one segment).

## What is not proved here

The injectivity `CollarGradInjectivityExit` stays a hypothesis of `V7Statement`; it is the output
of the piece `V6`, and with it the rigidity is still conditional on the flow package
`ConformalChordFlow` on the shell up to `R'`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.ShellLensDataExtend3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D

/-- **Linear conformal rigidity on the outer shell, with exits on `S_{R'}`.** The hypotheses of
`V7Statement`, with the lens data on `S_{R'}` in place of `S_R`. The peeling runs over the levels
`(r₀, R]` only, which `CollarGradInjectivityExit r₀ R R'` covers. -/
theorem v7_of_lensData_exit {f : E3 → ℝ} {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' c₀ C M c₀' C' M' : ℝ} (hr₀ : 0 < r₀)
    (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R' c₀ C M)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M') (hconf : g₂ = conformalChange f g₁)
    (hf : ContDiff ℝ 1 f) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (Fl : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R')
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R')
    (hinj : CollarGradInjectivityExit g₁ Dg₁ Fl.DΦ₂ r₀ R R') :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  subst hconf
  have hR' : 0 < R' := hr₀.trans (hrR.trans hRR')
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hrep : ∀ x ∈ outerShell3D r₀ R', ∃ w, ∀ u, g₁ x w u = fderiv ℝ f x u :=
    fun x hx => exists_metric_rep hg₁ hc₀ hx _
  choose! w hw using hrep
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hf.continuous.continuousOn ?_
  intro r hr hprev x₀ hx₀
  have hvan : ∀ z, r ≤ ‖z‖ → f z = 0 := fun z hz =>
    eq_zero_of_vanishing_outside hf.continuous (hr₀.trans hr.1)
      (fun z hz => by
        rcases le_total ‖z‖ R with h1 | h1
        · exact hprev z ⟨(hr.1.trans hz).le, h1⟩ hz
        · exact hout z h1) hz
  obtain ⟨δ₀, -, δ, ⟨hδ, -⟩, hstep⟩ := hinj r hr
  have hwz := hstep f w hf hvan hw fun γ γ' γ'' T hγ h1 h2 _ =>
    chordTransform_grad_eq_zero hR' hc₀ hg₁ hg₂ hfd Fl hlens hw hγ h1 h2
  have hcol : ∀ x ∈ outerShell3D r₀ R, r - δ < ‖x‖ → f x = 0 := by
    intro x hx hxr
    rcases le_or_gt r ‖x‖ with h | h
    · exact hvan x h
    have hx0 : 0 < ‖x‖ := hr₀.trans_le hx.1
    have hseg : ∀ p ∈ segment ℝ x ((r / ‖x‖) • x),
        p ∈ outerShell3D r₀ R' ∧ r - δ ≤ ‖p‖ ∧ ‖p‖ ≤ r := fun p hp => by
      have := norm_mem_of_mem_segment_radial hx0 h.le hp
      exact ⟨⟨hx.1.trans this.1, this.2.trans (hr.2.trans hRR'.le)⟩, by linarith [this.1],
        this.2⟩
    have hD : ∀ p ∈ segment ℝ x ((r / ‖x‖) • x), ‖fderiv ℝ f p‖ ≤ 0 := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hseg p hp
      have : fderiv ℝ f p = 0 := by
        ext u
        rw [← hw p h1 u, hwz p h1 h2 h3]
        simp
      simp [this]
    have hy : ‖(r / ‖x‖) • x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hx0.le.trans h.le) hx0.le)]
      field_simp
    have := (convex_segment x ((r / ‖x‖) • x)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hfd p) hD (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [hvan _ hy.ge, zero_mul, zero_sub, norm_neg] at this
    exact norm_le_zero_iff.mp this
  refine ⟨δ, hδ, fun z hz => hcol z hz.2 ?_⟩
  have h1 := norm_sub_norm_le x₀ z
  have h2 : ‖x₀‖ = r := by simpa using hx₀
  have h3 : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hz.1
  rw [norm_sub_rev] at h1
  linarith

/-- **`V7`**: #1579's linear conformal rigidity with exits on `S_{R'}`, from the lens data on
`S_R`. -/
theorem v7 : V7Statement := by
  intro f g₁ g₂ Dg₁ Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀ hg₁ hg₂ hconv hconf hf hout Fl
    hlens hinj
  exact v7_of_lensData_exit hr₀ hrR hRR' hc₀ hg₁ hg₂ hconf hf hout Fl
    (sameShellLensData_extend f g₁ g₂ Dg₁ Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀ hg₁ hg₂
      hconv hconf hf hout hlens) hinj

end MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D
