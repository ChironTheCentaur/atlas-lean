/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D`

* Axiom guards on the headline and on the local pieces.
* The local data are implied by the full lens data, so the local theorem specializes to a point
  of `S_R` under the hypotheses of `curvedVectorRigidity`.
* A conformal factor that is not zero, vanishing near the ball, has the local data.
* On the empty set the local data hold for every pair of metrics: this is why the theorem asks
  for a ball of positive radius.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapGlue3D

open MathlibExt.Analysis.Scattering.VecThinCapAssembly3D
open MathlibExt.Analysis.Scattering.VecLocalLensData3D
open MathlibExt.Analysis.Scattering.VecLocalTransfer3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D


/--
info: 'MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D.local_boundary_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_boundary_rigidity

/--
info: 'MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D.local_boundary_rigidity_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_boundary_rigidity_of_pieces

/--
info: 'MathlibExt.Analysis.Scattering.VecLocalBoundaryRigidity3D.eq_zero_near_of_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_near_of_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.VecLocalTransfer3D.v5_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms v5_local

/--
info: 'MathlibExt.Analysis.Scattering.VecLocalLensData3D.chordTransform_grad_eq_zero_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordTransform_grad_eq_zero_local

/--
info: 'MathlibExt.Analysis.Scattering.VecLocalLensData3D.chordLensData_extend_of_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordLensData_extend_of_convex

/-- The full lens data give the local theorem at every point of `S_R`. -/
example (f : E3 → ℝ) (g₁ g₂ : Form3D) (Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R R' c₀ C M c₀' C' M' : ℝ) (p : E3) (hsm : SmoothMetric g₁) (h4 : ContDiff ℝ 4 g₁)
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hb1 : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hb2 : CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M')
    (hg₂ : g₂ = conformalChange f g₁) (hf : ContDiff ℝ 1 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (Fl : ConformalChordFlow g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R')
    (hD : ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => Fl.DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hU : ∀ q τ, 0 ≤ τ → IsUnit (Fl.DΦ₂ q τ)) (hp : ‖p‖ = R)
    (hlens : SameShellLensData g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R) :
    ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0 :=
  local_boundary_rigidity f g₁ g₂ Dg₂ r₀ R R' c₀ C M c₀' C' M' p 1 hsm h4 hr₀ hrR hRR' hc₀ hC
    hM hb1 hconv hb2 hg₂ hf hf0 Fl hD hU hp one_pos (LocalShellLensData.of_same hlens _)

/-- On the empty set the local data say nothing: every pair of metrics has them. -/
example (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) :
    LocalShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R ∅ := by
  intro γ γ' γ'' T hγ _ _ hB
  have hT := hγ.hτ
  exact absurd (hB 0 ⟨by linarith, by linarith⟩) (notMem_empty _)

/-- With `B` the whole space, the local per-cap conclusion is `PerCapVanishing`. -/
example (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R' r_c δ : ℝ)
    (U : Set E3) (h : PerCapVanishing g Dg DΦ₂ r₀ R' r_c δ U) :
    LocalPerCapVanishing g Dg DΦ₂ r₀ R' r_c δ univ U :=
  LocalPerCapVanishing.univ_iff.2 h

/-- The local data hold for a conformal factor that is not zero: `f = 1` off `B(p, 2)` and `0` on
it leaves the lens data of the chords in `B̄(p, 1)` unchanged. -/
example (g₁ : Form3D) (r₀ R : ℝ) (p : E3) :
    ∃ f : E3 → ℝ, (∃ z, f z ≠ 0) ∧ LocalShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R (closedBall p 1) := by
  classical
  refine ⟨fun z => if ‖z - p‖ < 2 then 0 else 1, ⟨p + (3 : ℝ) • EuclideanSpace.single 0 1, ?_⟩,
    LocalShellLensData.of_conformal (U := ball p 2) isOpen_ball
      (closedBall_subset_ball (by norm_num)) fun x hx => ?_⟩
  · have : ‖p + (3 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - p‖ = 3 := by
      simp [norm_smul]
    simp only [this]
    norm_num
  · rw [mem_ball, dist_eq_norm] at hx
    simp [hx]
