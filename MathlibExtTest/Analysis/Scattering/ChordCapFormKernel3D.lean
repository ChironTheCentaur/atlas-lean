/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

/-!
# Tests for `ChordCapFormKernel3D` (`BR-11a-5`, rung 2)

The headline fires on the Euclidean family. The two-sheet split is checked on a step function,
where dropping the backward sheet gives the wrong value. Controls on `NoReturnChords`: it holds
trivially where the weight vanishes, and it fails for the zero metric with a nonzero weight, so it
is not vacuous. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The Euclidean geodesic family (as in the `GeodesicExpMapKernelSplit3D` test) -/

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclid : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 1) 0

lemma euclid_coercive (x : E3) : IsCoercive (euclid x) :=
  ⟨1, one_pos, fun u => by
    simp [euclid, conformalMetric_apply, sq]⟩

set_option maxSynthPendingDepth 2 in
lemma christoffel_euclid (x v : E3) : christoffel euclid (metricDeriv euclid) x v = 0 := by
  rw [christoffel_metricDeriv_eq (euclid_coercive x)]
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [koszulLin, this]

/-- The Euclidean geodesic family `t ↦ (x + t v, v)` on launch data in `ball 0 1`, times in
`(-2, 2)`. -/
lemma euclid_family : IsGeodesicFamily euclid univ (closedBall 0 4) (closedBall 0 3) 1 2
    (fun q t => (q.1 + t • q.2, q.2)) (ball 0 1) where
  isOpen_W := isOpen_univ
  contDiffOn_g := contDiff_const.contDiffOn
  coercive x _ := euclid_coercive x
  isCompact_C := isCompact_closedBall 0 4
  C_subset _ _ := ⟨trivial, trivial⟩
  δ_pos := one_pos
  ball_subset z hz := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall, dist_zero_right] at hz
    rw [dist_zero_right]; linarith
  isOpen_P := isOpen_ball
  init q _ := by simp
  deriv q _ s _ := by
    have h1 : HasDerivAt (fun t : ℝ => q.1 + t • q.2) q.2 s := by
      simpa using ((hasDerivAt_id s).smul_const q.2).const_add q.1
    have := h1.prodMk (hasDerivAt_const s q.2)
    simpa [geodesicField, christoffel_euclid] using this
  mem q hq s hs := by
    have hq' : ‖q‖ < 1 := by simpa using hq
    have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
    have hs' : |s| ≤ 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    rw [mem_closedBall, dist_zero_right]
    refine norm_prod_le_iff.2 ⟨?_, by linarith⟩
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + |s| * ‖q.2‖ := by
          simpa [norm_smul] using norm_add_le q.1 (s • q.2)
      _ ≤ 3 := by nlinarith [abs_nonneg s, norm_nonneg q.2]
  one_lt := one_lt_two

/-! ## Smoke test: the headline on the Euclidean family -/

/-- The cap form on a small ball is the two-sheet kernel integral, for the Euclidean family. -/
example : ∃ ψ : E3 × E3 → E3, ∃ ρ > 0, ∀ ρ' ∈ Ioc 0 ρ,
    ∀ {r₀ R c₀ C' M K : ℝ}, 0 < R → 0 < c₀ → 0 < C' → 0 ≤ M → 0 ≤ K →
      3 / (2 * c₀) * M * R < 1 → CollarMetricBounds euclid (metricDeriv euclid) r₀ R c₀ C' M →
      DerivLipschitz (metricDeriv euclid) R K →
      ∀ (x₀ : E3) (d r η h : ℝ) (Wc : ℝ → E3 → sphere (0 : E3) 1 → ℝ) (B : ℝ),
      (∀ z, Measurable (Wc h z)) → (∀ z ω, |Wc h z ω| ≤ B) →
      ∀ (F : E3 → ℝ) (m : ℝ), Measurable F → (∀ y, |F y| ≤ m) →
      (∀ y ∉ ball (0 : E3) ρ', F y = 0) →
      (∀ z ∈ ball (0 : E3) ρ', NoReturnChords euclid r₀ R (Wc h) F z ρ') →
        capForm euclid (metricDeriv euclid) r₀ R x₀ d r η Wc h F =
          ∫ z in ball (0 : E3) ρ', Real.exp (2 * capDepth x₀ d r η z / h) * F z *
            ((∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) ''
                ball (0 : E3) ρ', curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2))
                  (launchWeight euclid (fwdWeight (Wc h))) ψ (z, y) * F y) +
            ∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) ''
                ball (0 : E3) ρ', curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2))
                  (launchWeight euclid (bwdWeight (Wc h))) ψ (z, y) * F y) := by
  obtain ⟨ψ, ρ, hρ, h⟩ := exists_capForm_eq_kernel euclid_family (z₀ := 0) (by simp)
  exact ⟨ψ, ρ, hρ, fun ρ' hρ' _ _ _ _ _ _ hR hc₀ hC hM hK0 hconv hg hK =>
    h ρ' hρ' hR hc₀ hC hM hK0 hconv hg hK (subset_univ _)⟩

/-! ## The two sheets: the backward half is load-bearing -/

/-- The forward step `H = 1_{(0,∞)}`. -/
noncomputable def step : ℝ → ℝ := (Ioi (0 : ℝ)).indicator 1

lemma step_neg {t : ℝ} (ht : 0 < t) : step (-t) = 0 :=
  indicator_of_notMem (by simp [ht.le]) _

/-- On `(-1, 1)` the step integrates to `1`, its forward sheet plus a vanishing backward one. -/
theorem step_two_sheets :
    ∫ t in Ioo (-1 : ℝ) 1, step t = 1 ∧ ∫ t in Ioo (0 : ℝ) 1, step (-t) = 0 := by
  have hm : Measurable step := measurable_const.indicator measurableSet_Ioi
  have hb : ∀ t, |step t| ≤ 1 := fun t => by
    by_cases h : t ∈ Ioi (0 : ℝ) <;> simp [step, h]
  have h1 : ∫ t in Ioo (0 : ℝ) 1, step t = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ))
      (fun t ht => indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1) _)]
    simp
  have h2 : ∫ t in Ioo (0 : ℝ) 1, step (-t) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ))
      (fun t ht => step_neg ht.1)]
    simp
  refine ⟨?_, h2⟩
  have := integral_Ioo_symm_eq hm hb zero_le_one
  rw [h1, h2] at this
  simpa using this

/-- Dropping the backward sheet of the reflected step `H(t) = step(-t)` loses the whole
integral. -/
example : ∫ t in Ioo (-1 : ℝ) 1, step (-t) ≠ ∫ t in Ioo (0 : ℝ) 1, step (-t) := by
  have hm : Measurable fun t => step (-t) :=
    (measurable_const.indicator measurableSet_Ioi).comp measurable_neg
  have hb : ∀ t, |step (-t)| ≤ 1 := fun t => by
    by_cases h : -t ∈ Ioi (0 : ℝ) <;> simp [step, h]
  have h1 : ∫ t in Ioo (0 : ℝ) 1, step t = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ))
      (fun t ht => indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1) _)]
    simp
  have := integral_Ioo_symm_eq hm hb zero_le_one
  simp only [neg_neg] at this
  rw [this, step_two_sheets.2, h1]
  norm_num

/-! ## Controls on the no-return hypothesis -/

/-- Where the weight vanishes, `NoReturnChords` asks nothing. -/
example (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (r₀ R : ℝ) (F : E3 → ℝ) (z : E3) (ρ : ℝ) :
    NoReturnChords g r₀ R (fun _ _ => 0) F z ρ :=
  fun _ h => absurd rfl h

/-- It is not vacuous: for the zero metric there are no unit-speed chords, so it fails as soon as
the weight sees a direction. -/
example (r₀ R : ℝ) (F : E3 → ℝ) (z : E3) (ρ : ℝ) :
    ¬ NoReturnChords 0 r₀ R (fun _ _ => 1) F z ρ := by
  intro h
  obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, -⟩ := h e₀ one_ne_zero
  exact absurd (hγ.unit 0 ⟨ha.le, hb.le⟩) (by simp)

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordCapFormKernel3D.shellGeodesic_eq_expMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellGeodesic_eq_expMap

/--
info: 'MathlibExt.Analysis.Scattering.ChordCapFormKernel3D.chordIntegral_eq_integral_expMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordIntegral_eq_integral_expMap

/--
info: 'MathlibExt.Analysis.Scattering.ChordCapFormKernel3D.integral_sphereNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphereNeg

/--
info: 'MathlibExt.Analysis.Scattering.ChordCapFormKernel3D.sheet_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sheet_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.ChordCapFormKernel3D.inner_capForm_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_capForm_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.ChordCapFormKernel3D.exists_capForm_eq_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capForm_eq_kernel
