/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

/-!
# Tests for `ChordCapFormKernel3D` (`BR-11a-5`, rung 2)

The headline fires on the Euclidean family with every hypothesis discharged, for a nonzero `F` (the
indicator of a small ball) and `W_h ≡ 1`: straight chords do not come back. A hemisphere weight
separates the backward sheet from the forward one. The two-sheet split is checked on a step
function, where dropping the backward sheet gives the wrong value. Controls on `NoReturnChords`:
it holds trivially where the weight vanishes, and it fails for the (non-coercive) zero metric, so
it is not `True`; the Euclidean instance shows it is satisfiable in the theorem's own setting.
Axiom guards.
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

/-! ## A Euclidean instance: every hypothesis discharged for a nonzero `F` -/

lemma euclid_apply (z u w : E3) : euclid z u w = inner ℝ u w := by
  simp [euclid, conformalMetric_apply]

lemma metricDeriv_euclid : metricDeriv euclid = fun _ _ _ => 0 := by
  funext x a b
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [metricDeriv, this]

lemma euclid_bounds : CollarMetricBounds euclid (metricDeriv euclid) 0 1 1 1 0 := by
  rw [metricDeriv_euclid]
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => ?_, fun x _ w => ?_,
    fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclid_apply, euclid_apply, real_inner_comm]
  · simpa [euclid_apply] using hasFDerivWithinAt_const (inner ℝ a b) x (closedBall (0 : E3) 1)
  · rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]

lemma euclid_lip : DerivLipschitz (metricDeriv euclid) 1 0 := by
  rw [metricDeriv_euclid]; intro x _ y _ a b d; simp

/-- The straight chord through `z` in direction `ω`, from the unit sphere back to it. -/
lemma noReturn_euclid {ρ' : ℝ} (hρ' : 0 < ρ') (hρ8 : ρ' ≤ 1 / 8) {z : E3} (hz : ‖z‖ < ρ') :
    NoReturnChords euclid 0 1 (fun _ _ => 1) ((ball (0 : E3) ρ').indicator 1) z (2 * ρ') := by
  intro ω _
  have hω : ‖(ω : E3)‖ = 1 := by simp
  set p := inner ℝ z (ω : E3)
  have hp : |p| ≤ ‖z‖ := by
    simpa [hω] using abs_real_inner_le_norm z (ω : E3)
  have hq : 0 ≤ p ^ 2 - ‖z‖ ^ 2 + 1 := by nlinarith [sq_abs p, abs_nonneg p, norm_nonneg z]
  set s := √(p ^ 2 - ‖z‖ ^ 2 + 1)
  have hs2 : s ^ 2 = p ^ 2 - ‖z‖ ^ 2 + 1 := Real.sq_sqrt hq
  have hs : 3 / 4 < s := by
    rw [show (3 / 4 : ℝ) = √((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_nonneg p, norm_nonneg z])
  have hnorm : ∀ t : ℝ, ‖z + t • (ω : E3)‖ ^ 2 = (t + p) ^ 2 - s ^ 2 + 1 := fun t => by
    rw [hs2, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, hω, Real.norm_eq_abs,
      sq_abs]
    ring
  have hpz : |p| < 1 / 8 := hp.trans_lt (hz.trans_le hρ8)
  have hpa := abs_lt.1 hpz
  have hR : ∀ t, (t + p) ^ 2 = s ^ 2 → ‖z + t • (ω : E3)‖ = 1 := fun t ht => by
    have h := hnorm t
    rw [ht, sub_self, zero_add] at h
    nlinarith [norm_nonneg (z + t • (ω : E3))]
  refine ⟨fun t => z + t • (ω : E3), fun _ => (ω : E3), fun _ => 0, -p - s, -p + s,
    by linarith, by linarith, ⟨fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ w => ?_,
      fun t _ => ?_⟩, by simp, ?_, hR _ (by ring), hR _ (by ring), ?_, ?_, fun t _ ht => ?_⟩
  · refine ⟨norm_nonneg _, ?_⟩
    have h := hnorm t
    have : (t + p) ^ 2 ≤ s ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (z + t • (ω : E3))]
  · exact (((hasDerivAt_id t).smul_const (ω : E3)).const_add z).hasDerivWithinAt.congr_deriv
      (by simp)
  · exact hasDerivWithinAt_const _ _ _
  · rw [metricDeriv_euclid]; simp [koszulForm]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num
  · simp [launch, euclid_apply, hω]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num; linarith
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num; linarith
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω] at ht; norm_num at ht
    refine indicator_of_notMem (fun hm => ?_) _
    have h1 : ‖z + t • (ω : E3)‖ < ρ' := mem_ball_zero_iff.1 hm
    have h2 : |t| ≤ ‖z + t • (ω : E3)‖ + ‖z‖ := by
      have := norm_sub_le (z + t • (ω : E3)) z
      rw [add_sub_cancel_left, norm_smul, hω, mul_one, Real.norm_eq_abs] at this
      exact this
    linarith

/-- **Non-vacuity.** For the Euclidean family, a nonzero `F` (the indicator of a small ball) and the
weight `W_h ≡ 1`, every hypothesis of the headline is discharged. -/
example : ∃ ψ : E3 × E3 → E3, ∃ ρ' > 0, (ball (0 : E3) ρ').indicator 1 (0 : E3) = (1 : ℝ) ∧
    ∀ (x₀ : E3) (d r η h : ℝ),
      capForm euclid (metricDeriv euclid) 0 1 x₀ d r η (fun _ _ _ => 1) h
          ((ball (0 : E3) ρ').indicator 1) =
        ∫ z in ball (0 : E3) ρ', Real.exp (2 * capDepth x₀ d r η z / h) *
          (ball (0 : E3) ρ').indicator 1 z *
          ((∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) ''
              ball (0 : E3) (2 * ρ'), curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2))
                (launchWeight euclid (fwdWeight (fun _ _ => 1))) ψ (z, y) *
                  (ball (0 : E3) ρ').indicator 1 y) +
          ∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) ''
              ball (0 : E3) (2 * ρ'), curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2))
                (launchWeight euclid (bwdWeight (fun _ _ => 1))) ψ (z, y) *
                  (ball (0 : E3) ρ').indicator 1 y) := by
  obtain ⟨ψ, ρ, hρ, h⟩ := exists_capForm_eq_kernel euclid_family (z₀ := 0) (by simp)
  set ρ' := min (ρ / 2) (1 / 8)
  have hρ'0 : 0 < ρ' := lt_min (by linarith) (by norm_num)
  refine ⟨ψ, ρ', hρ'0, indicator_of_mem (mem_ball_self hρ'0) _, fun x₀ d r η hh => ?_⟩
  exact h ρ' ⟨hρ'0, min_le_left _ _⟩ one_pos one_pos one_pos le_rfl le_rfl (by norm_num)
    euclid_bounds euclid_lip (subset_univ _) x₀ d r η hh (fun _ _ _ => 1) 1
    (fun _ => measurable_const) (fun _ _ => by simp) _ 1
    (measurable_one.indicator measurableSet_ball)
    (fun y => by by_cases hy : y ∈ ball (0 : E3) ρ' <;> simp [hy])
    (fun y hy => indicator_of_notMem hy _)
    (fun z hz _ => noReturn_euclid hρ'0 (min_le_right _ _) (by simpa using hz))

/-! ## The backward sheet sees the opposite hemisphere -/

/-- The hemisphere weight `W(z, ω) = 1_{ω₀ > 0}`. -/
noncomputable def hemi : E3 → sphere (0 : E3) 1 → ℝ := fun _ ω => if 0 < (ω : E3) 0 then 1 else 0

/-- At the launch `e₀` the forward sheet sees the weight and the backward one does not: replacing
`dirOf (-ω)` by `dirOf ω` in `bwdWeight` makes the two equal. -/
theorem hemi_sheets (z : E3) (t : ℝ) :
    launchWeight euclid (fwdWeight hemi) (z, (e₀ : E3), t) = 1 ∧
      launchWeight euclid (bwdWeight hemi) (z, (e₀ : E3), t) = 0 := by
  have h1 : ‖(e₀ : E3)‖ = 1 := by simp
  have hn : ‖(e₀ : E3)‖⁻¹ • (e₀ : E3) = e₀ := by rw [h1, inv_one, one_smul]
  have hneg : dirOf (-(e₀ : E3)) = ⟨-(e₀ : E3), by simp⟩ := by
    simp [dirOf]
  refine ⟨?_, ?_⟩
  · simp only [launchWeight, fwdWeight, dirOf_coe, euclid_apply, real_inner_self_eq_norm_sq, h1]
    simp [hemi, e₀]
  · simp only [launchWeight, bwdWeight, hneg, euclid_apply, real_inner_self_eq_norm_sq, h1]
    simp [hemi, e₀]

example (z : E3) (t : ℝ) : launchWeight euclid (fwdWeight hemi) (z, (e₀ : E3), t) ≠
    launchWeight euclid (bwdWeight hemi) (z, (e₀ : E3), t) := by
  rw [(hemi_sheets z t).1, (hemi_sheets z t).2]; norm_num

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
