/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D

/-!
# Tests for `ChordIntegrandExpMapSplit3D` (`BR-10l`, T1)

A Euclidean twin. The straight chord `t ↦ t ω` of the unit ball through `0` is a shell chord.
For an integrand that sees the entry and exit times AND the velocity,
`Φ a b t x v = (b - t)(t - a) ⟪v, ω⟫`, the headline fires with every hypothesis discharged, and
the ray form evaluates to `4/3`, the true value, so the velocity in the ray form is `ω`. The
exit-time form fires for an `E3 × E3`-valued weight (the shape of #1579), and the tensor ray form
fires for a nonzero tensor field. Controls: the exit-time weight with the exit time replaced by
the entry time gives a different value, so `a` and `b` are not interchangeable; uniqueness
recovers the entry and exit times of a chord. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExtTest.Analysis.Scattering.ChordIntegrandExpMapSplit3D

/-! ## The Euclidean geodesic family (as in the `ChordCapFormKernel3D` test) -/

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

/-! ## The straight chord through the centre -/

/-- The straight chord `t ↦ t ω` of the unit ball, `t ∈ [-1, 1]`, is a shell chord. -/
lemma line_chord {ω : E3} (hω : ‖ω‖ = 1) :
    ShellGeodesicOn euclid (metricDeriv euclid) (fun t => t • ω) (fun _ => ω) (fun _ => 0) 0 1
      (-1) 1 := by
  refine ⟨fun t ht => ⟨norm_nonneg _, ?_⟩, fun t _ => ?_, fun t _ => ?_, fun t _ w => ?_,
    fun t _ => ?_⟩
  · rw [norm_smul, hω, mul_one, Real.norm_eq_abs]; exact abs_le.2 ht
  · exact ((hasDerivAt_id t).smul_const ω).hasDerivWithinAt.congr_deriv (by simp)
  · exact hasDerivWithinAt_const _ _ _
  · rw [metricDeriv_euclid]; simp [koszulForm]
  · rw [euclid_apply, real_inner_self_eq_norm_sq, hω]; norm_num

lemma line_end {ω : E3} (hω : ‖ω‖ = 1) {t : ℝ} (ht : |t| = 1) : ‖t • ω‖ = 1 := by
  rw [norm_smul, hω, mul_one, Real.norm_eq_abs, ht]

/-- The test integrand: entry and exit times and the velocity. -/
noncomputable def Φ₀ (ω : E3) : ℝ → ℝ → ℝ → E3 → E3 → ℝ :=
  fun a b t _ v => (b - t) * (t - a) * inner ℝ v ω

lemma integral_one_sub_sq : ∫ t in (-1 : ℝ)..1, (1 - t) * (t - -1) = 4 / 3 := by
  have : (fun t : ℝ => (1 - t) * (t - -1)) = fun t => 1 - t ^ 2 := by
    funext t; ring
  rw [this, intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable _ _), integral_pow]
  norm_num

/-- **The value along the chord**: `∫ (b - t)(t - a) ⟪γ', ω⟫ = 4/3`. -/
theorem chordIntegralOf_line {ω : E3} (hω : ‖ω‖ = 1) :
    chordIntegralOf euclid (metricDeriv euclid) 0 1 (Φ₀ ω) 0 ω = 4 / 3 := by
  have h := chordIntegralOf_eq one_pos one_pos one_pos le_rfl le_rfl (by norm_num) euclid_bounds
    euclid_lip (line_chord hω) (by norm_num) one_pos (line_end hω (by norm_num))
    (line_end hω (by norm_num)) (Φ₀ ω)
  simp only [zero_smul] at h
  rw [h]
  simp only [Φ₀, real_inner_self_eq_norm_sq, hω, one_pow, mul_one]
  exact integral_one_sub_sq

lemma ball_mem {w : E3} (hw : w ∈ ball (0 : E3) 1) : ((0 : E3), w) ∈ ball (0 : E3 × E3) 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [Prod.norm_def]; simpa using hw

/-- **Non-vacuity of the headline**, every hypothesis discharged, with a velocity-dependent,
exit-time-dependent integrand; the ray form evaluates to the true value `4/3`. -/
theorem rayForm_line {ω : E3} (hω : ‖ω‖ = 1) :
    ∫ t in Ioo (-1 : ℝ) 1, Φ₀ ω (-1) 1 t
        (expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (0, t • ω))
        (deriv (fun s => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (0, s • ω)) t) =
      4 / 3 := by
  rw [← chordIntegralOf_line hω]
  refine (chordIntegralOf_eq_integral_expMap euclid_family (Φ₀ ω) one_pos one_pos one_pos le_rfl
    le_rfl (by norm_num) euclid_bounds euclid_lip (line_chord hω) (by norm_num) one_pos
    (line_end hω (by norm_num)) (line_end hω (by norm_num)) (subset_univ _) (by simp) rfl one_pos
    (fun w hw => ball_mem hw) (by norm_num) le_rfl (by rw [hω, mul_one])
    fun t ht hτ => ?_).symm
  have : t = 1 ∨ t = -1 := by
    rcases le_abs'.1 hτ with h | h
    · right; linarith [ht.1]
    · left; linarith [ht.2]
  rcases this with rfl | rfl <;> simp [Φ₀]

/-! ## The exit-time form with values in `E3 × E3` (the shape of #1579) -/

example {ω : E3} (hω : ‖ω‖ = 1) :
    chordIntegralOf euclid (metricDeriv euclid) 0 1
        (fun _ b t x w => ((b - t) * (2 - (b - t))) • (x, w)) 0 ω =
      ∫ t in Ioo (-1 : ℝ) 1, ((1 - t) * (2 - (1 - t))) •
        (expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (0, t • ω),
          deriv (fun s => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (0, s • ω)) t) := by
  refine chordIntegralOf_exit_eq_integral_expMap euclid_family
    (fun s x w => (s * (2 - s)) • (x, w)) one_pos one_pos one_pos le_rfl le_rfl (by norm_num)
    euclid_bounds euclid_lip (line_chord hω) (by norm_num) one_pos (line_end hω (by norm_num))
    (line_end hω (by norm_num)) (subset_univ _) (by simp) rfl one_pos (fun w hw => ball_mem hw)
    (by norm_num) le_rfl (by rw [hω, mul_one]) fun t ht hτ => ?_
  have : t = 1 ∨ t = -1 := by
    rcases le_abs'.1 hτ with h | h
    · right; linarith [ht.1]
    · left; linarith [ht.2]
  rcases this with rfl | rfl <;> norm_num

/-! ## The tensor ray form fires for a nonzero tensor field -/

/-- The identity tensor on the ball of radius `1/2`. -/
noncomputable def idHalf : TField :=
  fun x i j => (ball (0 : E3) (1 / 2)).indicator (fun _ => if i = j then 1 else 0) x

example : idHalf 0 0 0 = 1 := by simp [idHalf]

example {ω : E3} (hω : ‖ω‖ = 1) :
    tensorChordIntegral euclid (metricDeriv euclid) 0 1 idHalf 0 ω =
      ∫ t in Ioo (-1 : ℝ) 1, quad (idHalf (expMap euclid (fun q t => (q.1 + t • q.2, q.2))
        (0, t • ω))) (deriv (fun s => expMap euclid (fun q t => (q.1 + t • q.2, q.2))
          (0, s • ω)) t) := by
  refine tensorChordIntegral_eq_integral_expMap euclid_family idHalf one_pos one_pos one_pos
    le_rfl le_rfl (by norm_num) euclid_bounds euclid_lip (line_chord hω) (by norm_num) one_pos
    (line_end hω (by norm_num)) (line_end hω (by norm_num)) (subset_univ _) (by simp) rfl
    one_pos (fun w hw => ball_mem hw) (by norm_num) le_rfl (by rw [hω, mul_one])
    fun t _ hτ => ?_
  funext i j
  refine indicator_of_notMem (fun hm => ?_) _
  rw [mem_ball_zero_iff, norm_smul, hω, mul_one, Real.norm_eq_abs] at hm
  linarith

/-! ## Controls -/

/-- **The exit time matters**: the same weight evaluated at the entry time instead of the exit
time, `(a - t)(t - a)` in place of `(b - t)(t - a)`, gives `-8/3 ≠ 4/3` on the same chord. -/
example : ∫ t in (-1 : ℝ)..1, (-1 - t) * (t - -1) ≠ 4 / 3 := by
  have : (fun t : ℝ => (-1 - t) * (t - -1)) = fun t => -1 - 2 * t - t ^ 2 := by
    funext t; ring
  have hi : IntervalIntegrable (fun t : ℝ => 2 * t) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [this, intervalIntegral.integral_sub (intervalIntegrable_const.sub hi)
    ((continuous_pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- **Uniqueness recovers the entry and exit times**: a chord through `(0, ω)` with endpoints on
the unit sphere is the straight chord on `[-1, 1]`. -/
example {ω : E3} (hω : ‖ω‖ = 1) {β β' β'' : ℝ → E3} {a b : ℝ}
    (hβ : ShellGeodesicOn euclid (metricDeriv euclid) β β' β'' 0 1 a b) (ha : a < 0) (hb : 0 < b)
    (hβa : ‖β a‖ = 1) (hβb : ‖β b‖ = 1) (h0 : β 0 = 0) (h1 : β' 0 = ω) :
    a = -1 ∧ b = 1 := by
  obtain ⟨h2, h3, -⟩ := chord_unique one_pos one_pos one_pos le_rfl le_rfl (by norm_num)
    euclid_bounds euclid_lip (line_chord hω) (by norm_num) one_pos (line_end hω (by norm_num))
    (line_end hω (by norm_num)) hβ ha hb hβa hβb (by simpa using h0) h1
  exact ⟨h2, h3⟩

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chord_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chord_unique

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegralOf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegralOf_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.hasDerivAt_expMap_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.hasDerivAt_expMap_line

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegralOf_eq_integral_expMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegralOf_eq_integral_expMap

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegralOf_exit_eq_integral_expMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegralOf_exit_eq_integral_expMap

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegral_eq_chordIntegralOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.chordIntegral_eq_chordIntegralOf

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.tensorChordIntegral_eq_chordIntegralOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.tensorChordIntegral_eq_chordIntegralOf

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.tensorChordIntegral_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.tensorChordIntegral_eq

/--
info: 'MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.tensorChordIntegral_eq_integral_expMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D.tensorChordIntegral_eq_integral_expMap

end MathlibExtTest.Analysis.Scattering.ChordIntegrandExpMapSplit3D
