/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D

/-!
# Tests for `MetricChordFlowOfMetric3D`

Axiom audit, negative controls, and an instance of the extension hypotheses for a pair with
`g₁ ≠ g₂` (Euclid against `4 · Euclid`), so the package is built for a pair of different metrics.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D (PointwiseCoercive chordV)
open Set

namespace MathlibExtTest.Analysis.Scattering.MetricChordFlowOfMetric3D

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') :
    Nonempty (ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) := by
  fail_if_success
    (clear hE
     exact ⟨metricChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ (by assumption)⟩)
  fail_if_success
    (clear hg₂
     exact ⟨metricChordFlowOfMetric hR hc₀ hc₀' hg₁ (by assumption) hE⟩)
  exact ⟨metricChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE⟩

/-! ## A pair of different metrics meets the extension hypotheses -/

/-- `4 · Euclid` has the collar bounds with `c₀' = 4`. -/
lemma scaled_collarMetricBounds {r₀ R : ℝ} :
    CollarMetricBounds (fun x => (4 : ℝ) • euclid3D x) (fun _ _ _ => 0) r₀ R 4 4 0 := by
  refine ⟨fun x _ u w => ?_,
    (continuousOn_const : ContinuousOn (fun _ : E3 => (4 : ℝ) • euclid3D 0) _), fun x _ a b => ?_,
    fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
  · simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · exact (hasFDerivWithinAt_const (((4 : ℝ) • euclid3D 0) a b) x _ :
      HasFDerivWithinAt (fun _ : E3 => ((4 : ℝ) • euclid3D 0) a b) (0 : E3 →L[ℝ] ℝ) _ x)
  · simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  · simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

lemma euclid_scaled_extension :
    MetricC2Extension euclid3D (fun x => (4 : ℝ) • euclid3D x) 1 4 where
  metric₁ := contDiff_const
  metric₂ := (contDiff_const : ContDiff ℝ 2 fun _ : E3 => (4 : ℝ) • euclid3D 0)
  lower₁ x w := by rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  lower₂ x w := by
    simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

-- The package is built for `g₁ = Euclid`, `g₂ = 4 · Euclid` (different metrics).
noncomputable example : ConformalChordFlow euclid3D (fun x => (4 : ℝ) • euclid3D x) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (1 / 2) 1 :=
  metricChordFlowOfMetric one_pos one_pos (by norm_num) euclid_collarMetricBounds
    scaled_collarMetricBounds euclid_scaled_extension

/-! ## A pair where a cutoff at the `g₁`-unit speed fails: `g₂ = ¼ · Euclid` -/

/-- `¼ · Euclid` has the collar bounds with `c₀' = ¼`. -/
lemma quarter_collarMetricBounds {r₀ R : ℝ} :
    CollarMetricBounds (fun x => (1 / 4 : ℝ) • euclid3D x) (fun _ _ _ => 0) r₀ R (1 / 4) (1 / 4)
      0 := by
  refine ⟨fun x _ u w => ?_,
    (continuousOn_const : ContinuousOn (fun _ : E3 => (1 / 4 : ℝ) • euclid3D 0) _),
    fun x _ a b => ?_, fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
  · simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · exact (hasFDerivWithinAt_const (((1 / 4 : ℝ) • euclid3D 0) a b) x _ :
      HasFDerivWithinAt (fun _ : E3 => ((1 / 4 : ℝ) • euclid3D 0) a b) (0 : E3 →L[ℝ] ℝ) _ x)
  · simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  · simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

lemma euclid_quarter_extension :
    MetricC2Extension euclid3D (fun x => (1 / 4 : ℝ) • euclid3D x) 1 (1 / 4) where
  metric₁ := contDiff_const
  metric₂ := (contDiff_const : ContDiff ℝ 2 fun _ : E3 => (1 / 4 : ℝ) • euclid3D 0)
  lower₁ x w := by rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  lower₂ x w := by
    simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

-- The package is built for `g₁ = Euclid`, `g₂ = ¼ · Euclid`.
noncomputable example : ConformalChordFlow euclid3D (fun x => (1 / 4 : ℝ) • euclid3D x)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (1 / 2) 1 :=
  metricChordFlowOfMetric one_pos one_pos (by norm_num) euclid_collarMetricBounds
    quarter_collarMetricBounds euclid_quarter_extension

/-- At a shell point, `v = 2 e₀` is a `¼ · Euclid` unit vector of norm `2`, so a cutoff at the
`g₁ = Euclid` unit speed `1` would cut the `g₂` geodesic; `chordV 1 ¼` covers it, via the library
lemma applied to `g₂`'s bounds. -/
example : ∃ x ∈ outerShell3D (1 / 2) 1, ∃ v : E3,
    ((1 / 4 : ℝ) • euclid3D x) v v = 1 ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ chordV 1 (1 / 4) := by
  have hn : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ = 2 := by
    rw [PiLp.norm_single]; norm_num
  have hx : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ outerShell3D (1 / 2) 1 := by
    simp only [outerShell3D, Set.mem_ofPred_eq, PiLp.norm_single, norm_one]
    norm_num
  have hu : ((1 / 4 : ℝ) • euclid3D (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (EuclideanSpace.single 0 2) (EuclideanSpace.single 0 2) = 1 := by
    simp only [smul_apply, smul_eq_mul, euclid3D]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hn]; norm_num
  exact ⟨_, hx, _, hu, by rw [hn]; norm_num,
    norm_le_chordV_of_unit one_pos (by norm_num) (Or.inr rfl) quarter_collarMetricBounds hx hu⟩

/-! ## Hypotheses near the shell only -/

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    {G₁ G₂ : Form3D} (hG₁ : ContDiff ℝ 2 G₁) (hG₂ : ContDiff ℝ 2 G₂)
    (hco₁ : PointwiseCoercive G₁) (hco₂ : PointwiseCoercive G₂)
    (he₁ : ∀ x ∈ outerShell3D r₀ R, G₁ =ᶠ[nhds x] g₁)
    (he₂ : ∀ x ∈ outerShell3D r₀ R, G₂ =ᶠ[nhds x] g₂) :
    Nonempty (ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) := by
  fail_if_success
    (clear he₂
     exact ⟨metricChordFlowOfNear hR hc₀ hc₀' hg₁ hg₂ hG₁ hG₂ hco₁ hco₂ he₁ (by assumption)⟩)
  exact ⟨metricChordFlowOfNear hR hc₀ hc₀' hg₁ hg₂ hG₁ hG₂ hco₁ hco₂ he₁ he₂⟩

-- The near-shell hypothesis holds for `4 · Euclid` with `U = univ`.
example : MetricNearShell (fun x => (4 : ℝ) • euclid3D x) (1 / 2) 1 4 2 :=
  ⟨univ, isOpen_univ, subset_univ _,
    (contDiff_const : ContDiff ℝ 2 fun _ : E3 => (4 : ℝ) • euclid3D 0).contDiffOn,
    fun x _ w => euclid_scaled_extension.lower₂ x w⟩

-- A near-shell metric that is NOT globally coercive still gets a coercive extension: `g = 0` off
-- the ball of radius 2 (only `U = ball 0 2` is constrained).
example : ∃ χ : E3 → ℝ, ∀ x w, min 1 1 * ‖w‖ ^ 2 ≤ blendMetric χ
    (fun x => if ‖x‖ < 2 then euclid3D x else 0) x w w := by
  obtain ⟨χ, -, -, -, hl, -⟩ := exists_blend_extension (n := 2) (r₀ := 1 / 2) (R := 1)
    (g := fun x => if ‖x‖ < 2 then euclid3D x else 0) (c := 1)
    ⟨Metric.ball 0 2, Metric.isOpen_ball, fun x hx => by
        simp only [Metric.mem_ball, dist_zero_right]; linarith [hx.2],
      (contDiff_const : ContDiff ℝ 2 fun _ : E3 => euclid3D 0).contDiffOn.congr fun x hx => by
        simp only [Metric.mem_ball, dist_zero_right] at hx; simp [hx, euclid3D],
      fun x hx w => by
        simp only [Metric.mem_ball, dist_zero_right] at hx
        simp only [hx, ite_true, euclid3D, one_mul]
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
  exact ⟨χ, hl⟩

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D.metricChordFlowOfMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricChordFlowOfMetric

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D.nonlinear_chord_identity_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_chord_identity_of_extension

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D.exists_blend_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_blend_extension

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D.nonlinear_chord_identity_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_chord_identity_near

/-! ## Matching `g₂` geodesics only in the closed ball -/

-- The per-chord lens hypothesis is used: without it the identity does not follow.
example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R c₀ C M c₀' C' M' c₁ c₂ : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hg₁ : CollarMetricBounds g₁ Dg₁ 0 R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ 0 R c₀' C' M')
    (hn₁ : MetricNearShell g₁ 0 R c₁ 2) (hn₂ : MetricNearShell g₂ 0 R c₂ 2)
    {γ γ' γ'' : ℝ → E3} {r T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r R T)
    (hη : ∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T) :
    ∃ F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ 0 R,
      ∫ s in (0 : ℝ)..2 * T, suIntegrand F γ γ' T s = 0 := by
  obtain ⟨F, hF⟩ := nonlinear_chord_identity_ball hR hc₀ hc₀' hc₁ hc₂ hg₁ hg₂ hn₁ hn₂
  fail_if_success
    (clear hη
     exact ⟨F, hF γ γ' γ'' r T hγ (by assumption)⟩)
  exact ⟨F, hF γ γ' γ'' r T hγ hη⟩

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D.nonlinear_chord_identity_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_chord_identity_ball

end MathlibExtTest.Analysis.Scattering.MetricChordFlowOfMetric3D
