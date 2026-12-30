/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D`
-/

open MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D
open MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D
open MeasureTheory

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.norm_chrMat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_chrMat_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.gammaL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gammaL2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.coeFn_curvedT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_curvedT

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.snd_mem_h10Jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms snd_mem_h10Jac

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.integral_sum_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sum_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.korn_graphOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms korn_graphOf

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.curved_korn_h10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_korn_h10

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.norm_le_curvedT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_curvedT

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.isClosed_range_curvedTH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_range_curvedTH

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.curvedPotClosure_eq_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedPotClosure_eq_range

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.isDxCurvedSolenoidal_iff_mem_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDxCurvedSolenoidal_iff_mem_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.exists_curved_solenoidal_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_curved_solenoidal_split

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.curved_split_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_split_unique

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.curved_split_of_curvedSymGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_split_of_curvedSymGrad

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.exists_h10_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_h10_components

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.exists_curved_solenoidal_h10_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_curved_solenoidal_h10_split

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.chrBound_christoffel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chrBound_christoffel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.exists_small_ball_christoffel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_small_ball_christoffel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.exists_metric_curved_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_metric_curved_split

/-! ### Controls -/

/-- At `Γ = 0`, `dx`-solenoidal for `dˢ_g` is #1559's weakly solenoidal. -/
example (Ω : Set R3) (s : L2M Ω) :
    IsDxCurvedSolenoidal Ω (fun _ _ _ _ => 0) s ↔ IsWeaklySolenoidal Ω s := by
  have h0 : (Matrix.of fun (_ _ : Fin 3) => (0 : ℝ)) = 0 := by ext; simp
  simp [IsDxCurvedSolenoidal, IsWeaklySolenoidal, curvedSymGrad, gammaV, h0]

/-- A non-zero instance: `Γ ≡ 1/100` on the unit ball meets every hypothesis. This `Γ` is FLAT (the
matrices `Γ_k` commute, so it is a flat connection in curved coordinates); the curved instance is
`confMetric` below. -/
example (h : L2M (Metric.ball (0 : R3) 1)) :
    ∃ (u : Fin 3 → R3 → ℝ) (D s : L2M (Metric.ball (0 : R3) 1)),
      (∀ i, MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH10On (Metric.ball 0 1) (u i)) ∧
      (∀ i j, MathlibExt.Analysis.PDE.EllipticRegularityWanted.IsWeakPartialDerivOn
        (Metric.ball 0 1) j (u i) (fun x => D x (i, j))) ∧
      IsDxCurvedSolenoidal (Metric.ball 0 1) (fun _ _ _ _ => 1 / 100) s ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R3) 1)), ofE9 (h x) =
        ofE9 (s x) + (symPart (ofE9 (D x)) -
          Matrix.of fun i j => ∑ k, (fun (_ : R3) (_ _ _ : Fin 3) => (1 / 100 : ℝ)) x k i j * u k x)) ∧
      (1 / 4 - 108 * (1 / 100) ^ 2 * 1 ^ 2) * ‖D‖ ^ 2 ≤ ‖h‖ ^ 2 :=
  exists_curved_solenoidal_h10_split (r := 1) (G := 1 / 100) Metric.ball_subset_closedBall
    ⟨fun _ _ _ => continuous_const, fun _ _ _ _ _ => by norm_num, fun _ _ _ _ => rfl⟩ (by norm_num) h

/-- `Γ = 0` meets the hypotheses on every ball. -/
example (r : ℝ) : ChrBound (fun _ _ _ _ => 0) r 0 ∧ 432 * ((0 : ℝ) * r) ^ 2 < 1 :=
  ⟨chrBound_zero r, by norm_num⟩

/-- The smallness condition is not vacuous: it fails at `G r = 1/20`. -/
example : ¬ (432 * ((1 : ℝ) / 20 * 1) ^ 2 < 1) := by norm_num

/-- A genuinely curved metric: `g = e^{x₀²} δ = e^{2f} δ` with `f = x₀²/2`. On paper its scalar
curvature is `R = −e^{−2f}(4Δf + 2|∇f|²) = −e^{−x₀²}(4 + 2x₀²) ≠ 0` (not computed in Lean). -/
noncomputable def confMetric (x : R3) : M3 := Real.exp (x 0 ^ 2) • (1 : M3)

theorem confMetric_contDiff (a b : Fin 3) : ContDiff ℝ 1 fun z => confMetric z a b := by
  have h : (fun z => confMetric z a b) =
      fun z : R3 => Real.exp (z 0 ^ 2) * (1 : M3) a b := by
    funext z; simp [confMetric]
  rw [h]
  exact (Real.contDiff_exp.comp
    (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).pow 2)).mul contDiff_const

theorem confMetric_det (x : R3) : (confMetric x).det ≠ 0 := by
  simp [confMetric, Real.exp_ne_zero]

theorem confMetric_symm (x : R3) : Matrix.transpose (confMetric x) = confMetric x := by
  simp [confMetric, Matrix.transpose_smul]

/-- The curved split holds for the Christoffel field of the curved metric `confMetric` on all small
balls: every hypothesis of `exists_metric_curved_split` is met. -/
example := exists_metric_curved_split confMetric_contDiff confMetric_det confMetric_symm

/-- ...and `ChrBound` holds for it on the unit ball with some `G`. -/
example : ∃ G, ChrBound (christoffel confMetric) 1 G :=
  chrBound_christoffel confMetric_contDiff confMetric_det confMetric_symm 1
