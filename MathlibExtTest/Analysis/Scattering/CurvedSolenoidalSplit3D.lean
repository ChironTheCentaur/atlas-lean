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
info: 'MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D.isWeaklyCurvedSolenoidal_iff_mem_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeaklyCurvedSolenoidal_iff_mem_orthogonal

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

/-! ### Controls -/

/-- At `Γ = 0`, weakly `g`-solenoidal is #1559's weakly solenoidal. -/
example (Ω : Set R3) (s : L2M Ω) :
    IsWeaklyCurvedSolenoidal Ω (fun _ _ _ _ => 0) s ↔ IsWeaklySolenoidal Ω s := by
  have h0 : (Matrix.of fun (_ _ : Fin 3) => (0 : ℝ)) = 0 := by ext; simp
  simp [IsWeaklyCurvedSolenoidal, IsWeaklySolenoidal, curvedSymGrad, gammaV, h0]

/-- A non-zero instance: `Γ ≡ 1/100` on the unit ball meets every hypothesis, so the split exists
with a genuinely curved `dˢ_g`. -/
example (h : L2M (Metric.ball (0 : R3) 1)) :
    ∃ (u : Fin 3 → R3 → ℝ) (D s : L2M (Metric.ball (0 : R3) 1)),
      (∀ i, MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH10On (Metric.ball 0 1) (u i)) ∧
      (∀ i j, MathlibExt.Analysis.PDE.EllipticRegularityWanted.IsWeakPartialDerivOn
        (Metric.ball 0 1) j (u i) (fun x => D x (i, j))) ∧
      IsWeaklyCurvedSolenoidal (Metric.ball 0 1) (fun _ _ _ _ => 1 / 100) s ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R3) 1)), ofE9 (h x) =
        ofE9 (s x) + (symPart (ofE9 (D x)) -
          Matrix.of fun i j => ∑ k, (fun (_ : R3) (_ _ _ : Fin 3) => (1 / 100 : ℝ)) x k i j * u k x)) ∧
      (1 / 4 - 108 * (1 / 100) ^ 2 * 1 ^ 2) * ‖D‖ ^ 2 ≤ ‖h‖ ^ 2 :=
  exists_curved_solenoidal_h10_split (r := 1) (G := 1 / 100) Metric.ball_subset_closedBall
    ⟨fun _ _ _ => continuous_const, fun _ _ _ _ _ => by norm_num⟩ (by norm_num) h

/-- `Γ = 0` meets the hypotheses on every ball. -/
example (r : ℝ) : ChrBound (fun _ _ _ _ => 0) r 0 ∧ 432 * ((0 : ℝ) * r) ^ 2 < 1 :=
  ⟨chrBound_zero r, by norm_num⟩

/-- The smallness condition is not vacuous: it fails at `G r = 1/20`. -/
example : ¬ (432 * ((1 : ℝ) / 20 * 1) ^ 2 < 1) := by norm_num
