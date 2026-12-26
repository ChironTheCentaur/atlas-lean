/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradPropF3D

/-!
# Tests for rung R1 (forward problem, Prop. F): axiom guards, statement and non-vacuity
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_isSmallSol_C3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSol_C3

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_isSmallSol_wiener' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSol_wiener

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_dataSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dataSize_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_wienerRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_wienerRep

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.serF_cf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms serF_cf_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.hasSum_norm_cf_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_norm_cf_sq

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.mFourierCoeff_perT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourierCoeff_perT

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.norm_cf_zero_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cf_zero_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.summable_norm_cf_and_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_norm_cf_and_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.continuous_perT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_perT

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.cf_lap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cf_lap

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.integral_eq_integral_lap_mul_phi6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_integral_lap_mul_phi6

/-- Prop F, restated: for `0 < a < π/2`, any `M` and `r₀ > 0` there is `ρ₁ > 0` such that every
frozen-class `P` and entire harmonic `v` with `‖v‖_{C³(Q̄)} ≤ ρ₁` has a small solution. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < Real.pi / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ P : QGCoeff, QGClass a M P → ∀ v : R3 → ℝ, IsEntireHarmonic v →
      C3Le v ρ₁ → ∃ u, IsSmallSol P r₀ v u :=
  exists_isSmallSol_C3 ha ha2 M hr₀

/-- Lemma W, restated. -/
example {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ cubeK a) :
    ∃ c : L1 Z3, IsRealC c ∧ (∀ x ∈ boxB, serF ⇑c x = f x) ∧
      ‖c‖ ≤ CW * √(∫ x, lap f x ^ 2) :=
  exists_wienerRep ha hf hsupp

/-- Non-vacuity: the hypotheses can be met with a coefficient pair whose `q` is not zero. -/
example : ∃ P : QGCoeff, P.q ≠ 0 ∧ ∃ u, IsSmallSol P 1 (fun _ => 0) u := by
  have h4 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨P, hP, hq⟩ := exists_qgClass_q_ne_zero (Real.pi / 4) 1 (by positivity) h4 one_pos
  obtain ⟨ρ₁, hρ₁, h⟩ := exists_isSmallSol_C3 (a := Real.pi / 4) (by positivity) h4 1 one_pos
  refine ⟨P, hq, h P hP _ ⟨contDiff_const, fun x => ?_⟩ fun x _ n _ => ?_⟩
  · simp [lap, pd_const]
  · simp [hρ₁.le]
