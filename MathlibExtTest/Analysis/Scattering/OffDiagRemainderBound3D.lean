/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D`
-/

open MeasureTheory Metric Filter Topology Real
open scoped ComplexInnerProductSpace
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D
open MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D

local notation "L2" => Lp (α := E3) ℂ 2

/-- The flat remainder amplitude `|x - y|`. -/
noncomputable def flatAmp (p : E3 × E3) : ℝ := ‖p.1 - p.2‖

/-- Off the diagonal `|x - y|` is `C¹` with full derivative at most `2`. -/
lemma flatAmp_spec {p : E3 × E3} (hp : p.1 ≠ p.2) :
    |flatAmp p| ≤ 1 * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 flatAmp p ∧ ‖fderiv ℝ flatAmp p‖ ≤ 2 := by
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
  have hc : ContDiffAt ℝ 1 flatAmp p := ContDiffAt.norm ℝ (by fun_prop) hne
  refine ⟨by simp [flatAmp], hc, ?_⟩
  have hL : LipschitzWith 2 flatAmp := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, flatAmp, flatAmp]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : x.1 - x.2 - (y.1 - y.2) = (x - y).1 - (x - y).2 := by simp; abel
    rw [e]
    have h1 := norm_sub_le (x - y).1 (x - y).2
    have h2 := norm_fst_le (x - y)
    have h3 := norm_snd_le (x - y)
    push_cast; linarith
  simpa using (hc.differentiableAt (by norm_num)).hasFDerivAt.le_of_lipschitz hL

/-- A smooth cut-off, `1` on the unit ball, supported in the ball of radius `3`. -/
lemma exists_cutoff : ∃ χ : E3 → ℝ, ∃ M : ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧ 0 ≤ M ∧
    ContDiff ℝ 1 χ ∧ (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ M / 3) ∧
    tsupport χ ⊆ ball (0 : E3) 3 := by
  obtain ⟨β, hβ⟩ : ∃ β : ContDiffBump (0 : E3), β.rIn = 1 ∧ β.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  obtain ⟨M, hM⟩ := (β.contDiff (n := 1)).continuous_fderiv (by norm_num)
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨β, 3 * M, fun x hx => β.one_of_mem_closedBall (by rwa [hβ.1]), by positivity,
    β.contDiff, fun x => ?_, fun x => (hM x).trans_eq (by ring), ?_⟩
  · rw [abs_of_nonneg β.nonneg]; exact β.le_one
  · rw [β.tsupport_eq, hβ.2]; exact closedBall_subset_ball (by norm_num)

/-- **Non-vacuity: the hypothesis of #1577 holds for a concrete nonzero kernel.** The cut-off
flat amplitude `χ(x) χ(y) |x - y|` (`χ = 1` on the unit ball) gives an operator `R` with that
kernel and an operator `R'` such that `RemainderBound R R' ε`, with the explicit
`ε = eps 1 (2 + 4 M) 9`, `M` the cut-off's gradient constant. The amplitude is symmetric, so
this does not exercise a transpose different from `c`. -/
example : ∃ χ : E3 → ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∃ (R R' : L2 →L[ℂ] L2) (ε : ℝ), ε = eps 1 (2 + 4 * M * 1) (3 * 3) ∧
      (∀ u : L2, R u =ᵐ[volume]
        fun x => ∫ y, ((χ x * χ y * flatAmp (x, y) * (‖x - y‖ ^ 2)⁻¹ : ℝ) : ℂ) * u y) ∧
      RemainderBound R.toLinearMap R'.toLinearMap ε := by
  obtain ⟨χ, M, h1, hM, hχ, hχ1, hχ', hs⟩ := exists_cutoff
  obtain ⟨⟨c', h⟩, ⟨c₂', h₂⟩⟩ := offDiagAmplitude_cutAmp (χ := χ) (a := flatAmp) (z₀ := 0)
    (C₀ := 1) (C₁ := 2) (L := 3) (M := M) (by norm_num) zero_le_one zero_le_two hM hχ hχ1 hχ' hs
    fun p _ _ hp => flatAmp_spec hp
  refine ⟨χ, h1, M, hM, h.op, h₂.op, _, rfl, fun u => (h.op_ae u).trans (Eventually.of_forall fun x => ?_),
    offDiag_remainderBound h h₂⟩
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [cutAmp_of_ne (p := (x, y)) hxy]

/-- The constant is `O(D)`: it tends to `0` with the localisation scale. -/
example (C₀ C₁ : ℝ) : Tendsto (fun D : ℝ => eps C₀ C₁ D) (𝓝 0) (𝓝 0) :=
  (by unfold eps; fun_prop : Continuous fun D : ℝ => eps C₀ C₁ D).tendsto' 0 0 (by simp [eps])

/-- The weight bridge is strict away from `0`, so it is not an identity. -/
example : halfW (EuclideanSpace.single 0 1) ^ 2 <
    halfWeight 1 (EuclideanSpace.single 0 1) ^ 2 := by
  rw [halfW_sq, halfWeight, Real.sq_sqrt (by positivity),
    MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D.jw]
  have := Real.pi_gt_three
  simp; nlinarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.halfW_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfW_sq

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.halfW_sq_le_halfWeight_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfW_sq_le_halfWeight_sq

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.wInt_halfW_of_halfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wInt_halfW_of_halfWeight

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.wSq_halfW_le_halfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wSq_halfW_le_halfWeight

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.halfW_bound_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfW_bound_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eps

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.eps_nonneg_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eps_nonneg_of

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.offDiag_halfW_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiag_halfW_bound

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.offDiag_remainderBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiag_remainderBound

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagRemainderBound3D.offDiag_halfSobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiag_halfSobolev

