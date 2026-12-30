/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

/-!
# Tests for `OffDiagonalSchurL2Global3D` (`BR-11b-5`)

The headline fires on the amplitude `|x - y|`, which is not differentiable on the diagonal, so
`DiagonalVanishingKernelL2ToH1_3D` does not apply to it. The constant tends to `0` with the radius.
Negative controls: an amplitude that does not vanish on the diagonal, and one with no cut-off, are
not `OffDiagAmplitude`s.
-/

open MeasureTheory Real SchwartzMap LineDeriv Filter Topology Metric
open scoped ComplexInnerProductSpace
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

namespace MathlibExtTest.Analysis.Scattering.OffDiagonalSchurL2Global3D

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

/-- **The headline fires on the amplitude `|x - y|`**, with a smooth bump as cut-off. -/
example {lam : ℝ} (hlam : 0 < lam) : ∃ χ : E3 → ℝ,
    (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧ ∃ K : ℝ, ∃ R : L2 →L[ℂ] L2,
    (∀ u : L2, R u =ᵐ[volume]
      fun x => ∫ y, ((χ x * χ y * flatAmp (x, y) * (‖x - y‖ ^ 2)⁻¹ : ℝ) : ℂ) * u y) ∧
    ∀ f : 𝓢(E3, ℂ), |(⟪R (f.toLp 2), f.toLp 2⟫).re| ≤
      K * ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  obtain ⟨χ, M, h1, hM, hχ, hχ1, hχ', hs⟩ := exists_cutoff
  have key := exists_op_cutAmp_absorbed (χ := χ) (a := flatAmp) (z₀ := 0) (C₀ := 1) (C₁ := 2)
    (L := 3) (M := M) (by norm_num) zero_le_one zero_le_two hM hlam hχ hχ1 hχ' hs
    fun p _ _ hp => flatAmp_spec hp
  obtain ⟨R, hR, hf⟩ := key
  exact ⟨χ, h1, _, R, hR, hf⟩

/-- The constant of `exists_op_cutAmp_absorbed` tends to `0` with the radius. -/
example (lam C₀ C₁ M : ℝ) : Tendsto (fun L : ℝ => 12 * π * L *
    √(lam * (3 * L * C₀) ^ 2 + 3 * (C₁ + 4 * M * C₀ + 2 * C₀) ^ 2 / 4)) (𝓝 0) (𝓝 0) :=
  (by fun_prop : Continuous fun L : ℝ => 12 * π * L *
    √(lam * (3 * L * C₀) ^ 2 + 3 * (C₁ + 4 * M * C₀ + 2 * C₀) ^ 2 / 4)).tendsto' 0 0 (by simp)

/-! ## Negative controls -/

/-- `|x - y|` is not differentiable in `x` at the diagonal: the hypothesis of
`DiagonalVanishingKernelL2ToH1_3D` fails for it. -/
example : ¬ DifferentiableAt ℝ (fun x : E3 => flatAmp (x, 0)) 0 := by
  simpa [flatAmp] using not_differentiableAt_norm_zero E3

/-- An amplitude that is `1` near the diagonal is not an `OffDiagAmplitude`. -/
example {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ D : ℝ} (hc : c 0 0 = 1) :
    ¬ OffDiagAmplitude c c' C₀ C₁ D := fun h => by
  have := h.le 0 0
  simp [hc] at this; linarith

/-- Without a cut-off, `|x - y|` is not an `OffDiagAmplitude`. -/
example {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ D : ℝ} :
    ¬ OffDiagAmplitude (fun x y => flatAmp (x, y)) c' C₀ C₁ D := fun h => by
  have hD := h.D_pos
  have hn : ‖D • (EuclideanSpace.single 0 1 : E3) - 0‖ = D := by
    simp [norm_smul, abs_of_pos hD]
  have h1 := (h.supp (D • EuclideanSpace.single 0 1) 0 hn.ge).1
  rw [flatAmp, hn] at h1
  exact hD.ne' h1

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.SchurKernel.form_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SchurKernel.form_bound

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.SchurKernel.norm_op_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SchurKernel.norm_op_le

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.SchurKernel.op_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SchurKernel.op_ae

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.exists_hole_deriv_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hole_deriv_bound

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.integral_deriv_mul_singular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_deriv_mul_singular

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.OffDiagAmplitude.inner_op_lineDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OffDiagAmplitude.inner_op_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.OffDiagAmplitude.weak_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OffDiagAmplitude.weak_bound

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.OffDiagAmplitude.inner_op_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OffDiagAmplitude.inner_op_transpose

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.OffDiagAmplitude.symm_op_symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OffDiagAmplitude.symm_op_symmetric

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.OffDiagAmplitude.abs_re_inner_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OffDiagAmplitude.abs_re_inner_le

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.offDiagAmplitude_of_contDiffAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiagAmplitude_of_contDiffAt

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.cutAmp_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutAmp_bounds

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.offDiagAmplitude_cutAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiagAmplitude_cutAmp

/--
info: 'MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D.exists_op_cutAmp_absorbed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_op_cutAmp_absorbed

end MathlibExtTest.Analysis.Scattering.OffDiagonalSchurL2Global3D
