/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary
public import MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary`

* The unweighted `A7` again, by a second route (`attA7` at attenuation `0`).
* A witness instance for both corollaries, on the non-flat conformal metric
  `G = (1 + x₀² / 50) |dx|²` of the `A7` tests and the shell `1/2 ≤ |z| ≤ 2`:
  `expWeight`, `W(x, v) = e^{x₀} diag(1, 2)`, is a shell weight (`isShellWeight_expWeight`) and
  is not a multiple of the identity anywhere (`expWeight_not_scalar`). Matrix-weighted
  injectivity for this weight is `weighted_injective_G`, and attenuated injectivity for the
  attenuation `a(x) = x₀` is `attenuated_injective_G`.
* Axiom guards.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ThinCapAttA7Corollary

open Set Real
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
open MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary
open MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D

/-- The unweighted `A7`, through the attenuated corollary at attenuation `0`. -/
example : A7Statement := attA7_zero attA7

/-- `e^t diag(1, c)`, as a map of `ℝ²`. -/
noncomputable def diagE (t c : ℝ) : Vec 2 →L[ℝ] Vec 2 :=
  rexp t • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (c * rexp t) • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

theorem diagE_apply (t c : ℝ) (u : Vec 2) (i : Fin 2) :
    diagE t c u i = (if i = 0 then rexp t else c * rexp t) * u i := by
  fin_cases i <;> simp [diagE]

theorem diagE_mul (t s c d : ℝ) : diagE t c * diagE s d = diagE (t + s) (c * d) := by
  ext u i
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, diagE_apply, diagE_apply,
    diagE_apply, exp_add]
  split_ifs <;> ring

theorem diagE_zero : diagE 0 1 = 1 := by
  ext u i
  rw [diagE_apply, exp_zero]
  split_ifs <;> simp

/-- `e^t diag(1, 2)` is invertible, with inverse `e^{-t} diag(1, 1/2)`. -/
theorem isUnit_diagE (t : ℝ) : IsUnit (diagE t 2) :=
  ⟨⟨diagE t 2, diagE (-t) (1 / 2),
    by rw [diagE_mul, add_neg_cancel, show (2 : ℝ) * (1 / 2) = 1 by norm_num, diagE_zero],
    by rw [diagE_mul, neg_add_cancel, show (1 / 2 : ℝ) * 2 = 1 by norm_num, diagE_zero]⟩, rfl⟩

/-- The witness weight `W(x, v) = e^{x₀} diag(1, 2)`. -/
noncomputable def expWeight : MWeight 2 := fun x _ => diagE (x 0) 2

/-- `e^{x₀} diag(1, 2)` is a weight of every shell. -/
theorem isShellWeight_expWeight (r₀ R : ℝ) : IsShellWeight expWeight r₀ R := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _, ?_, fun x _ v _ => isUnit_diagE _⟩⟩
  have h0 : ContDiff ℝ 2 fun q : E3 × E3 => q.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst
  have he := contDiff_exp.comp h0
  exact ((he.smul contDiff_const).add ((contDiff_const.mul he).smul contDiff_const)).contDiffOn

/-- `e^{x₀} diag(1, 2)` is not a multiple of the identity at any point. -/
theorem expWeight_not_scalar (x v : E3) (c : ℝ) :
    expWeight x v ≠ c • ContinuousLinearMap.id ℝ (Vec 2) := by
  intro h
  have h0 := congrArg (fun L : Vec 2 →L[ℝ] Vec 2 => L (EuclideanSpace.single 0 1) 0) h
  have h1 := congrArg (fun L : Vec 2 →L[ℝ] Vec 2 => L (EuclideanSpace.single 1 1) 1) h
  simp only [expWeight, diagE_apply] at h0 h1
  simp at h0 h1
  have := exp_pos (x 0)
  linarith

/-- **Witness, matrix weights.** On the conformal metric `G` and the shell `1/2 ≤ |z| ≤ 2`, the
transform with the non-scalar weight `e^{x₀} diag(1, 2)` is injective. -/
theorem weighted_injective_G {f : E3 → Vec 2} (hf : ContinuousOn f (outerShell3D (1 / 2) 2))
    (h0 : WShellXRayVanishes G (metricDeriv G) (1 / 2) 2 expWeight f) :
    ∀ z ∈ outerShell3D (1 / 2) 2, f z = 0 :=
  wa7 2 G (1 / 2) 2 1 2 (2 / 25) expWeight smoothMetric_G (by norm_num) (by norm_num)
    one_pos two_pos (by norm_num) (bounds_G _) (by norm_num)
    (isShellWeight_expWeight _ _) f hf h0

/-- **Witness, attenuation.** On the conformal metric `G` and the shell `1/2 ≤ |z| ≤ 2`, the
transform with attenuation `a(x) = x₀` is injective. -/
theorem attenuated_injective_G {f : E3 → ℝ} (hf : ContinuousOn f (outerShell3D (1 / 2) 2))
    (h0 : AttShellXRayVanishes G (metricDeriv G) (1 / 2) 2 (fun x => x 0) f) :
    ∀ z ∈ outerShell3D (1 / 2) 2, f z = 0 :=
  attA7 G (1 / 2) 2 1 2 (2 / 25) (fun x => x 0) smoothMetric_G (by norm_num) (by norm_num)
    one_pos two_pos (by norm_num) (bounds_G _) (by norm_num)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff f hf h0

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary.attA7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms attA7

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA7Corollary.attA7_of' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms attA7_of

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapAttA7Corollary.weighted_injective_G' depends on
 axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_injective_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapAttA7Corollary.attenuated_injective_G' depends on
 axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms attenuated_injective_G

end MathlibExtTest.Analysis.Scattering.ThinCapAttA7Corollary
