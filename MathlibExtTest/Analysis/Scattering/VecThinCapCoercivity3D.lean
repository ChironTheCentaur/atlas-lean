/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D`

* Axiom guards for every theorem of the module.
* `ampBounds_const`, `amp_delta`, `amp_delta_mul`: constant amplitudes, and the amplitudes
  `δᵢⱼ` of `V4` with `J = 1`, meet the amplitude hypotheses, and `ampBounds_mul` applies to them.
* `smallInvExp_sub`: `ψ(z, y) = y - z` meets `SmallInvExp`.
* `kernelForm_zero_cut`: with the slope cut `χ = 0` and the launch weight `L = 0`, the kernel form
  holds for every `ψ`, `J` and `A`. So a kernel form for one cut-off given from outside carries no
  information; that is why the hypothesis is asked of every slope cut.
-/

namespace MathlibExtTest.Analysis.Scattering.VecThinCapCoercivity3D

open MeasureTheory Set Metric Real
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D.ampBounds_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampBounds_mul

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D.integral_diff_kernel₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_diff_kernel₂

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D.sub_abs_le_integral_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_abs_le_integral_add

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D.hybridCoercivity_of_kernelForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hybridCoercivity_of_kernelForm

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D.v4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms v4

/-! ## The amplitude hypotheses are met -/

/-- A constant amplitude has amplitude bounds with constant `0`. -/
theorem ampBounds_const (x₁ : E3) {ρ : ℝ} (a : ℝ) : AmpBounds x₁ ρ 0 a (fun _ => a) := by
  refine ⟨fun p _ _ _ => contDiffAt_const, fun p _ _ => by simp, fun p _ _ _ => ?_⟩
  rw [fderiv_const_apply, norm_zero]

/-- The amplitudes `δᵢⱼ` meet `V4`'s hypothesis on `A`. -/
theorem amp_delta (x₁ : E3) {ρ : ℝ} (b : Bool) (i j : Fin 3) :
    AmpBounds x₁ ρ 0 (if i = j then 1 else 0)
      (fun _ : E3 × E3 => (fun (_ : Bool) (i j : Fin 3) => if i = j then (1 : ℝ) else 0) b i j) :=
  ampBounds_const x₁ _

/-- `ampBounds_mul` applied to `δᵢⱼ` and `J = 1`. -/
theorem amp_delta_mul (x₁ : E3) (i j : Fin 3) :
    AmpBounds x₁ (min 1 1) ((1 + 2 * 0 * 1) * 0 + (1 + 2 * 0 * 1) * 0)
      ((if i = j then 1 else 0) * 1)
      (fun q : E3 × E3 => (fun _ => if i = j then (1 : ℝ) else 0) q * (fun _ => (1 : ℝ)) q) :=
  ampBounds_mul (ampBounds_const x₁ _) (ampBounds_const x₁ 1) le_rfl le_rfl
    (by split_ifs <;> simp) (by simp)

/-- `ψ(z, y) = y - z` meets `SmallInvExp`. -/
theorem smallInvExp_sub (x₁ : E3) : SmallInvExp x₁ (fun p : E3 × E3 => p.2 - p.1) := by
  intro ε hε
  refine ⟨1, one_pos, fun p _ _ => ⟨?_, ?_, ?_⟩⟩
  · exact (contDiff_snd.sub contDiff_fst).contDiffAt
  · simp only [sub_self, norm_zero]; positivity
  · rw [(hasFDerivAt_snd.fun_sub hasFDerivAt_fst).fderiv, sub_self, norm_zero]; positivity

/-! ## Why the kernel form is asked of every slope cut -/

/-- With `χ = 0` and `L = 0` both sides of the kernel form vanish, whatever `ψ`, `J` and `A`. -/
theorem kernelForm_zero_cut (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R' : ℝ) (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (x₁ : E3) (ρ η : ℝ)
    (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ) (A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ) :
    HybridKernelForm G DG DΦ₂ r₀ R' e g x₁ ρ η (fun _ => 0) (fun _ _ _ => 0) ψ J A := by
  refine ⟨1, one_pos, fun h _ F _ _ _ => ?_⟩
  simp [hybridCapForm, sheetKer, gaussCut]

end MathlibExtTest.Analysis.Scattering.VecThinCapCoercivity3D
