/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D

open MeasureTheory
open scoped Convolution
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_inv_sq_add_sq_cos_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inv_sq_add_sq_cos_sq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_comp_cos_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_cos_odd

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_rot

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.faddeevHarm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevHarm_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_cexp_mul_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cexp_mul_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_faddeevHarm_mul_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_faddeevHarm_mul_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_newton_mul_laplacianC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_newton_mul_laplacianC

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.laplacian_conj_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_conj_mul

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.faddeevConjKernel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevConjKernel_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.integral_faddeevKernel3D_mul_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_faddeevKernel3D_mul_transpose

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.laplacian_convC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_convC

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.locallyIntegrable_faddeevKernel3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms locallyIntegrable_faddeevKernel3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D.faddeev_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeev_resolvent

/-- Rung 3b, restated: `Δ_ζ G = δ₀` against every `ψ ∈ C_c²(ℝ³, ℂ)`, every real `τ`. -/
example (τ : ℝ) (ψ : R3 → ℂ) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, faddeevKernel3D τ x * (Laplacian.laplacian ψ x -
      2 * τ * (fderiv ℝ ψ x (e3 0) - Complex.I * fderiv ℝ ψ x (e3 1))) = ψ 0 :=
  integral_faddeevKernel3D_mul_transpose τ hψ hc

/-- Strong form, restated: `(Δ + 2ζ·∇)(G ⋆ f) = f` for `f ∈ C_c²(ℝ³, ℂ)`, `τ ≥ 0`. -/
example (τ : ℝ) (hτ : 0 ≤ τ) (f : R3 → ℂ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : R3) :
    Laplacian.laplacian (faddeevKernel3D τ ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f) x +
      2 * τ * (fderiv ℝ (faddeevKernel3D τ ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f) x (e3 0) -
        Complex.I * fderiv ℝ (faddeevKernel3D τ ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f) x
          (e3 1)) = f x :=
  faddeev_resolvent hτ hf hc x
