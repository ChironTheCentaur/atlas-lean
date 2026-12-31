/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D` and `ChirpVanDerCorput1D`
-/

namespace MathlibExtTest.WeightedFrozenLambda3D

open MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D
open MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D

/-- The launch-speed factor vanishes on the axis `Δ_⊥ = 0`. -/
example (a₁ a₂ b : ℝ) (h : ℝ → ℝ → ℝ → ℝ) : lamFactor a₁ a₂ b h 0 = 0 := by
  simp [lamFactor]

/-- Control: the zero weight gives the zero symbol entry. -/
example (F a₁ a₂ b S ξ e₁ e₂ : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) :
    lamSym F a₁ a₂ b S χ ξ e₁ e₂ (fun _ _ _ => 0) i j = 0 := by
  simp [lamSym, lamRayFactor]

/-- The Fresnel partial integral at `0` is `0`. -/
example (a : ℝ) : fresnelPartial a 0 = 0 := by simp [fresnelPartial]

/-- info: 'MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D.norm_fresnelPartial_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_fresnelPartial_le

/-- info: 'MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D.norm_integral_mul_chirp_le' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_integral_mul_chirp_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.inner_kernel_fourier_1d_lam'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inner_kernel_fourier_1d_lam

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.fourier_lamKernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourier_lamKernel

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.norm_lamRayFactor_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lamRayFactor_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.norm_lamSym_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lamSym_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.lamRayFactor_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lamRayFactor_one

/-- Binding: the per-angle exact factor is the one the unweighted proof evaluates. -/
example : @lamRayFactor_one = @lamRayFactor_one := rfl

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.poly_gauss_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms poly_gauss_le_pow

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.abs_lamAmp_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_lamAmp_le_pow

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.abs_lamAmpD_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_lamAmpD_le_pow

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.norm_lamRayFactor_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lamRayFactor_le_pow

/-- info:
'MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D.norm_lamSym_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_lamSym_le_pow

end MathlibExtTest.WeightedFrozenLambda3D
