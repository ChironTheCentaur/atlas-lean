/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ViazovskaDimEightEigenfuncs

namespace MathlibExtTest.Analysis.Fourier.ViazovskaDimEightEigenfuncs

open FourierTransform Real UpperHalfPlane
open MathlibExt.Analysis.Fourier.ViazovskaDimEight

/-! ### Concrete checks on modular identities, Fourier `±1` eigenfunctions, and magic function -/

example (z : ℍ) : theta3 z ^ 4 = theta2 z ^ 4 + theta4 z ^ 4 :=
  jacobi_abstruse_identity z

example (z : ℍ) : psiT z - psiS z = psiI z :=
  psiT_sub_psiS z

example (ξ : E8) : 𝓕 (fun x : E8 => (a x : ℂ)) ξ = (a ξ : ℂ) :=
  fourier_a ξ

example (ξ : E8) : 𝓕 (fun x : E8 => (b x : ℂ)) ξ = -(b ξ : ℂ) :=
  fourier_b ξ

example : a 0 = 8640 / π :=
  a_zero

example : b 0 = 0 :=
  b_zero

example : magicFunction 0 = 1 :=
  magicFunction_zero

example : 𝓕 (fun x : E8 => (magicFunction x : ℂ)) 0 = 1 :=
  fourier_magicFunction_zero

example (x : E8) (hx : Real.sqrt 2 ≤ ‖x‖) : magicFunction x ≤ 0 :=
  magicFunction_nonpos_of_sqrt_two_le hx

example (ξ : E8) :
    (𝓕 (fun x : E8 => (magicFunction x : ℂ)) ξ).im = 0 ∧
      0 ≤ (𝓕 (fun x : E8 => (magicFunction x : ℂ)) ξ).re :=
  ⟨fourier_magicFunction_im_eq_zero ξ, fourier_magicFunction_re_nonneg ξ⟩

example :
    ∃ f : SchwartzMap E8 ℝ,
      (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ f 0 = 1 ∧ 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧
        (∀ x, Real.sqrt 2 ≤ ‖x‖ → f x ≤ 0) ∧
        ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re :=
  exists_cohnElkiesFunction_dimEight

/-! ### Axiom audit (`#print axioms`) on every main theorem -/

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.jacobi_abstruse_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jacobi_abstruse_identity

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.E₄_eq_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms E₄_eq_theta

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.E₆_eq_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms E₆_eq_theta

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.discriminant_eq_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discriminant_eq_theta

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.z_sq_mul_phi0_S_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms z_sq_mul_phi0_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.phi0_S_second_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phi0_S_second_diff

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.psiT_sub_psiS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms psiT_sub_psiS

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.discriminant_mul_psiS_sub_phiM4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discriminant_mul_psiS_sub_phiM4

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.a_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a_radial

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fourier_a

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.b_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms b_radial

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fourier_b

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.a_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.b_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms b_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.a_eq_laplace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a_eq_laplace

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.b_eq_laplace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms b_eq_laplace

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.a_eq_zero_of_norm_sq_eq_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a_eq_zero_of_norm_sq_eq_two_mul

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.b_eq_zero_of_norm_sq_eq_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms b_eq_zero_of_norm_sq_eq_two_mul

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.hasDerivAt_radial_a_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_radial_a_eq_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.hasDerivAt_radial_b_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_radial_b_eq_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.magicFunction_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magicFunction_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_magicFunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_magicFunction

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_magicFunction_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_magicFunction_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_magicFunction_eq_laplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_magicFunction_eq_laplace

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.magicFunction_nonpos_of_sqrt_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magicFunction_nonpos_of_sqrt_two_le

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_magicFunction_im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_magicFunction_im_eq_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.fourier_magicFunction_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_magicFunction_re_nonneg

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimEight.exists_cohnElkiesFunction_dimEight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cohnElkiesFunction_dimEight

end MathlibExtTest.Analysis.Fourier.ViazovskaDimEightEigenfuncs
