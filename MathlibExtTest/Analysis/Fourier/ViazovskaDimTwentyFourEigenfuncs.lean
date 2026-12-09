/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs

namespace MathlibExtTest.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs

open FourierTransform Real
open MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour

/-! ### Concrete checks on dimension-24 Fourier `±1` eigenfunctions and magic function -/

example (ξ : E24) : 𝓕 (fun x : E24 => (a24 x : ℂ)) ξ = (a24 ξ : ℂ) :=
  fourier_a24 ξ

example (ξ : E24) : 𝓕 (fun x : E24 => (b24 x : ℂ)) ξ = -(b24 ξ : ℂ) :=
  fourier_b24 ξ

example : a24 0 = 113218560 / π :=
  a24_zero

example : b24 0 = 0 :=
  b24_zero

example : magicFunction24 0 = 1 :=
  magicFunction24_zero

example : 𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) 0 = 1 :=
  fourier_magicFunction24_zero

example (x : E24) (hx : 2 ≤ ‖x‖) : magicFunction24 x ≤ 0 :=
  magicFunction24_nonpos_of_two_le hx

example (ξ : E24) :
    (𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ).im = 0 ∧
      0 ≤ (𝓕 (fun x : E24 => (magicFunction24 x : ℂ)) ξ).re :=
  ⟨fourier_magicFunction24_im_eq_zero ξ, fourier_magicFunction24_re_nonneg ξ⟩

example :
    ∃ f : SchwartzMap E24 ℝ,
      (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ f 0 = 1 ∧ 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧
        (∀ x, (2 : ℝ) ≤ ‖x‖ → f x ≤ 0) ∧
        ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re :=
  exists_cohnElkiesFunction_dimTwentyFour

/-! ### Axiom audit (`#print axioms`) on main theorems -/

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.fourier_a24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_a24

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.fourier_b24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_b24

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.a24_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a24_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.b24_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms b24_zero

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.magicFunction24_nonpos_of_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magicFunction24_nonpos_of_two_le

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.fourier_magicFunction24_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_magicFunction24_re_nonneg

/--
info: 'MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.exists_cohnElkiesFunction_dimTwentyFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cohnElkiesFunction_dimTwentyFour

end MathlibExtTest.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs
