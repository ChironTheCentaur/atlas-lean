/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensor3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTATensor3D`

Checks of the symbol and axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensor3D

/-- The symbol sees `h`: for `h = 1`, `f = 0`, `μ = 0` it is `1`. -/
example (φ : ℝ) (x : R3) :
    raySymbol (fun _ => 0) (matC (axialPert (fun _ => 0) (fun _ => 0) (fun _ => 1))) φ x = 1 := by
  rw [raySymbol_axialPert]; simp

/-- A multiple of the background has zero symbol. -/
example (μ : R2 → ℝ) (f : R3 → ℝ) (φ : ℝ) (x : R3) :
    raySymbol μ (matC (axialPert μ f (fun _ => 0))) φ x = 0 := by
  rw [raySymbol_axialPert]; simp

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.exists_zeroDataDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.exists_zeroDataDiff

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.attenuated_tensor_ray_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.attenuated_tensor_ray_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.linearized_axial_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.linearized_axial_injective

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.attenuated_tensor_ray_eq_zero_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.attenuated_tensor_ray_eq_zero_witness

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.linearized_axial_injective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.linearized_axial_injective_witness
