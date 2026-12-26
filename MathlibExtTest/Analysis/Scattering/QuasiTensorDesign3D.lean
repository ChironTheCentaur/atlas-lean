/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorDesign3D

/-!
# Tests for the exponentials and the eight-triple design of the tensor line (rung R4)

Axiom guards for the main results of `QuasiTensorExp3D` and `QuasiTensorDesign3D`.
-/

open Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.tTrilinC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tTrilinC_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.integral_kerT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kerT

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.lemmaPCT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPCT

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.split_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms split_null

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.exists_split_etaT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_split_etaT

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.designT_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms designT_frame

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.designT_std' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms designT_std


/-- The eight values only see `ζ₀ᵀ S η`, split into the even and odd parts. -/
example (S : Fin 3 → Fin 3 → ℂ) (ρ : ℝ) (k : Fin 4) :
    mT S ρ false k - mT S ρ true k = 2 * Complex.I * ρ * oT S (wT k) := mT_sub S ρ k
