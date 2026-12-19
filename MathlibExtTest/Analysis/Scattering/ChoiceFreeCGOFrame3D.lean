/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-!
# Choice-Free 3D CGO Orthonormal Frame: API & Axiom Checks

Verifies the explicit algebraic frame `cgoFrame` of
`MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D` (normalized `ξ`, a projected coordinate
axis, and their cross product, packaged through `OrthonormalBasis.ofRepr`), its helper lemmas,
and the downstream CGO wavevectors `cgoVec1` and `cgoVec2`, and confirms they depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ChoiceFreeCGOFrame3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open scoped RealInnerProductSpace

/-! ### Axiom checks -/

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrame

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoFrame_inner_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrame_inner_zero

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoFrame_inner_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrame_inner_one

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoFrame_inner_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrame_inner_two

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.exists_cgoFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cgoFrame

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoVec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoVec1

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoFrame_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrame_zero

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoFrame_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrame_of_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cross3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross3

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_eq_coords3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_coords3

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cross3_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cross3_left

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cross3_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cross3_right

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cross3_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cross3_self

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cross3_gram_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross3_gram_smul

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrame_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrame_expansion

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_self_eq_pairFrame_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_self_eq_pairFrame_sq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrameRepr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrameRepr

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrameRepr_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrameRepr_symm_apply

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrame

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrame_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrame_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrame_apply_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrame_apply_one

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.pairFrame_apply_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFrame_apply_two

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoUnit

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoRefAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRefAxis

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoPerpRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPerpRaw

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.cgoPerp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPerp

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cgoUnit_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoUnit_self

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cgoRefAxis_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoRefAxis_self

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cgoRefAxis_cgoUnit_sq_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoRefAxis_cgoUnit_sq_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cgoPerpRaw_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoPerpRaw_self

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.norm_cgoPerpRaw_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPerpRaw_pos

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cgoPerp_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoPerp_self

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_cgoUnit_cgoPerp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoUnit_cgoPerp

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D.inner_eq_norm_mul_inner_cgoUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_norm_mul_inner_cgoUnit

/-! ### API checks -/

/-- The explicit frame is an orthonormal family. -/
example (ξ : R3) : Orthonormal ℝ (cgoFrame ξ) := (cgoFrame ξ).orthonormal

/-- At `ξ = 0` the frame is the standard basis. -/
example : cgoFrame 0 = EuclideanSpace.basisFun (Fin 3) ℝ := cgoFrame_zero

/-- The first frame vector is aligned with `ξ`. -/
example (ξ : R3) : ⟪ξ, cgoFrame ξ 0⟫ = ‖ξ‖ := cgoFrame_inner_zero ξ

/-- The second and third frame vectors are orthogonal to `ξ`. -/
example (ξ : R3) : ⟪ξ, cgoFrame ξ 1⟫ = 0 ∧ ⟪ξ, cgoFrame ξ 2⟫ = 0 :=
  ⟨cgoFrame_inner_one ξ, cgoFrame_inner_two ξ⟩

/-- For `ξ ≠ 0` the first frame vector is the normalized `ξ`. -/
example (ξ : R3) (hξ : ξ ≠ 0) : cgoFrame ξ 0 = ‖ξ‖⁻¹ • ξ := by
  rw [cgoFrame_of_ne_zero hξ, pairFrame_apply_zero, cgoUnit]

/-- For `ξ ≠ 0` the third frame vector is the cross product of the first two. -/
example (ξ : R3) (hξ : ξ ≠ 0) : cgoFrame ξ 2 = cross3 (cgoFrame ξ 0) (cgoFrame ξ 1) := by
  rw [cgoFrame_of_ne_zero hξ, pairFrame_apply_two, pairFrame_apply_zero, pairFrame_apply_one]

/-- The existence statement is witnessed by the explicit frame. -/
example (ξ : R3) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, ⟪ξ, b 0⟫ = ‖ξ‖ ∧ ⟪ξ, b 1⟫ = 0 ∧ ⟪ξ, b 2⟫ = 0 :=
  exists_cgoFrame ξ

end MathlibExtTest.Analysis.Scattering.ChoiceFreeCGOFrame3D
