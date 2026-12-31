/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D

/-!
# Tests for `FlatTensorCapGauge3D`
-/

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D

namespace MathlibExtTest.Analysis.Scattering.FlatTensorCapGauge3D

/-! ## Smoke tests -/

/-- The refutation on an explicit lens cap that touches the outer sphere: `r₀ = 1/4`, `R = 1`,
`x₀ = e₂`, `d = 1`, `η = 1/2`. Here `2 d r > η`, so the cap is a lens and not a shell. -/
example : ¬ GaugedTensorLensCapCoercivity euclid3D (fun _ _ _ => 0) (1 / 4) 1
    (EuclideanSpace.single 2 1) 1 1 (1 / 2) :=
  not_gaugedTensorLensCapCoercivity (by norm_num) zero_le_one (by simp) le_rfl (by norm_num)
    (by norm_num)

/-- The refutation on a concentric shell, `d = 0`. -/
example : ¬ GaugedTensorLensCapCoercivity euclid3D (fun _ _ _ => 0) (1 / 4) 1
    (EuclideanSpace.single 2 1) 0 1 (1 / 2) :=
  not_gaugedTensorLensCapCoercivity (by norm_num) le_rfl (by simp) le_rfl (by norm_num)
    (by norm_num)

/-- The field is not `0` at `e₀`. -/
example : twist (EuclideanSpace.single 0 1) 0 1 = 1 := by simp [twist, rot]

/-- The class of the normal gauge is not trivial: on the axis `x₀ = e₂` it contains
`(e₂ × z) ⊗ (e₂ × z)`, which is not `0`. -/
example (d : ℝ) : IsNormalGauge (EuclideanSpace.single 2 1) d (fun z i j => rot z i * rot z j) ∧
    rot (EuclideanSpace.single 0 1) 1 * rot (EuclideanSpace.single 0 1) 1 ≠ 0 := by
  refine ⟨fun z => ⟨fun i j => mul_comm _ _, fun i => ?_⟩, by simp [rot]⟩
  simp [Fin.sum_univ_three, rot]
  ring

/-- `twist` is not in the normal gauge. -/
example (d : ℝ) : ¬ IsNormalGauge (EuclideanSpace.single 2 1) d twist := fun h => by
  have := (h (EuclideanSpace.single 0 1)).2 1
  simp [twist, rot] at this

/-- The outer condition in `eq_zero_of_symGrad_normal` cannot be dropped: a constant field has
symmetrised gradient `0`. -/
example (z : E3) (i j : Fin 3) : symGrad (fun _ => EuclideanSpace.single 0 1) z i j = 0 := by
  simp [symGrad]

/-- The refuting field is symmetric, so the symmetry condition on the estimates does not remove it,
while the planted skew array of #1585's twin is not symmetric. -/
example : IsSymmTField (capTwist (EuclideanSpace.single 2 1) 1 1 (1 / 2)) :=
  isSymmTField_capTwist

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.isSymmTField_capTwist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSymmTField_capTwist

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.tensorLensCapInjectivity_of_coercivityOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensorLensCapInjectivity_of_coercivityOn

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.div_twist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms div_twist

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.integral_capTwist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_capTwist

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.isCapSolenoidal_capTwist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCapSolenoidal_capTwist

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.abs_capTwist_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_capTwist_le

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.capTwist_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capTwist_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.not_tensorLensCapCoercivityOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_tensorLensCapCoercivityOn

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.not_gaugedTensorLensCapCoercivity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_gaugedTensorLensCapCoercivity

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.symGrad_normal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symGrad_normal

/-- info: 'MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D.eq_zero_of_symGrad_normal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_symGrad_normal

end MathlibExtTest.Analysis.Scattering.FlatTensorCapGauge3D
