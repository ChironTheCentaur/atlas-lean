/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D`
-/

open MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/--
info: 'MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D.inner_householderR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_householderR

/--
info: 'MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D.inner_householderR_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_householderR_unit

/--
info: 'MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D.sq_sum_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_sum_three_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D.h1_component_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1_component_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D.exists_test_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_test_pos

/--
info: 'MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D.vecLensCapCoercivity_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecLensCapCoercivity_euclid

/-- For a unit `v`, `P_v` preserves the inner product: here `v = e₀`. -/
example (a b : E3) :
    inner ℝ (householderR (EuclideanSpace.single 0 1) a)
      (householderR (EuclideanSpace.single 0 1) b) =
      ∑ i, a i * b i :=
  inner_householderR_unit (by simp) a b

/-- Non-vacuity: the headline applies to a concrete cap (`R = r = 1`, `x₀ = e₀`, `d = 0`,
`r₀ = 0`, `η = 1/2`). -/
example : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c := by
  obtain ⟨_, _, h₀, c, _, _, hh₀, hc, -⟩ := vecLensCapCoercivity_euclid (R := 1) (r := 1)
    (r₀ := 0) (d := 0) (η := 1 / 2) (x₀ := EuclideanSpace.single 0 1) one_pos le_rfl
    (by simp) le_rfl le_rfl (by norm_num)
  exact ⟨h₀, c, hh₀, hc⟩
