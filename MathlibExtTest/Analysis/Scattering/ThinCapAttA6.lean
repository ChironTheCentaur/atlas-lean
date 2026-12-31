/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttA6

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttA6`

The counting identity and the coordinate inner product on small cases, and axiom guards on `WA6`
and its lemmas.
-/

open MathlibExt.Analysis.Scattering.ThinCapAttA6
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-- `Σᵢ Σⱼ (aᵢ + aⱼ)` for `N = 2` is `4 (a₀ + a₁)`. -/
example (a : Fin 2 → ℝ) : ∑ i, ∑ j, (a i + a j) = 4 * (a 0 + a 1) := by
  rw [sum_sum_add, Fin.sum_univ_two]; push_cast; ring

/-- The inner product of `ℝ²` in coordinates. -/
example (x y : Vec 2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [inner_eq_sum, Fin.sum_univ_two]

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA6.wa6' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wa6

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA6.integral_diff_kernel₂' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_diff_kernel₂

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA6.integrable_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_flat

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA6.component_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms component_test
