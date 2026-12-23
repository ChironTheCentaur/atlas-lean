/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D

/-! Tests: the interior problem of planar CT is not uniquely solvable. -/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.IntegralGeometry.InteriorTomography2D

open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform
open MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D
open scoped ContDiff

/-- With region of interest of radius `1/2`, a nonzero smooth function supported in the unit
disc is invisible to every line meeting the region of interest. -/
example : ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧ (∀ x : ℝ × ℝ, 1 < x.1 ^ 2 + x.2 ^ 2 → f x = 0) ∧
    f (0, 0) ≠ 0 ∧ ∀ p θ : ℝ, |p| < 1 / 2 → radon f (p, θ) = 0 :=
  interior_problem_nonuniqueness (by norm_num) (by norm_num)


/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D.interior_problem_nonuniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interior_problem_nonuniqueness

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D.interior_problem_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interior_problem_not_injective

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D.radon_interiorKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radon_interiorKernel

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D.interiorKernel_zero_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interiorKernel_zero_ne

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D.contDiff_interiorKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_interiorKernel


end MathlibExtTest.Analysis.IntegralGeometry.InteriorTomography2D
