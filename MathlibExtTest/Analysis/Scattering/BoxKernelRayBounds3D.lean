/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D`
-/

namespace MathlibExtTest.BoxKernelRayBounds3D

open MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Control: with a zero remainder (`E ≡ 0`, `C = 0`) the constant is `0`. -/
example (M : E3 × E3 → ℝ) (hMs : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 M p)
    (hM : ∀ p : E3 × E3, p.1 ≠ p.2 → |M p| * 0 ≤ 1 * Real.exp (-(2 * 1 * ‖p.1 - p.2‖)))
    (hDM : ∀ p : E3 × E3, p.1 ≠ p.2 →
      ‖fderiv ℝ M p‖ * 0 ≤ 1 * Real.exp (-(2 * 1 * ‖p.1 - p.2‖)) * (1 + ‖p.1 - p.2‖⁻¹)) :
    ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ (numer M (fun _ => 0)) p‖ ≤
      1 * 0 * 1 * (2 + 1⁻¹) * Real.exp (-(1 / 2 * ‖p.1 - p.2‖)) :=
  (ray_bounds_of_factor (w := fun _ => 0) zero_le_one le_rfl zero_le_one one_pos hMs
    (fun _ _ => contDiffAt_const) hM hDM (fun _ _ => by simp) (fun _ _ => by simp)).2.2.2.2.2.2

/-- info:
'MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D.ray_bounds_of_factor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ray_bounds_of_factor

/-- info:
'MathlibExt.Analysis.Scattering.BoxKernelRayBounds3D.numer_ray_discontinuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms numer_ray_discontinuous

end MathlibExtTest.BoxKernelRayBounds3D
