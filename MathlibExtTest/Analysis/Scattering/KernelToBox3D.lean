/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KernelToBox3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KernelToBox3D`
-/

namespace MathlibExtTest.KernelToBox3D

open MeasureTheory MathlibExt.Analysis.Scattering.KernelToBox3D

/-- The box map moves the normal coordinate by `t²` and the tangential ones by `t`. -/
example (t : ℝ) (c Z : E3) :
    boxMap t c Z 0 = c 0 + t ^ 2 * Z 0 ∧ boxMap t c Z 1 = c 1 + t * Z 1 := by
  refine ⟨?_, ?_⟩ <;> simp [boxMap_eq, boxScale]

/-- Control: the Jacobian is `t⁴`, not the isotropic `t³`, as soon as `t ≠ 1`. -/
example : LinearMap.det (boxLin 2) ≠ (2 : ℝ) ^ 3 := by
  rw [det_boxLin]; norm_num

/-- The pull-back of the zero kernel is zero (sanity). -/
example (t : ℝ) (c Z : E3) (u : E3 → ℝ) :
    ∫ Y, t ^ 4 * (fun _ _ => (0 : ℝ)) (boxMap t c Z) (boxMap t c Y) * u (boxMap t c Y) = 0 := by
  simp

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.det_boxLin' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms det_boxLin

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.integral_comp_boxLin' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_comp_boxLin

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.integral_boxMap' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_boxMap

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.integral_kernel_boxMap' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_kernel_boxMap

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.boxMap_sub' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boxMap_sub

/-- Pin of `N`'s definition: `χ²` (not `χ`), Lebesgue `dλ dθ` over `ℝ × (-π, π)`. -/
example (χ : ℝ → ℝ) (p : E3 → ℝ → ℝ → ℂ) (b : E3 → ℝ → ℝ → ℂ) (z : E3) :
    normalFn χ p b z =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ l : ℝ, ((χ l ^ 2 : ℝ) * b z l θ : ℂ) • p z l θ := rfl

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.normalFn_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalFn_zero

end MathlibExtTest.KernelToBox3D
