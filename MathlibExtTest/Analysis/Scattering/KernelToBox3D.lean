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

/-- Pin of `N`'s definition (00:15Z/00:25Z/00:50Z, model velocity): own-bend Gaussian times the cut
`ζ(x λ² / (4κ))`, Lebesgue `dλ dθ` over `ℝ × (-π, π)`. -/
example (F S : ℝ) (χ ζ : ℝ → ℝ) (xf : E3 → ℝ) (κ : E3 → ℝ → ℝ) (p : E3 → ℝ → ℝ → ℂ)
    (b : E3 → ℝ → ℝ → ℂ) (z : E3) :
    normalFn F S χ ζ xf κ p b z =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ l : ℝ,
        (((∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ z θ))) / (2 * κ z θ) *
          Real.exp (-F * l ^ 2 / (2 * κ z θ)) * ζ (xf z * l ^ 2 / (4 * κ z θ)) : ℝ) *
          b z l θ : ℂ) • p z l θ := rfl

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.normalFn_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalFn_zero

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.normalFnW_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalFnW_zero

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.normalFnChiSq_eq_normalFnW' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalFnChiSq_eq_normalFnW

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeight_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownBendWeight_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.frozen_exponent_split' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_exponent_split

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.frozen_exponent_sheet' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_exponent_sheet

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeightCut_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownBendWeightCut_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeightCut_eq_of_shallow' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownBendWeightCut_eq_of_shallow

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeightCut_zero_height' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownBendWeightCut_zero_height

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeightCut_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownBendWeightCut_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.steep_launch_leak_control' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steep_launch_leak_control

/-- info: 'MathlibExt.Analysis.Scattering.KernelToBox3D.sphereFormFactor_mul' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sphereFormFactor_mul

end MathlibExtTest.KernelToBox3D
