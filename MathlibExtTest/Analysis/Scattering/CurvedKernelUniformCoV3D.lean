/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D`
-/

open MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D

/-- `Wrev` is an involution. -/
example (W : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : Wrev (Wrev W) = W := by
  funext p; simp [Wrev]

/-- `patch` on a one-element list picks the function on its set. -/
example (A : Set ℕ) (f d : ℕ → ℕ) (x : ℕ) (hx : x ∈ A) :
    patch (fun _ : Unit => A) (fun _ => f) d [()] x = f x :=
  patch_eq _ ⟨(), by simp, hx⟩ fun _ _ _ => rfl

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.normalKernelCoV' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalKernelCoV

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.integral_scatTime' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_scatTime

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.normalKernelCoV_C2' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalKernelCoV_C2

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.dy_sub_id' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dy_sub_id

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.measurable_indicator_curvedKernel' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measurable_indicator_curvedKernel

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.expMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms expMap_smul

/-- info: 'MathlibExt.Analysis.Scattering.CurvedKernelUniformCoV3D.frameAffineFreeze' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frameAffineFreeze
