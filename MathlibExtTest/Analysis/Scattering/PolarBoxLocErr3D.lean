/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PolarBoxLocErr3D

/-!
# Tests for `PolarBoxLocErr3D` (tensor rigidity 4f, C2-OPENS (i))
-/

namespace MathlibExtTest.Analysis.Scattering.PolarBoxLocErr3D

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

/-- The bend hypothesis is satisfiable: the round bend `a₁ = a₂ = 1`, `b = 0` has
`bendForm = 1` in every direction. -/
example (θ : ℝ) :
    MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm 1 1 0
      (Real.cos θ) (Real.sin θ) = 1 := by
  simp [MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm, Real.cos_sq_add_sin_sq]

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.cutOff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.cutOff

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.h1LocErr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.h1LocErr

end MathlibExtTest.Analysis.Scattering.PolarBoxLocErr3D
