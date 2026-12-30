/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D`
-/

open MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D
open Real

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D.normSq_mom0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_mom0

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D.BendBounds.tanG_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tanG_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D.BendBounds.tangentBpSymbol_one_eq_wt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tangentBpSymbol_one_eq_wt

/-- At `ξ₃ = 0` the weight's prefactor is `2π`. -/
example : (1 - 2 * π * Complex.I * (0 : ℝ) : ℂ) = 1 := by simp

example : tW 1 0 = 2 := by simp [tW]
