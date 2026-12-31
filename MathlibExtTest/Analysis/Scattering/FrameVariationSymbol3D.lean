/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrameVariationSymbol3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrameVariationSymbol3D`
-/

open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D

/-- At `a = 1` the frame factor is the identity. -/
example (i : Fin 6) : frameDiag 1 i = 1 := by
  fin_cases i <;> simp [frameDiag]

/-- The weight parameter is not moved by the frame change. -/
example (a : ℝ) (q : Fin 5 → ℝ) : frameParam a q 1 = q 1 := frameParam_weight a q

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationSymbol3D.scatNormalMatSym_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatNormalMatSym_frame

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationSymbol3D.symP_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms symP_frame

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationSymbol3D.rayVec_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayVec_frame
