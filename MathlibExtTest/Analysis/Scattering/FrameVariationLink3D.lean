/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrameVariationLink3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrameVariationLink3D`
-/

open MathlibExt.Analysis.Scattering.FrameVariationLink3D
open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The frame map has determinant `a⁴`. -/
example (a : ℝ) : LinearMap.det (frameFreqL a) = a ^ 4 := det_frameFreqL a

/-- At `a = 1` the frame map is the identity. -/
example (x : E3) : frameFreq 1 x = x := by
  ext k; fin_cases k <;> simp [frameFreq]

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationLink3D.eFrameOp_eq_knOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eFrameOp_eq_knOp

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationLink3D.fourier_frameKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_frameKernel
