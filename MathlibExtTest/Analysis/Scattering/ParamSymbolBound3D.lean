/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ParamSymbolBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ParamSymbolBound3D`
-/

open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
open MathlibExt.Analysis.Scattering.ParamSymbolBound3D

/-- The parameter set is not empty: `q = (1, 1, 1, 1, 0)` has bending form `cos² + sin² = 1`. -/
example : (![1, 1, 1, 1, 0] : Fin 5 → ℝ) ∈ paramSet (1 / 2) 2 (1 / 2) 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun θ => ?_⟩
  have h : bendForm 1 1 0 (Real.cos θ) (Real.sin θ) = 1 := by
    simp only [bendForm]; nlinarith [Real.cos_sq_add_sin_sq θ]
  simp only [Matrix.cons_val, h]
  norm_num

/-- The headline, instantiated: the zero cutoff on `[-1, 1]` and the set above. -/
example : ∃ C, ParamSymbolBound 1 (fun _ => 0) (paramSet (1 / 2) 2 (1 / 2) 2) C :=
  exists_paramSymbolBound one_pos continuous_const (by norm_num) (by norm_num) (by norm_num)

/--
info: 'MathlibExt.Analysis.Scattering.ParamSymbolBound3D.exists_paramSymbolBound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_paramSymbolBound

/--
info: 'MathlibExt.Analysis.Scattering.ParamSymbolBound3D.isOpen_paramSet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_paramSet

/--
info: 'MathlibExt.Analysis.Scattering.ParamSymbolBound3D.convex_paramSet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convex_paramSet

/--
info: 'MathlibExt.Analysis.Scattering.ParamSymbolBound3D.RrS_deriv_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RrS_deriv_le
