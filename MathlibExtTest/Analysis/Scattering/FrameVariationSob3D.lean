/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrameVariationSob3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrameVariationSob3D`
-/

open MathlibExt.Analysis.Scattering.FrameVariationSob3D
open MathlibExt.Analysis.Scattering.FrameVariationKN3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The zero symbol has size `0` at every scale `R > 0` (non-vacuity of `SymbolScale`). -/
example (R C : ℝ) (hR : 0 < R) : SymbolScale (fun _ _ : E3 => (0 : ℂ)) R 0 C := by
  refine ⟨hR, continuous_const, fun k => ?_, fun _ _ _ => rfl, fun _ => contDiff_const,
    fun ν Z n _ => ?_⟩
  · have : (Function.uncurry fun Z ν => dirD k (fun _ : E3 => (0 : ℂ)) Z) =
        fun _ : E3 × E3 => (0 : ℂ) := by
      funext p; simp [dirD, Function.uncurry_def]
    rw [this]; exact continuous_const
  · simp

/-- `K ≥ 0`. -/
example : 0 ≤ knScaleConst := knScaleConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationSob3D.SymbolScale.h1_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SymbolScale.h1_bounds

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationSob3D.SymbolScale.lintegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SymbolScale.lintegral_le

/--
info: 'MathlibExt.Analysis.Scattering.FrameVariationSob3D.lintegral_knWs_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_knWs_fourier_le
