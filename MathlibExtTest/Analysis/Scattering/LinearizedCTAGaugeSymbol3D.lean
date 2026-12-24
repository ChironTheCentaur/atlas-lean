/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D

set_option autoImplicit false

/-! # Tests for `LinearizedCTAGaugeSymbol3D`

Checks of the gauge symbol and its kernel, and axiom guards.
-/

open MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D

/-- The background itself has zero symbol in every direction. -/
example (φ : ℝ) : symAt 1 (zetaAt 1 (Real.cos φ) (Real.sin φ)) (bgMat 1) = 0 :=
  ((symAt_eq_zero_iff (E := 1) (Einv := 1) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [bgMat])).2 ⟨1, by simp⟩) φ

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D.gaugeSymbol_jet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D.gaugeSymbol_jet

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D.symAt_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D.symAt_eq_zero_iff
