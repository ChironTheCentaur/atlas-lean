/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D`
-/

open MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open Real

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.integrable_symbolIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_symbolIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.tensorSymbol_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorSymbol_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.tensorSymbol_one_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorSymbol_one_pos

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.tensorSymbol_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorSymbol_self_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.tensorPair_symProd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorPair_symProd

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.frobSq_symProd_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_symProd_ge

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.integral_lineWeight_linePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_lineWeight_linePhase

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.symProd_normalGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symProd_normalGauge

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.eq_zero_of_symProd_normalGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_symProd_normalGauge

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.tensorSymbol_symProd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorSymbol_symProd_le

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.tensorSymbol_symProd_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorSymbol_symProd_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.Sym2TensorFrozenNormalSymbol3D.not_uniform_order_neg_one_normalGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_uniform_order_neg_one_normalGauge

/-! ## Smoke tests -/

/-- The headline at `λ = 1`. -/
example : ¬ ∃ c > 0, ∀ ξ : E3, ∀ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm → IsNormalGauge H →
    c * frobSq H / √(1 + π ^ 2 * ‖ξ‖ ^ 2) ≤ tensorSymbol 1 ξ H H :=
  not_uniform_order_neg_one_normalGauge one_pos

/-- The potential-mode bound at a NORMAL frequency `ξ = (0, 0, 5)` (the spec's choice). -/
example (w : E3) : tensorSymbol 1 !₂[0, 0, 5] (symProd !₂[0, 0, 5] w) (symProd !₂[0, 0, 5] w) ≤
    4 * √2 * √1 / Real.exp 1 * ‖w‖ ^ 2 :=
  tensorSymbol_symProd_le one_pos _ w

/-! ## Controls -/

/-- Control: the normal-gauge predicate is not trivially true. At the normal frequency
`ξ = e₃`, the potential mode `e₃ ⊙ e₁` is NOT in the normal gauge. -/
example : ¬ IsNormalGauge (symProd !₂[0, 0, 1] !₂[1, 0, 0]) := by
  intro h
  have := h 0
  simp [symProd] at this

/-- Control: a tangential potential mode is in the normal gauge and is nonzero, so the headline's
witness class is not empty. -/
example : IsNormalGauge (symProd !₂[1, 0, 0] !₂[0, 1, 0]) ∧
    frobSq (symProd !₂[1, 0, 0] !₂[0, 1, 0]) ≠ 0 := by
  refine ⟨symProd_normalGauge (by simp) (by simp), ?_⟩
  simp [frobSq, symProd, Fin.sum_univ_three]

/-- The symbol is genuinely positive somewhere (not a junk `0` integral). -/
example : 0 < tensorSymbol 1 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 := tensorSymbol_one_pos one_pos
