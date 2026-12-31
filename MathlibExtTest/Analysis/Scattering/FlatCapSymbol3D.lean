/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FlatCapSymbol3D

/-!
# Tests for `FlatCapSymbol3D`
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D

/-! ## Smoke tests -/

/-- The bound of `exists_cutoff_symbol` is not a statement about the zero cut-off: for `ψ = 0` the
symbol is `0`, which is not at least `c / (1 + τ² + |ξ|²)` for any `c > 0`. -/
example (c : ℝ) (hc : 0 < c) : ¬ ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤
    (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (capKer (fun _ => 0) τ v : ℂ)).re := by
  intro h
  have h1 := h 0 0
  simp only [capKer, profM, zero_mul, Complex.ofReal_zero, integral_zero, Complex.zero_re,
    zero_div, mul_zero, norm_zero] at h1
  norm_num at h1
  linarith

/-- The cut-off of `exists_cutoff_symbol` is positive somewhere. -/
example : ∃ (S c : ℝ) (ψ : ℝ → ℝ), 1 ≤ S ∧ 0 < c ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧ (∃ l, 0 < ψ l) ∧
    ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤
      (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (capKer ψ τ v : ℂ)).re := by
  obtain ⟨S, c, ε, ψ, g₁, g₂, g₃, hS, hc, -, -, hb, h0, -, h⟩ := exists_cutoff_symbol
  refine ⟨S, c, ψ, hS, hc, h0, ?_, h⟩
  by_contra hn
  have hz : ψ = fun _ => 0 :=
    funext fun l => le_antisymm (not_lt.1 fun hl => hn ⟨l, hl⟩) (hb l).1
  have h1 := h 0 0
  simp only [hz, capKer, profM, zero_mul, Complex.ofReal_zero, integral_zero, Complex.zero_re,
    zero_div, mul_zero, norm_zero] at h1
  norm_num at h1
  linarith

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.norm_fourier_radK_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_fourier_radK_le

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.GaussProfile.norm_symbol_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussProfile.norm_symbol_le

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.exists_even_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_even_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.gaussProfile_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gaussProfile_exp

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.gauss_symbol' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gauss_symbol

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.mixSym_integral_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixSym_integral_lower

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapSymbol3D.exists_cutoff_symbol' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cutoff_symbol
