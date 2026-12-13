/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation

/-! Tests for `MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation`. -/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.InnerProductSpace.BergerCoburnRefutation

open MeasureTheory
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation

/-- The counterexample symbol is measurable, admissible, Toeplitz-bounded, with unbounded heat
transform. -/
example :
    Measurable counterSymbol ∧
      (∀ a, Integrable (fun z => ‖counterSymbol z * coherent a z‖ ^ 2) fockMeasure) ∧
      ToeplitzBounded counterSymbol ∧
      ¬ ∃ M : ℝ, ∀ z, ‖heatTransform counterSymbol z‖ ≤ M :=
  ⟨measurable_counterSymbol, integrable_counterSymbol_mul_coherent_sq,
    toeplitzBounded_counterSymbol, not_bounded_heatTransform_counterSymbol⟩

/-- Quantitative growth of the heat transform at the centers `a_N`. -/
example (N : ℕ) : ((N : ℝ) + 1) / 2 ≤ ‖heatTransform counterSymbol (centerPt N)‖ :=
  half_succ_le_norm_heatTransform_counterSymbol N

/-- The Berger–Coburn conjecture is refuted. -/
example :
    ¬ ∀ g : ℂ → ℂ, Measurable g →
        (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) →
        (ToeplitzBounded g ↔ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M) :=
  conjecture_refuted

#print axioms tendsto_blockSymbol_cocompact
#print axioms exists_cutoff_radius
#print axioms norm_integral_truncBlock_combo_le
#print axioms norm_integral_truncBlock_sub_combo_le
#print axioms one_sub_le_norm_heatTransform_truncBlock
#print axioms norm_heatTransform_truncBlock_le
#print axioms measurable_counterSymbol
#print axioms integrable_counterSymbol_mul_coherent_sq
#print axioms toeplitzBounded_counterSymbol
#print axioms half_succ_le_norm_heatTransform_counterSymbol
#print axioms not_bounded_heatTransform_counterSymbol
#print axioms bergerCoburn_counterexample
#print axioms conjecture_refuted

end MathlibExtTest.Analysis.InnerProductSpace.BergerCoburnRefutation
