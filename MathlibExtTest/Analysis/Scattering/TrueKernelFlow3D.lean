/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueKernelFlow3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TrueKernelFlow3D`
-/

open MeasureTheory MathlibExt.Analysis.Scattering.TrueKernelFlow3D

/-- The model flow is a flow: two steps compose to one. -/
example (a₁ a₂ b s t : ℝ) (m : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    modelFlow a₁ a₂ b s (modelFlow a₁ a₂ b t m) = modelFlow a₁ a₂ b (t + s) m :=
  modelFlow_add a₁ a₂ b s t m

/-- The pair substitution applied to the model flow family. -/
example (a₁ a₂ b : ℝ) (χ : ℝ → ℝ) {Q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ → ℝ → ENNReal}
    (hQ : Measurable (fun p : (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) × ℝ × ℝ => Q p.1 p.2.1 p.2.2)) :
    ∫⁻ m, ∫⁻ t, ∫⁻ t', Q (modelFlow a₁ a₂ b t m) (t' - t) t ∂volume ∂volume
        ∂(modelFlowFamily a₁ a₂ b χ).μ =
      ∫⁻ n, ∫⁻ τ, ∫⁻ t, Q n τ t ∂volume ∂volume ∂(modelFlowFamily a₁ a₂ b χ).μ :=
  (modelFlowFamily a₁ a₂ b χ).lintegral_pair hQ

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelFlow3D.lintegral_flow_pair' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_flow_pair

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelFlow3D.measurePreserving_modelFlow' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_modelFlow

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelFlow3D.modelFlowFamily' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms modelFlowFamily

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelFlow3D.FlowCurveFamily.integral_weight_sq_norm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FlowCurveFamily.integral_weight_sq_norm

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelFlow3D.FlowCurveFamily.bfIntegrand_Φ_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FlowCurveFamily.bfIntegrand_Φ_self

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelFlow3D.FlowCurveFamily.BFform_eq_μ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FlowCurveFamily.BFform_eq_μ
