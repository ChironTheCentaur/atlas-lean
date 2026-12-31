/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D`
-/

open MeasureTheory
open MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D

/-- The kernel-form change of variables for the identity map on `ℝ` (Jacobian `1`). -/
example (S : Set ℝ) (hS : MeasurableSet S) (w : ℝ → ENNReal) :
    ∫⁻ q in S, w q =
      ∫⁻ y in id '' S, w (id y) / ENNReal.ofReal |(ContinuousLinearMap.id ℝ ℝ).det| :=
  setLIntegral_eq_image_div volume hS (fun q _ => hasFDerivWithinAt_id q S)
    (Set.injOn_id S) (fun _ _ => rfl) (fun _ _ => by simp) w

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D.lintegral_μ_eq_endpoint' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_μ_eq_endpoint

/-- info: 'MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D.measurePreserving_unpack3' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_unpack3
