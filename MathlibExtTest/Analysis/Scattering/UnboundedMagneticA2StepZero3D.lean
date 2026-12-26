/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2StepZero3D. -/

/-- `a2RepId_of_a2Rep`, as stated. -/
example {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < 2 - 3 / r) {f : R3 → ℂ} (hfm : Measurable f)
    (hfr : MemLp f (ENNReal.ofReal r) volume)
    (hf0 : ∀ x, x ∉ Metric.closedBall (0 : R3) (1 / 2) → f x = 0) :
    A2RepId f (a2RepD0 f) (fun j => a2RepD j f) := by
  apply a2RepId_of_a2Rep <;> assumption

/-- `u2Pair_a2Rep`, as stated. -/
example {f h0 D0 : R3 → ℂ} {g D : Fin 3 → R3 → ℂ} (hf : Integrable f)
    (hh0 : Integrable h0) (hD0 : Integrable D0) (hg : ∀ j, Integrable (g j))
    (hD : ∀ j, Integrable (D j)) (hid : A2RepId f D0 D) (u v : 𝓢(R3, ℂ)) :
    u2Pair (fun x => f x + h0 x) g u v =
      u2Pair (fun x => D0 x + h0 x) (fun j x => g j x + D j x) u v := by
  apply u2Pair_a2Rep <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D.a2RepId_of_a2Rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2RepId_of_a2Rep

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D.u2Pair_a2Rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms u2Pair_a2Rep

