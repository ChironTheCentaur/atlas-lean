/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter Topology
open scoped SchwartzMap ENNReal NNReal LineDeriv
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D

/-! Statement freeze and axiom audit for UnboundedMagneticCutSix3D. -/

/-- `eLpNorm_fderiv_mul_le`, as stated. -/
example (η u : 𝓢(R3, ℂ)) :
    eLpNorm (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) 2 volume ≤
      ∑ i, eLpNorm (fun x => (∂_{unitE i} η : 𝓢(R3, ℂ)) x * u x) 2 volume := by
  apply eLpNorm_fderiv_mul_le <;> assumption

/-- `eLpNorm_cut_six_le`, as stated. -/
example (η : 𝓢(R3, ℂ)) (hηc : HasCompactSupport ⇑η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ : HabXDotSp τ F,
        eLpNorm (fun x => η x * Φ ψ x) 6 volume ≤ ENNReal.ofReal (C * Real.sqrt τ * ‖ψ‖) := by
  apply eLpNorm_cut_six_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D.eLpNorm_fderiv_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fderiv_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D.eLpNorm_cut_six_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_cut_six_le

