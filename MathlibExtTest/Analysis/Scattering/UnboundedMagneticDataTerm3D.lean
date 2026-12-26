/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

/-! Statement freeze and axiom audit for UnboundedMagneticDataTerm3D. -/

/-- `h1NormB_cgo_le`, as stated. -/
example (τ : ℝ) (F : HabFrame) {f : R3 → ℂ} {Df : Fin 3 → R3 → ℂ}
    (hf : MemLp f 2 μB) (hDf : ∀ j, MemLp (Df j) 2 μB) :
    h1NormB (cgoU τ F f) (cgoG τ F f Df) ≤ Real.exp |τ| *
      ((1 + 6 * |τ|) * (eLpNorm f 2 μB).toReal + ∑ j, (eLpNorm (Df j) 2 μB).toReal) := by
  apply h1NormB_cgo_le <;> assumption

/-- `exists_h1NormB_cgo_le`, as stated. -/
example :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ (a : 𝓢(R3, ℂ))
      (ψ : HabXDotSp τ F),
        h1NormB (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) ≤
          Real.exp τ * ((1 + 6 * τ) * ((eLpNorm a 2 μB).toReal + C / Real.sqrt τ * ‖ψ‖) +
            ∑ j, ((eLpNorm (fun x => pd j a x) 2 μB).toReal + C * Real.sqrt τ * ‖ψ‖)) := by
  apply exists_h1NormB_cgo_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D.h1NormB_cgo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1NormB_cgo_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D.exists_h1NormB_cgo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_h1NormB_cgo_le

