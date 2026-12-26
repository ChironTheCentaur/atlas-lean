/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D

open MeasureTheory
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D

/-! Statement freeze and axiom audit for MS6c-2b (third piece). -/

example (χ : 𝓢(R3, ℂ)) (hχc : HasCompactSupport ⇑χ) (m : R3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ : HabXDotSp τ F,
        eLpNorm (fun x => χ x * DΦ m ψ x) 2 volume ≤
          ENNReal.ofReal (C * Real.sqrt τ * ‖ψ‖) :=
  eLpNorm_cut_DPhi_le χ hχc m

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D.eLpNorm_cut_DPhi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_cut_DPhi_le
