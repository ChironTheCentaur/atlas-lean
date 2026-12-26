/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

open MeasureTheory
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

/-! Statement freeze and axiom audit for MS6c-2b (first piece: `L²` realisation with `τ^{-1/2}`). -/

example (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ F : HabFrame,
      ∃ R : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3), ‖R‖ ≤ C / Real.sqrt τ ∧
        ∀ u, R (habEmbedDot τ F u) = (schwartzMul φ u).toLp 2 :=
  exists_habRealise_tau φ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D.exists_habRealise_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habRealise_tau
