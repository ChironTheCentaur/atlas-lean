/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapGlue3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapGlue3D`

Axiom guard, and the use: at `R' = R` the glue gives #1579's `CollarGradInjectivity` itself.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapGlue3D
open Set

/-- Per-cap conclusions with exits on `S_R` give #1579's named hypothesis. -/
example (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R : ℝ) (hr₀ : 0 < r₀)
    (hrR : r₀ < R)
    (hcap : ∀ r_c ∈ Ioc r₀ R, ∀ p : E3, ‖p‖ = r_c → ∃ (δ : ℝ) (U : Set E3), 0 < δ ∧
      δ ≤ r_c - r₀ ∧ IsOpen U ∧ p ∈ U ∧ PerCapVanishing g Dg DΦ₂ r₀ R r_c δ U) :
    CollarGradInjectivity g Dg DΦ₂ r₀ R :=
  (collarGradInjectivityExit_self g Dg DΦ₂ r₀ R).1 (v6 g Dg DΦ₂ r₀ R R hr₀ hrR le_rfl hcap)

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapGlue3D.v6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms v6
