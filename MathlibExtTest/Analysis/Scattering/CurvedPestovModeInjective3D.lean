/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeInjective3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (NonTrappingOn)

/-- E2 statement, pinned: `ModeInjective` for `fibreProj` on a non-trapping convex `Ω`. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ Metric.closedBall 0 R) {T : ℝ}
    (hNT : NonTrappingOn hμ hR Ω T) : ModeInjective μ fibreProj Ω :=
  modeInjective_fibreProj hμ hR hΩo hΩc hΩR hNT

/-- `ModeInjective`, unfolded, pinned (curvature premise, `k ≥ 2`). -/
example (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) :
    ModeInjective μ proj Ω ↔
      ((∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0) →
        ∀ u, PestovAdmissible Ω u → ∀ k : ℕ, 2 ≤ k →
          (∀ p ∈ Ω ×ˢ (Set.univ : Set (Ed 3)), modeXplus μ proj k u p = 0) →
            ∀ p ∈ Ω ×ˢ (Set.univ : Set (Ed 3)), proj k u p = 0) :=
  Iff.rfl

/-- Transport uniqueness, pinned. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩR : Ω ⊆ Metric.closedBall 0 R) {T : ℝ} (hNT : NonTrappingOn hμ hR Ω T)
    {w : Phase 3 → ℝ} (hw : ContDiff ℝ 1 w) (hX : ∀ q : Phase 3, q.1 ∈ Ω → geoX μ w q = 0)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) {q : Phase 3} (hq : q.1 ∈ Ω) : w q = 0 :=
  eq_zero_of_geoX_eq_zero hμ hR hΩo hΩR hNT hw hX hb hq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeInjective_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeInjective_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.eq_zero_of_geoX_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_geoX_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.degree_le_one_of_geoX_degree_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_le_one_of_geoX_degree_two
