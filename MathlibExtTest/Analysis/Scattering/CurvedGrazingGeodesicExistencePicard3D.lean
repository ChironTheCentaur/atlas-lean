/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

/-!
# Tests for `CurvedGrazingGeodesicExistencePicard3D` (`NC-16`, `BR-5`)

Smoke tests (the headline fires for the Euclidean metric; the bridge produces `NC-5`'s structure
under equal exit times), structural negative controls (each drops a load-bearing hypothesis and
the theorem no longer applies), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Smoke tests -/

/-- The Euclidean metric launches a two-sided grazing geodesic from `(1/2) e₀` along `e₁`. -/
example : ∃ (γ γ' γ'' : ℝ → E3) (tm tp : ℝ),
    IsTwoSidedGrazingGeodesic3D (fun _ => innerSL ℝ) (fun _ _ _ => 0) γ γ' γ'' (1 / 4) 1 tm tp ∧
      γ 0 = EuclideanSpace.single 0 (1 / 2) ∧ γ' 0 = EuclideanSpace.single 1 1 :=
  exists_twoSided_grazing_geodesic_euclidean_3D

/-- The produced geodesic has positive exit times on both sides and starts tangent. -/
example : ∃ tm tp : ℝ, 0 < tm ∧ 0 < tp := by
  obtain ⟨_, _, _, tm, tp, h, -, -⟩ := exists_twoSided_grazing_geodesic_euclidean_3D
  exact ⟨tm, tp, h.htm, h.htp⟩

/-- Bridge: equal exit times give `NC-5`'s symmetric structure. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → E3} {r₀ R τ : ℝ}
    (h : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ τ) :
    IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ :=
  h.toSymmetric

/-! ## Structural negative controls -/

/-- Control 1: the bridge needs EQUAL exit times. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → E3} {r₀ R tm tp : ℝ}
    (_h : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp) : True := by
  fail_if_success
    have : IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tp := _h.toSymmetric
  trivial

set_option linter.unusedVariables false in
/-- Control 2: the headline needs the convexity condition `(3 / (2 c₀)) M R < 1`; the
borderline `≤ 1` does not feed it. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C_g M Lg L : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hM0 : 0 ≤ M) (hLg : 0 ≤ Lg) (hL0 : 0 ≤ L)
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    (hDg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ∀ u v w : E3,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    {x₀ v₀ : E3} (htan : inner ℝ x₀ v₀ = 0) (hunit : g x₀ v₀ v₀ = 1)
    (h0 : r₀ < ‖x₀‖ ∧ ‖x₀‖ < R) (_hconv : (3 / (2 * c₀)) * M * R ≤ 1) : True := by
  fail_if_success
    have := exists_twoSided_grazing_geodesic_3D hR hc₀ hCg hM0 hLg hL0
      _hconv hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hg_lip hDg_lip h0 htan hunit
  trivial

set_option linter.unusedVariables false in
/-- Control 3: the headline needs the start strictly inside the shell; `r₀ ≤ ‖x₀‖` (start on
the inner sphere allowed) does not feed it. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C_g M Lg L : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hM0 : 0 ≤ M) (hLg : 0 ≤ Lg) (hL0 : 0 ≤ L)
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    (hDg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ∀ u v w : E3,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    {x₀ v₀ : E3} (htan : inner ℝ x₀ v₀ = 0) (hunit : g x₀ v₀ v₀ = 1)
    (hconv : (3 / (2 * c₀)) * M * R < 1) (_h0 : r₀ ≤ ‖x₀‖ ∧ ‖x₀‖ < R) : True := by
  fail_if_success
    have := exists_twoSided_grazing_geodesic_3D hR hc₀ hCg hM0 hLg hL0
      hconv hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hg_lip hDg_lip _h0 htan hunit
  trivial

set_option linter.unusedVariables false in
/-- Control 4: the headline needs the start strictly inside the ball; `‖x₀‖ ≤ R` (start on the
outer sphere allowed) does not feed it. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C_g M Lg L : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hM0 : 0 ≤ M) (hLg : 0 ≤ Lg) (hL0 : 0 ≤ L)
    (hg_symm : ∀ x ∈ closedBall (0 : E3) R, ∀ u w : E3, g x u w = g x w u)
    (hg_c : ContinuousOn g (closedBall 0 R))
    (hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : E3, g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : E3, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    (hDg_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R, ∀ u v w : E3,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    {x₀ v₀ : E3} (htan : inner ℝ x₀ v₀ = 0) (hunit : g x₀ v₀ v₀ = 1)
    (hconv : (3 / (2 * c₀)) * M * R < 1) (_h0 : r₀ < ‖x₀‖ ∧ ‖x₀‖ ≤ R) : True := by
  fail_if_success
    have := exists_twoSided_grazing_geodesic_3D hR hc₀ hCg hM0 hLg hL0
      hconv hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hg_lip hDg_lip _h0 htan hunit
  trivial

/-- Control 5: the Christoffel identity needs coercivity of `g x`; semi-definiteness
`0 ≤ g x w w` does not feed it. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {R : ℝ}
    (_hR : 0 < R)
    (_hg_d : ∀ x ∈ closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (closedBall 0 R) x)
    {x : E3} (_hx : x ∈ closedBall (0 : E3) R) (_hco : ∀ w, 0 ≤ g x w w) (_v _w : E3) :
    True := by
  fail_if_success
    have := christoffel_spec (c₀ := 1) _hR _hg_d one_pos _hx _hco _v _w
  trivial

/-! ## Axiom guards -/


/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.exists_twoSided_grazing_geodesic_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoSided_grazing_geodesic_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.IsTwoSidedGrazingGeodesic3D.toSymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTwoSidedGrazingGeodesic3D.toSymmetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.exists_twoSided_grazing_geodesic_euclidean_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoSided_grazing_geodesic_euclidean_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.exists_first_exit_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_first_exit_of_flow

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.norm_sq_ge_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_ge_of_flow

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.speed_const_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms speed_const_of_flow

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.christoffel_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms christoffel_spec

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.dist_christoffel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_christoffel_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.exists_lipschitz_bounded_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lipschitz_bounded_extension

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.exists_solution_Icc_of_lipschitz_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_solution_Icc_of_lipschitz_bounded
