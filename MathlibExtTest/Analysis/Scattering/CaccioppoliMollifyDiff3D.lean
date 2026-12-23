/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D

set_option autoImplicit false

/-! # Tests for `CaccioppoliMollifyDiff3D`

Axiom guards for the main results, and an instantiation in dimension `3`.
-/

open MeasureTheory Filter Topology Metric
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
open MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.weak_form_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_form_mollify

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.integral_ofReal_mul_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ofReal_mul_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.caccioppoli_mollify_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caccioppoli_mollify_diff

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.tendsto_caccioppoli_mollify_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_caccioppoli_mollify_diff

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.tendsto_setIntegral_re_sq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_setIntegral_re_sq_sub

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.memLp_mollFlux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mollFlux

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.tendsto_gradient_mollify_cauchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_gradient_mollify_cauchy

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.mollFlux_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollFlux_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.isVeryWeakSol_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isVeryWeakSol_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D.tendsto_gradient_mollify_cauchy_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_gradient_mollify_cauchy_im

/-- On `ℝ³`, with `ε = δ / 2`: the energy estimate for `Re(J_{1/2} s - J_{1/4} s)`. -/
example {V : Set (EuclideanSpace ℝ (Fin 3))} {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {s G : EuclideanSpace ℝ (Fin 3) → ℂ}
    {H : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ} (hsol : IsVeryWeakSol V a s G H)
    (hs : LocallyIntegrable s volume) (hG : LocallyIntegrable G volume)
    (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, 1 ≤ a i x) (ha_bd : ∀ x ∈ tsupport η, ∀ i, |a i x| ≤ 2)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ 3)
    (hV : ∀ x ∈ tsupport η, closedBall x (1 / 2) ⊆ V) :
    ∫ x in tsupport η, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify (1 / 2) s y - mollify (1 / 4) s y).re) x‖ ^ 2 ≤
      (2 * caccConst 1 2 3 / 1) * ∫ x in tsupport η,
        ((mollify (1 / 2) s x - mollify (1 / 4) s x).re ^ 2 +
          (mollify (1 / 2) G x - mollify (1 / 4) G x).re ^ 2 +
          ∑ i, (mollFlux (1 / 2) a s H i x - mollFlux (1 / 4) a s H i x).re ^ 2) :=
  caccioppoli_mollify_diff ha hsol hs hG hH has hdas hη1 hηc one_pos (by norm_num) (by norm_num)
    ha_ell ha_bd hη hDη (by norm_num) (by norm_num) hV
    (fun x hx ↦ (closedBall_subset_closedBall (by norm_num)).trans (hV x hx))
