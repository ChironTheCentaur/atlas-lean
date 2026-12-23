/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D

set_option autoImplicit false

/-! # Tests for `VeryWeakDivFormMollify3D`

Axiom guards for the main results, and an instantiation in dimension `3`.
-/

open MeasureTheory Filter Topology Metric
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D

/--
info: 'MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D.fderiv_fderiv_mollify_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fderiv_mollify_apply

/--
info: 'MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D.divA_moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divA_moll_sub

/--
info: 'MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D.divAC_mollify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAC_mollify_eq

/--
info: 'MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D.tendsto_mollFlux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_mollFlux

/-- On `ℝ³`: a very weak `L²` solution of `-L s = G - div H` has classically solving
mollifications on the `ε`-interior. -/
example {V : Set (EuclideanSpace ℝ (Fin 3))} {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {s G : EuclideanSpace ℝ (Fin 3) → ℂ}
    {H : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ} (hsol : IsVeryWeakSol V a s G H)
    (hs : LocallyIntegrable s volume) (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : closedBall x (1 / 2) ⊆ V) :
    divAC a (mollify (1 / 2) s) x =
      -mollify (1 / 2) G x + ∑ i, fderiv ℝ (mollFlux (1 / 2) a s H i) x (ev i) :=
  divAC_mollify_eq ha hsol hs hH has hdas (by norm_num) hx
