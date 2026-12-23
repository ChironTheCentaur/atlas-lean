/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D

set_option autoImplicit false

/-! # Tests for `MollifiedResidualDivForm3D`

Axiom guards for the main results, and an instantiation in dimension `3`.
-/

open MeasureTheory Filter Topology Metric
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
open MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.fderiv_mollify_eq_of_weakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mollify_eq_of_weakGrad

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.divAC_mollify_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAC_mollify_add_eq

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.tendsto_integral_friedrichs_term' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_friedrichs_term

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.tendsto_setIntegral_residual_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_setIntegral_residual_mollify

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.tendsto_residual_mollify_of_veryWeak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_residual_mollify_of_veryWeak

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.exists_bound_integral_sq_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_integral_sq_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.tendsto_integral_mul_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_mul_mul

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.tendsto_integral_mollify_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_mollify_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D.exists_bound_integral_fderiv_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_integral_fderiv_mollify

/-- Dimension-`3` instance of the residual convergence. -/
example {V : Set (EuclideanSpace ℝ (Fin 3))} {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hsol : IsVeryWeakSol V a s G 0) (hs : MemLp s 2 volume)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hCm : MeasurableSet C) (hCV : C ⊆ V)
    {g : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ∀ i, IsWeakDerivOn s C i (g i))
    (hgL : ∀ i, MemLp (C.indicator (g i)) 2 volume) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hSm : MeasurableSet S) {r : ℝ} (hr : 0 < r) (hSC : cthickening r S ⊆ C) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S, ‖divAC a (mollify ε s) x + mollify ε G x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_setIntegral_residual_mollify ha hAg hK hsol hs hCm hCV hg hgL hSm hr hSC
