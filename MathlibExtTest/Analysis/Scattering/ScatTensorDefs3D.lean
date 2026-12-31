/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatTensorDefs3D` (tensor rigidity, rung 3a)

* Axiom guards (`[propext, Classical.choice, Quot.sound]`) on every theorem of the module.
* The curved annihilation lemma instantiated on the model (geodesic) family.
* The stop test at concrete instances: the model chart identities at bend `(2, 3, 1/2)`, the
  non-vacuity witness at `F = 1`, `AF_eq_zero_iff` with the identity penalty, and the sign-flip
  control.
-/

namespace MathlibExtTest.Analysis.Scattering.ScatTensorDefs3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering
open scoped InnerProductSpace

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.unsym_symm'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unsym_symm

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.inner_toSym6'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_toSym6

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.continuous_mul_of_tsupport'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_mul_of_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.integrable_mul_of_tsupport'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_mul_of_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.fderiv_apply_eq_sum'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_apply_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.integral_fderiv_mul_eq'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_fderiv_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.contDiff_mul_of_tsupport'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_mul_of_tsupport

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.fderiv_conj_apply'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_conj_apply

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.inner_AF'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_AF

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.AF_nonneg'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AF_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.AF_kills_potential_of_BF_zero'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AF_kills_potential_of_BF_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.AF_eq_zero_iff'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AF_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.AF_flip_not_nonneg'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AF_flip_not_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.isOpen_halfSpace'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_halfSpace

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.modelChart_div_x'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modelChart_div_x

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.hasDerivAt_parabolicRay''
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_parabolicRay'

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.sum_smul_single'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_smul_single

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.BF_modelFamily'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BF_modelFamily

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.fderiv_expMul'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_expMul

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.dsF_modelChart'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_modelChart

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.contDiff_witnessφ'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_witnessφ

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.hasCompactSupport_witnessφ'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_witnessφ

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.tsupport_witnessφ'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tsupport_witnessφ

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.differentiable_witnessV'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiable_witnessV

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.witnessField_eq'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessField_eq

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.isTestField_witnessField'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isTestField_witnessField

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.dsF_witnessField_ne'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_witnessField_ne

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.nonvacuity_witness'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuity_witness

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.measurable_dens'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.measurable_dens

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.weight_pos'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.weight_pos

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.integral_measureF'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.integral_measureF

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.contDiffOn_div_x'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.contDiffOn_div_x

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.contDiffOn_expC'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.contDiffOn_expC

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.contDiffOn_weight'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.contDiffOn_weight

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.contDiffOn_wU'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.contDiffOn_wU

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.inner_dsF_dsFAdj'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.inner_dsF_dsFAdj

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.solProj_idem'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.solProj_idem

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.inner_solProj_pot'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.inner_solProj_pot

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.inner_solProj_dsF'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.inner_solProj_dsF

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.unsym_toSym6'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unsym_toSym6

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.contDiff_conjField'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.contDiff_conjField

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.conjField_eventually_zero'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.conjField_eventually_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.dsF_eq_zero_of_notMem'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.dsF_eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.dsF_eq_zero_of_notMem_region'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.dsF_eq_zero_of_notMem_region

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart.dsym_symm'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScatChart.dsym_symm

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.CurveFamily.BF_dsF_eq_zero'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CurveFamily.BF_dsF_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatTensorDefs3D.modelFamily_isGeodesic'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modelFamily_isGeodesic

/-! ## Instances -/

/-- The model ray transform at a general bend is the frozen transform. -/
example (u : E3 → Sym6) (hu : ∀ y, ¬ y 0 < 0 → u y = 0) (z : E3) (lam θ : ℝ) :
    (modelFamily 2 3 (1 / 2) fun _ => 1).BF 1 u z lam θ =
      ScatteringTensorFrozenOp3D.frozenTensorXRay 1 2 3 (1 / 2) lam θ (fun i y => u y i) z :=
  BF_modelFamily 2 3 (1 / 2) 1 _ hu z lam θ

/-- The curved annihilation lemma on the model chart at a general bend. -/
example (F : ℝ) {v : E3 → Vec3C} (hv : (modelChart 2 3 (1 / 2)).IsTestField v) {z : E3}
    {lam θ : ℝ}
    (hexit : ∃ T, ∀ t, T < |t| → (modelFamily 2 3 (1 / 2) fun _ => 1).γ z lam θ t ∉ tsupport v) :
    (modelFamily 2 3 (1 / 2) fun _ => 1).BF F ((modelChart 2 3 (1 / 2)).dsF F v) z lam θ = 0 :=
  (modelFamily 2 3 (1 / 2) _).BF_dsF_eq_zero (modelFamily_isGeodesic _ _ _ _) F hv hexit

/-- The model gradient at a general bend is the frozen gradient. -/
example {v : Fin 3 → E3 → ℂ} (hv : ∀ j, Differentiable ℝ (v j)) (z : E3) (i : Fin 6) :
    (modelChart 2 3 (1 / 2)).dsF 1 (fun y => WithLp.toLp 2 fun j => v j y) z i =
      ScatteringTensorFrozenOp3D.dScatCurvedOp 1 2 3 (1 / 2) v i z :=
  dsF_modelChart 2 3 (1 / 2) 1 hv z i

/-- The witness at `F = 1`: a nonzero potential killed by the model transform. -/
example : ∃ v, (modelChart 1 1 0).IsTestField v ∧ (modelChart 1 1 0).dsF 1 v ≠ 0 ∧
    ∀ z lam θ, (modelFamily 1 1 0 fun _ => 1).BF 1 ((modelChart 1 1 0).dsF 1 v) z lam θ = 0 :=
  nonvacuity_witness 1 one_pos _

/-- `AF_eq_zero_iff` with the identity penalty on `ℂ`. -/
example (B D : ℂ →L[ℂ] ℂ) (u : ℂ) :
    AF B D 1 u = 0 ↔ B u = 0 ∧ D.adjoint u = 0 :=
  AF_eq_zero_iff B D ContinuousLinearMap.isPositive_one
    (fun w hw => by
      simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
      exact pow_pos (norm_pos_iff.2 hw) 2) u

/-- The control: with the penalty sign flipped the form is not nonnegative. -/
example : ¬ ∀ (B D M : ℂ →L[ℂ] ℂ), M.IsPositive → ∀ u : ℂ,
    0 ≤ RCLike.re ⟪(B.adjoint ∘L B - D ∘L M ∘L D.adjoint) u, u⟫_ℂ :=
  AF_flip_not_nonneg

end MathlibExtTest.Analysis.Scattering.ScatTensorDefs3D
