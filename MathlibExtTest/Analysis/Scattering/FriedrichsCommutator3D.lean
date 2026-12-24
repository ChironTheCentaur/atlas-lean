/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FriedrichsCommutator3D

set_option autoImplicit false

/-! # Tests for `FriedrichsCommutator3D`

Axiom guards for the main results, and instantiations in dimension `3`.
-/

open MeasureTheory Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.young_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms young_kernel

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.integral_norm_mul_abs_fderiv_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_mul_abs_fderiv_moll

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.friedrichsComm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms friedrichsComm_eq

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.friedrichsComm_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms friedrichsComm_sub

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.norm_friedrichsComm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_friedrichsComm_le

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.friedrichsComm_L2_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms friedrichsComm_L2_bound

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.tendsto_friedrichsComm_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_friedrichsComm_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.FriedrichsCommutator3D.tendsto_friedrichsComm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_friedrichsComm

/-- Friedrichs' lemma on `ℝ³`: the commutator converges to `-(∂_e a) s` in `L²`. -/
example {a : EuclideanSpace ℝ (Fin 3) → ℝ} {A : ℝ} {K : ℝ≥0} (ha : ContDiff ℝ 1 a)
    (hA : ∀ x, |a x| ≤ A) (hK : ∀ x, ‖fderiv ℝ a x‖₊ ≤ K) (e : EuclideanSpace ℝ (Fin 3))
    {s : EuclideanSpace ℝ (Fin 3) → ℂ} (hs : MemLp s 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x, ‖friedrichsComm ε a e s x + (fderiv ℝ a x e : ℂ) * s x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_friedrichsComm ha hA hK e hs

/-- The commutator bound constant does not depend on `ε` (`ℝ³`, `ε = 1/7`). -/
example (e : EuclideanSpace ℝ (Fin 3)) :
    (∫ w : EuclideanSpace ℝ (Fin 3),
      ‖w‖ * |fderiv ℝ (moll (1 / 7)) w e|) = friedConst 3 e :=
  integral_norm_mul_abs_fderiv_moll (by norm_num) e
