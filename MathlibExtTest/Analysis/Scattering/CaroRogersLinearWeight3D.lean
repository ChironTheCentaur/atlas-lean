/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
open MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.crPPhi_gPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crPPhi_gPlus

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.mulChi_gMinus_gPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulChi_gMinus_gPlus

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.crQForm_mulChi_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crQForm_mulChi_real

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.crY_neg_half_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_neg_half_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.nonneg_of_forall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonneg_of_forall_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.crY_half_le_of_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_half_le_of_pair

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.crY_half_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_half_le_linear

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D.exists_linear_est' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_linear_est

/-- `CRLemma21` is verbatim the agreed Lemma 2.1 statement (R5_INTERFACE.md). -/
example : CRLemma21 ↔ ∀ M τ A : ℝ, 1 ≤ M → M ≤ τ → 0 ≤ A → ∀ a : R3 → Fin 3 → ℝ,
    Continuous a → (∀ x j, |a x j| ≤ A) → ∀ u v : 𝓢(R3, ℂ),
      ‖crQForm a u v‖ ≤ 9 * (A + A ^ 2) / Real.sqrt M * crY M τ (1 / 2) u * crY M τ (1 / 2) v :=
  Iff.rfl
