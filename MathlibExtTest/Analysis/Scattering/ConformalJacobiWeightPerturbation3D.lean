/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D

/-!
# Tests for `ConformalJacobiWeightPerturbation3D`

Axiom audit, negative controls (a load-bearing hypothesis removed makes the same closing term
fail), and a Euclidean twin: for `euclidChordFlow` every hypothesis of the headline is proved and the
bound is `0`, and the conformal coefficient with `∇f = 0`, `∇²f = 0` is the flat generator.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (Φ : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (p : E6) {G : ℝ → E6 →L[ℝ] E6}
    {r η η₀ K T : ℝ} (hr : 0 ≤ r) (hη₀ : η ≤ η₀) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hTη : T ^ 2 ≤ 2 * r * η) (hD : IsVarEqOn (Φ.DΦ₂ p) G (2 * T))
    (hG : ∀ τ ∈ Ico 0 (2 * T), ‖G τ - flatGen‖ ≤ K) (τ : ℝ) (hτ : τ ∈ Icc 0 (2 * T)) :
    ‖Φ.DΦ₂ p τ - flatD τ‖ ≤ weightConst K r η₀ * √η := by
  fail_if_success
    (clear hD
     exact weight_sub_flat_le Φ p hr hη₀ hK hT hTη (by assumption) hG τ hτ)
  fail_if_success
    (clear hG
     exact weight_sub_flat_le Φ p hr hη₀ hK hT hTη hD (by assumption) τ hτ)
  fail_if_success
    (clear hTη
     exact weight_sub_flat_le Φ p hr hη₀ hK hT (by assumption) hD hG τ hτ)
  exact weight_sub_flat_le Φ p hr hη₀ hK hT hTη hD hG τ hτ

/-! ## The Euclidean twin -/

/-- The flow derivative of `euclidChordFlow` is `flatD`. -/
theorem euclid_DPhi (r₀ R : ℝ) (p : E6) (τ : ℝ) : (euclidChordFlow r₀ R).DΦ₂ p τ = flatD τ := by
  refine ContinuousLinearMap.ext fun q => ?_
  simp [euclidChordFlow, flatD_apply, Prod.ext_iff]

/-- `euclidChordFlow` satisfies the variational hypothesis with the flat generator. -/
theorem euclid_varEq (r₀ R : ℝ) (p : E6) (T : ℝ) :
    IsVarEqOn ((euclidChordFlow r₀ R).DΦ₂ p) (fun _ => flatGen) T := by
  have hf : (euclidChordFlow r₀ R).DΦ₂ p = flatD := funext (euclid_DPhi r₀ R p)
  rw [hf]
  refine ⟨fun τ _ => (hasDerivAt_flatD τ).continuousAt.continuousWithinAt, fun τ _ => ?_⟩
  have h := (hasDerivAt_flatD τ).hasDerivWithinAt (s := Ici τ)
  rwa [ContinuousLinearMap.compL_apply] at h

/-- The headline applies to `euclidChordFlow` with `K = 0`, and gives weight error `0`. -/
example (r₀ R r η T : ℝ) (hr : 0 ≤ r) (hT : 0 ≤ T) (hTη : T ^ 2 ≤ 2 * r * η) (p : E6) :
    ∀ τ ∈ Icc 0 (2 * T), ‖(euclidChordFlow r₀ R).DΦ₂ p τ - flatD τ‖ ≤ 0 := by
  have h := weight_sub_flat_le (euclidChordFlow r₀ R) p hr le_rfl le_rfl hT hTη
    (euclid_varEq r₀ R p (2 * T)) (fun τ _ => by simp)
  simpa [weightConst] using h

/-- With `∇f = 0` and `∇²f = 0` the conformal coefficient is exactly the flat generator. -/
example (v : E3) : conformalGen 0 0 v = flatGen := by
  refine ContinuousLinearMap.ext fun q => ?_
  simp [conformalGen, flatGen_apply, confAx_apply, confAv_apply]

/-- For `∇f = 0` the coefficient bound specializes to `3 ‖∇²f‖ ‖v‖²`. -/
example (H : E3 →L[ℝ] E3) (v : E3) :
    ‖conformalGen 0 H v - flatGen‖ ≤ 3 * ‖H‖ * ‖v‖ ^ 2 := by
  simpa using conformalGen_sub_le (C₁ := 0) (norm_zero.le) le_rfl le_rfl

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.linear_ode_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_ode_compare

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.flatD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatD_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.norm_flatD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_flatD_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.hasDerivAt_flatD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_flatD

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.DPhi_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DPhi_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.varEq_sub_flatD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms varEq_sub_flatD_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.confAx_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms confAx_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.confAv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms confAv_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.conformalGen_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalGen_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.chord_halfLength_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_halfLength_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.chord_halfLength_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_halfLength_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.weight_sub_flat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weight_sub_flat_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D.chordTransform_sub_flat_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordTransform_sub_flat_le

