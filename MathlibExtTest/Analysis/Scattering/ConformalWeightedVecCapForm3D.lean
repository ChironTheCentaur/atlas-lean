/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D

/-!
# Tests for `ConformalWeightedVecCapForm3D`

Axiom audit, negative controls for the absorption theorem, and a Euclidean twin: for
`euclidChordFlow` the windowed bound holds with every hypothesis proved, and for the flat weight
the error hypothesis of the absorption theorem is discharged (the error is `0`).
-/

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Negative controls -/

example {r₀ R r d η S h B m κ C : ℝ} {x₀ : E3} (hh : 0 < h) (hR : 0 < R)
    (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ ω, W h z ω ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z ω) ^ 2 ≤ S ^ 2 * h)
    (hWm : Measurable fun p : E3 × Dir => W h p.1 p.2) (hB0 : 0 ≤ B)
    (hWb : ∀ z ω, |W h z ω| ≤ B) {N : (E3 → ℝ) → ℝ} (hN : ∀ F, 0 ≤ N F)
    (hJ3 : ∀ F : E3 → ℝ, Measurable F → (∃ m, ∀ z, |F z| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) →
        κ * N F ≤ (h ^ 3)⁻¹ * capForm euclidG euclidDg r₀ R x₀ d r η W h F)
    (DΦ : E6 → ℝ → E6 →L[ℝ] E6) {w : E3 → E3} (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hws : ∀ z ∉ lensCap x₀ d r η, w z = 0)
    (hJ2c : |(h ^ 3)⁻¹ * (wVecCapForm DΦ R x₀ d r η W h w -
        wVecCapForm flatWeight R x₀ d r η W h w)| ≤ C * (√η + √h) * ∑ i, N fun z => w z i)
    (hsmall : C * (√η + √h) ≤ κ / 2) :
    κ / 2 * ∑ i, N (fun z => w z i) ≤ (h ^ 3)⁻¹ * wVecCapForm DΦ R x₀ d r η W h w := by
  fail_if_success
    (clear hJ2c
     exact wVecCapForm_absorb_half hh hR hrR hx hd hr₀ hρ hcl hW hWm hB0 hWb hN hJ3 DΦ hwm hwb
       hws (by assumption) hsmall)
  fail_if_success
    (clear hsmall
     exact wVecCapForm_absorb_half hh hR hrR hx hd hr₀ hρ hcl hW hWm hB0 hWb hN hJ3 DΦ hwm hwb
       hws hJ2c (by assumption))
  fail_if_success
    (clear hJ3
     exact wVecCapForm_absorb_half hh hR hrR hx hd hr₀ hρ hcl hW hWm hB0 hWb hN (by assumption)
       DΦ hwm hwb hws hJ2c hsmall)
  exact wVecCapForm_absorb_half hh hR hrR hx hd hr₀ hρ hcl hW hWm hB0 hWb hN hJ3 DΦ hwm hwb hws
    hJ2c hsmall

/-! ## The Euclidean twin -/

theorem euclid_DPhi' (r₀ R : ℝ) (p : E6) (τ : ℝ) : (euclidChordFlow r₀ R).DΦ₂ p τ = flatD τ := by
  refine ContinuousLinearMap.ext fun q => ?_
  simp [euclidChordFlow, flatD_apply, Prod.ext_iff]

/-- The windowed bound for `euclidChordFlow`, every hypothesis proved, with `K = 0`: error `0`. -/
example (r₀ R r η T : ℝ) (hr : 0 ≤ r) (hT : 0 ≤ T) (p : E6) :
    ∀ τ ∈ Icc 0 T, ‖(euclidChordFlow r₀ R).DΦ₂ p τ - flatD τ‖ ≤ 0 := by
  have hD : IsVarEqOn ((euclidChordFlow r₀ R).DΦ₂ p) (fun _ => flatGen) T := by
    rw [show (euclidChordFlow r₀ R).DΦ₂ p = flatD from funext (euclid_DPhi' r₀ R p)]
    refine ⟨fun τ _ => (hasDerivAt_flatD τ).continuousAt.continuousWithinAt, fun τ _ => ?_⟩
    have h := (hasDerivAt_flatD τ).hasDerivWithinAt (s := Ici τ)
    rwa [ContinuousLinearMap.compL_apply] at h
  have h := weight_sub_flat_le_window (euclidChordFlow r₀ R) p (η := η) (η₀ := η) (τ₀ := 0)
    (L := 0) hr le_rfl le_rfl le_rfl le_rfl (by linarith) (by positivity) hD (fun τ _ => by simp)
    (fun τ _ _ => rfl)
  simpa [windowConst] using h

/-- For the flat weight the error hypothesis of the absorption theorem holds with constant `0`. -/
example (R : ℝ) (x₀ : E3) (d r η h : ℝ) (W : ℝ → E3 → Dir → ℝ) (w : E3 → E3) (N : (E3 → ℝ) → ℝ) :
    |(h ^ 3)⁻¹ * (wVecCapForm flatWeight R x₀ d r η W h w -
        wVecCapForm flatWeight R x₀ d r η W h w)| ≤ 0 * (√η + √h) * ∑ i, N fun z => w z i := by
  simp

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.linear_ode_compare_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_ode_compare_on

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.varEq_sub_flatD_le_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms varEq_sub_flatD_le_window

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.weight_sub_flat_le_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weight_sub_flat_le_window

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.householderCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms householderCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.flatWeight_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatWeight_snd

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.integrable_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_line

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.integrable_line_vec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_line_vec

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.abs_lineInt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_lineInt_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.stronglyMeasurable_lineInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_lineInt

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.wChord_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wChord_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.lineInt_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineInt_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.flat_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_integrand

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.wVecCapForm_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wVecCapForm_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.wVecCapForm_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wVecCapForm_absorb

/--
info: 'MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D.wVecCapForm_absorb_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wVecCapForm_absorb_half

