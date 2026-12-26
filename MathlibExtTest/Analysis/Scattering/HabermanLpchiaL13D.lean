/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

open MeasureTheory Real FourierTransform
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

namespace MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (V : R3 ≃ₗᵢ[ℝ] R3) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ)
    {T : R3 → ℂ} (hT : Integrable T) (hT2 : MemLp T 2) {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ ξ, ‖𝓕 T ξ‖ ≤
      c * ‖𝓕 k1 (inner ℝ (V (ev 0)) ξ / μ) * 𝓕 k2 (inner ℝ (V (ev 1)) ξ / l)‖ * ‖𝓕 H ξ‖) :
    ENNReal.ofReal (μ * l) ^ (-(1 / 2 : ℝ)) * eLpNorm T 2 volume ≤ ENNReal.ofReal c *
      (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (-(σ / 2)) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) :=
  lpchia_L1 (E₁ := E₁) (E₂ := E₂) (V := V) (σ := σ) (hσ0 := hσ0) (hσ1 := hσ1) (μ := μ) (l := l) (hμ := hμ) (hl := hl) (k1 := k1) (k2 := k2) (hk1 := hk1) (hk2 := hk2) (hk1m := hk1m) (hk2m := hk2m) (H := H) (A := A) (G := G) (hHAG := hHAG) (hH := hH) (hHm := hHm) (hA := hA) (hG := hG) (T := T) (hT := hT) (hT2 := hT2) (c := c) (hc := hc) (hsym := hsym)

example {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (V : R3 ≃ₗᵢ[ℝ] R3) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ)
    {T : R3 → ℂ} (hT : Integrable T) (hT2 : MemLp T 2) {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ ξ, ‖𝓕 T ξ‖ ≤
      c * ‖𝓕 k1 (inner ℝ (V (ev 0)) ξ / μ) * 𝓕 k2 (inner ℝ (V (ev 1)) ξ / l)‖ * ‖𝓕 H ξ‖) :
    eLpNorm T 2 volume ≤ ENNReal.ofReal c *
      (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) :=
  eLpNorm_le_box (E₁ := E₁) (E₂ := E₂) (V := V) (σ := σ) (hσ0 := hσ0) (hσ1 := hσ1) (μ := μ) (l := l) (hμ := hμ) (hl := hl) (k1 := k1) (k2 := k2) (hk1 := hk1) (hk2 := hk2) (hk1m := hk1m) (hk2m := hk2m) (H := H) (A := A) (G := G) (hHAG := hHAG) (hH := hH) (hHm := hHm) (hA := hA) (hG := hG) (T := T) (hT := hT) (hT2 := hT2) (c := c) (hc := hc) (hsym := hsym)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLpchiaL13D.integrable_planeConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_planeConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLpchiaL13D.integrable_planeConvF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_planeConvF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLpchiaL13D.measurable_planeConvF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_planeConvF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLpchiaL13D.eLpNorm_le_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_le_box

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLpchiaL13D.lpchia_L1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lpchia_L1

end MathlibExt.Analysis.Scattering.HabermanLpchiaL13D
