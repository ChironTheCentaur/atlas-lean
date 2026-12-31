/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D`

* Axiom guards (`#guard_msgs #print axioms`) for every main theorem.
* Concrete anisotropic witness `(a₁ = 2, a₂ = 1, b = 1/2)` (nonzero off-diagonal bend!)
  verifying `1/2 ≤ bendForm ≤ 5/2` and instantiating both the `6 × 6` Order `-1` ellipticity
  theorem and the companion `3 × 3` normal-gauge anisotropic theorem.
* Semantic non-vacuity witness showing `scatNormalQuad` vanishes identically on nonzero gauge
  tensors `dScatCurved a` (so `gaugePenalty` cannot be omitted from the `6 × 6` theorem).
* Batched `fail_if_success` signature-mismatch controls verifying `0 < F` and the
  `1 / √(F² + ξ² + e₁² + e₂²)` Order `-1` factor are enforced by the theorem signature.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D

open Complex Real MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.rayEval_dScatCurved_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayEval_dScatCurved_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.inner_dScatCurved_eq_inner_divScatCurved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_dScatCurved_eq_inner_divScatCurved

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.schur3Det_exact_sos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schur3Det_exact_sos

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.norm_schur3Det_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_schur3Det_ge

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.regimeA_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regimeA_coercive

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.regimeB_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regimeB_coercive

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.scattering_tensor_symbol_order_minus_one_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scattering_tensor_symbol_order_minus_one_coercive

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.normalGauge_tangential_symbol_anisotropic_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalGauge_tangential_symbol_anisotropic_coercive

/-! ## Concrete anisotropic bend witness `(a₁ = 2, a₂ = 1, b = 1/2)` -/

lemma anisotropic_bend_bounds (θ : ℝ) :
    (1 / 2 : ℝ) ≤ bendForm 2 1 (1 / 2) (Real.cos θ) (Real.sin θ) ∧
      bendForm 2 1 (1 / 2) (Real.cos θ) (Real.sin θ) ≤ 5 / 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  unfold bendForm
  constructor
  · nlinarith [sq_nonneg (Real.cos θ + Real.sin θ), sq_nonneg (Real.cos θ)]
  · nlinarith [sq_nonneg (Real.cos θ - Real.sin θ), sq_nonneg (Real.sin θ)]

/-- Concrete Order `-1` ellipticity for `F = 1` and anisotropic bend `(a₁ = 2, a₂ = 1, b = 1/2)`. -/
theorem anisotropic_order_minus_one_witness :
    ∃ c > 0, ∀ (ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ),
      c / Real.sqrt (1 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u ≤
        scatNormalQuad 1 2 1 (1 / 2) ξ e₁ e₂ u + gaugePenalty 1 2 1 (1 / 2) ξ e₁ e₂ u := by
  obtain ⟨c, hc, hmain⟩ :=
    scattering_tensor_symbol_order_minus_one_coercive (F := 1) (κ_min := 1 / 2) (κ_max := 5 / 2)
      one_pos (by norm_num) (by norm_num)
  refine ⟨c, hc, fun ξ e₁ e₂ u => ?_⟩
  simpa using hmain 2 1 (1 / 2) ξ e₁ e₂ anisotropic_bend_bounds u

/-- Concrete `3 × 3` tangential normal-gauge anisotropic ellipticity witness. -/
theorem anisotropic_normalGauge_witness :
    ∃ c > 0, ∀ (ξ e : ℝ), 0 ≤ e → ∀ (u₁₁ u₂₂ u₅ : ℂ),
      let z2 := ‖zParam 1 ξ‖ ^ 2
      let R2 := z2 + e ^ 2
      c / Real.sqrt R2 *
        ((z2 / R2) ^ 2 * ‖u₁₁‖ ^ 2 + ‖u₂₂‖ ^ 2 + (z2 / R2) * ‖u₅‖ ^ 2) ≤
        scatNormalQuad 1 2 1 (1 / 2) ξ e 0 (normalGaugeVec u₁₁ u₂₂ u₅) := by
  obtain ⟨c, hc, hmain⟩ :=
    normalGauge_tangential_symbol_anisotropic_coercive (F := 1) (κ_min := 1 / 2) (κ_max := 5 / 2)
      one_pos (by norm_num) (by norm_num)
  exact ⟨c, hc, fun ξ e he => hmain 2 1 (1 / 2) ξ e anisotropic_bend_bounds he⟩

/--
info: 'MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D.anisotropic_order_minus_one_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anisotropic_order_minus_one_witness

/--
info: 'MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D.anisotropic_normalGauge_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anisotropic_normalGauge_witness

/-! ## Batched statement-mismatch negative controls -/

example : True := by
  -- Control 1: `scattering_tensor_symbol_order_minus_one_coercive` requires `0 < F`.
  fail_if_success
    have : ∀ {F κ_min κ_max : ℝ}, 0 < κ_min → κ_min ≤ κ_max →
        ∃ c > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
          (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
          ∀ u : Fin 6 → ℂ,
            c / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u ≤
              scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + gaugePenalty F a₁ a₂ b ξ e₁ e₂ u :=
      fun hκmin hκle =>
        scattering_tensor_symbol_order_minus_one_coercive hκmin hκle
  -- Control 2: `scattering_tensor_symbol_order_minus_one_coercive` does not yield Order `0`.
  fail_if_success
    have : ∀ {F κ_min κ_max : ℝ}, 0 < F → 0 < κ_min → κ_min ≤ κ_max →
        ∃ c > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
          (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
          ∀ u : Fin 6 → ℂ,
            c * normSq6 u ≤
              scatNormalQuad F a₁ a₂ b ξ e₁ e₂ u + gaugePenalty F a₁ a₂ b ξ e₁ e₂ u :=
      fun hF hκmin hκle =>
        scattering_tensor_symbol_order_minus_one_coercive hF hκmin hκle
  trivial

/-- Semantic non-vacuity witness: `scatNormalQuad` vanishes on nonzero gauge tensors
`dScatCurved a`, proving `gaugePenalty` cannot be omitted from `6 × 6` coercivity. -/
theorem gauge_kernel_annihilates_scatNormalQuad :
    let a : Fin 3 → ℂ := fun j => match j with | 0 => 1 | _ => 0
    let u := dScatCurved 1 2 1 (1 / 2) 0 1 0 a
    0 < normSq6 u ∧ scatNormalQuad 1 2 1 (1 / 2) 0 1 0 u = 0 := by
  intro a u
  constructor
  · have h1 : ‖u 1‖ ^ 2 = 16 := by
      unfold u dScatCurved a
      norm_num
    unfold normSq6
    nlinarith [h1, sq_nonneg ‖u 0‖, sq_nonneg ‖u 2‖, sq_nonneg ‖u 3‖, sq_nonneg ‖u 4‖,
      sq_nonneg ‖u 5‖]
  · unfold scatNormalQuad u
    have h0 : ∀ θ : ℝ,
        rayEval 1 2 1 (1 / 2) 0 1 0 θ (dScatCurved 1 2 1 (1 / 2) 0 1 0 a) = 0 :=
      fun θ => rayEval_dScatCurved_eq_zero one_pos 2 1 (1 / 2) 0 1 0 θ a
    simp_rw [h0]
    simp

/--
info: 'MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D.gauge_kernel_annihilates_scatNormalQuad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauge_kernel_annihilates_scatNormalQuad

end MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D
