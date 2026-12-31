/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D`

* Axiom guards (`#guard_msgs (whitespace := lax) #print axioms`) for every main theorem.
* Concrete anisotropic witnesses `(a₁ = 2, a₂ = 1, b = 1/2)` (nonzero off-diagonal bend)
  verifying `1/2 ≤ bendForm ≤ 5/2` and instantiating the unweighted Order `-1` ellipticity
  theorem, the `scatChiWeight` weighted frozen-model Order `-1` theorem, and the companion `3 × 3`
  normal-gauge symbol bound.
* Mathematical semantic necessity & sharpness proofs:
  - `gauge_kernel_annihilates_scatNormalQuad`: nonzero `dScatCurved a` lies in the kernel of
    `scatNormalQuad` (so `gaugePenalty` is mathematically necessary).
  - `flat_dScat_not_annihilated`: omitting the curvature column `(2 a₁, 2 a₂, 2 √2 b) a₀` breaks
    `rayEval = 0` (`rayEval = -4 ≠ 0`), proving the curved gauge coupling is necessary.
  - `order_minus_one_sharp`: for `u = (0, 0, 0, 0, 0, 1)` at `e₁ = e₂ = 0`, `gaugePenalty = 0` and
    `scatNormalQuad ≤ 4 π / √(1 + ξ²)`, mathematically refuting any Order `0` bound.
  - `nonpositive_bend_degenerate`: indefinite bend `(a₁ = 1, a₂ = -1, b = 0)` vanishes at `π / 4`
    and is negative at `π / 2`, showing strict convexity `κ_min > 0` cannot be dropped.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D

open Complex Real MeasureTheory MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.rayEval_dScatCurved_eq_zero'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayEval_dScatCurved_eq_zero

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.inner_dScatCurved_eq_inner_divScatCurved'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_dScatCurved_eq_inner_divScatCurved

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.schur3Det_exact_sos'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schur3Det_exact_sos

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.norm_schur3Det_ge'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_schur3Det_ge

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.regimeA_coercive'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms regimeA_coercive

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.regimeB_coercive'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms regimeB_coercive

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.scattering_tensor_symbol_order_minus_one_coercive'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scattering_tensor_symbol_order_minus_one_coercive

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.normalGauge_tangential_symbol_anisotropic_coercive'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalGauge_tangential_symbol_anisotropic_coercive

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.scatChiWeight_bounds'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatChiWeight_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.scatNormalQuadWeighted_bounds'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatNormalQuadWeighted_bounds

/--
info:
'MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.scattering_tensor_symbol_chiWeighted_order_minus_one_coercive'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scattering_tensor_symbol_chiWeighted_order_minus_one_coercive

/-! ## Concrete anisotropic bend witnesses `(a₁ = 2, a₂ = 1, b = 1/2)` -/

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

/-- Concrete weighted Order `-1` ellipticity with true frozen weight
`scatChiWeight 1 1 (fun _ => 1)` and anisotropic bend `(a₁ = 2, a₂ = 1, b = 1/2)`. -/
theorem anisotropic_chiWeighted_order_minus_one_witness :
    ∃ c > 0, ∀ (ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ),
      c / Real.sqrt (1 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) * normSq6 u ≤
        scatNormalQuadWeighted 1 2 1 (1 / 2) ξ e₁ e₂ (scatChiWeight 1 1 (fun _ => 1)) u +
          gaugePenalty 1 2 1 (1 / 2) ξ e₁ e₂ u := by
  have hpos : (0 : ℝ) < ∫ _lam in (-1 : ℝ)..1, (1 : ℝ) ^ 2 := by
    simp
  obtain ⟨c, hc, hmain⟩ :=
    scattering_tensor_symbol_chiWeighted_order_minus_one_coercive
      (F := 1) (κ_min := 1 / 2) (κ_max := 5 / 2) (S := 1)
      one_pos (by norm_num) (by norm_num) one_pos continuous_const hpos
  refine ⟨c, hc, fun ξ e₁ e₂ u => ?_⟩
  simpa using hmain 2 1 (1 / 2) ξ e₁ e₂ anisotropic_bend_bounds u

/-- Concrete `3 × 3` tangential normal-gauge anisotropic symbol witness. -/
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

/-! ## Mathematical Sharpness & Hypothesis-Necessity Controls -/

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

/-- Semantic curvature-coupling necessity: the flat scattering symmetric gradient `dScatCurved`
with `(a₁, a₂, b) = (0, 0, 0)` (missing the curvature column `(2 a₁, 2 a₂, 2 √2 b) a₀`) is NOT
annihilated by the curved ray vector `rayEval 1 2 1 (1/2) 0 0 0 0`. -/
theorem flat_dScat_not_annihilated :
    let a : Fin 3 → ℂ := fun j => match j with | 0 => 1 | _ => 0
    rayEval 1 2 1 (1 / 2) 0 0 0 0 (dScatCurved 1 0 0 0 0 0 0 a) ≠ 0 := by
  intro a
  have hval : rayEval 1 2 1 (1 / 2) 0 0 0 0 (dScatCurved 1 0 0 0 0 0 0 a) = (-4 : ℂ) := by
    have hz1 : zParam 1 0 = 1 := by apply Complex.ext <;> simp [zParam]
    unfold rayEval rayVec dScatCurved bendForm a
    simp [hz1]
    norm_num
  rw [hval]
  norm_num

/-- **Mathematical Sharpness of Order `-1`**: for `u = e₅ = (0, 0, 0, 0, 0, 1)` at `e₁ = e₂ = 0`
and isotropic bend `a₁ = a₂ = 1, b = 0`, `gaugePenalty = 0` identically while
`scatNormalQuad ≤ 4 π / √(1 + ξ²)`, proving no Order `0` coercivity bound `c * normSq6 u ≤ Q + G`
can hold uniformly over `ξ ∈ ℝ`. -/
theorem order_minus_one_sharp :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (ξ : ℝ),
      let u : Fin 6 → ℂ := fun i => match i with | 5 => 1 | _ => 0
      c * normSq6 u ≤
        scatNormalQuad 1 1 1 0 ξ 0 0 u + gaugePenalty 1 1 1 0 ξ 0 0 u := by
  rintro ⟨c, hc, hbound⟩
  let u : Fin 6 → ℂ := fun i => match i with | 5 => 1 | _ => 0
  have hu_norm : normSq6 u = 1 := by
    unfold normSq6 u
    norm_num
  have hupper : ∀ ξ : ℝ,
      scatNormalQuad 1 1 1 0 ξ 0 0 u + gaugePenalty 1 1 1 0 ξ 0 0 u ≤
        (4 * Real.pi) / Real.sqrt (1 + ξ ^ 2) := by
    intro ξ
    have hG0 : gaugePenalty 1 1 1 0 ξ 0 0 u = 0 := by
      unfold gaugePenalty normSq3 divScatCurved u
      simp
    have hz_eq : ‖zParam 1 ξ‖ = Real.sqrt (1 + ξ ^ 2) := by
      have hsq : ‖zParam 1 ξ‖ ^ 2 = 1 + ξ ^ 2 := by
        simpa using norm_sq_zParam 1 ξ
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hzp : 0 < Real.sqrt (1 + ξ ^ 2) := by positivity
    have hQ : scatNormalQuad 1 1 1 0 ξ 0 0 u ≤ (4 * Real.pi) / Real.sqrt (1 + ξ ^ 2) := by
      unfold scatNormalQuad
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          (1 / ‖zParam 1 ξ‖) *
            Real.exp (-(1 * (0 * Real.cos θ + 0 * Real.sin θ) ^ 2) /
              (2 * bendForm 1 1 0 (Real.cos θ) (Real.sin θ) * ‖zParam 1 ξ‖ ^ 2)) *
            ‖rayEval 1 1 1 0 ξ 0 0 θ u‖ ^ 2 ≤
          2 / Real.sqrt (1 + ξ ^ 2) := by
        intro θ _
        have hray : ‖rayEval 1 1 1 0 ξ 0 0 θ u‖ ^ 2 ≤ 2 := by
          unfold rayEval rayVec u
          simp only [mul_zero, zero_add, add_zero, mul_one, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
          have hc1 : Real.cos θ ^ 2 ≤ 1 := by
            nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
          have hs1 : Real.sin θ ^ 2 ≤ 1 := by
            nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
          nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
        simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one, hz_eq]
        calc (1 / Real.sqrt (1 + ξ ^ 2)) * ‖rayEval 1 1 1 0 ξ 0 0 θ u‖ ^ 2
            ≤ (1 / Real.sqrt (1 + ξ ^ 2)) * 2 :=
              mul_le_mul_of_nonneg_left hray (by positivity)
          _ = 2 / Real.sqrt (1 + ξ ^ 2) := by ring
      have hint_lhs : IntervalIntegrable (fun θ : ℝ =>
          (1 / ‖zParam 1 ξ‖) *
            Real.exp (-(1 * (0 * Real.cos θ + 0 * Real.sin θ) ^ 2) /
              (2 * bendForm 1 1 0 (Real.cos θ) (Real.sin θ) * ‖zParam 1 ξ‖ ^ 2)) *
            ‖rayEval 1 1 1 0 ξ 0 0 θ u‖ ^ 2) volume 0 (2 * Real.pi) := by
        have hcont : Continuous (fun θ : ℝ =>
            (1 / ‖zParam 1 ξ‖) *
              Real.exp (-(1 * (0 * Real.cos θ + 0 * Real.sin θ) ^ 2) /
                (2 * bendForm 1 1 0 (Real.cos θ) (Real.sin θ) * ‖zParam 1 ξ‖ ^ 2)) *
              ‖rayEval 1 1 1 0 ξ 0 0 θ u‖ ^ 2) := by
          unfold rayEval rayVec u
          simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one, zero_add]
          fun_prop
        exact hcont.intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        hint_lhs intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono.trans_eq (by ring)
    linarith [hG0, hQ]
  set ξ₀ : ℝ := 4 * Real.pi / c + 1
  have hξ₀_pos : 0 < ξ₀ := by positivity
  have hsq_gt : ξ₀ < Real.sqrt (1 + ξ₀ ^ 2) := by
    have h1 : ξ₀ ^ 2 < 1 + ξ₀ ^ 2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg ξ₀) h1
    rwa [Real.sqrt_sq hξ₀_pos.le] at h2
  have hdiv_lt : (4 * Real.pi) / Real.sqrt (1 + ξ₀ ^ 2) < c := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 4 * Real.pi < c * ξ₀ := by
      dsimp only [ξ₀]
      have : c * (4 * Real.pi / c + 1) = 4 * Real.pi + c := by field_simp [hc.ne']
      linarith
    nlinarith
  have hb : c * normSq6 u ≤
      scatNormalQuad 1 1 1 0 ξ₀ 0 0 u + gaugePenalty 1 1 1 0 ξ₀ 0 0 u := hbound ξ₀
  rw [hu_norm, mul_one] at hb
  linarith [hupper ξ₀]

/-- Semantic strict-convexity necessity: an indefinite quadratic bend `(a₁ = 1, a₂ = -1, b = 0)`
vanishes along `θ = π / 4` and is negative along `θ = π / 2`, so `κ_min > 0` cannot be dropped. -/
theorem nonpositive_bend_degenerate :
    bendForm 1 (-1) 0 (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) = 0 ∧
      bendForm 1 (-1) 0 (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) = -1 := by
  unfold bendForm
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

end MathlibExtTest.Analysis.Scattering.ScatteringTensorSymbol3D
