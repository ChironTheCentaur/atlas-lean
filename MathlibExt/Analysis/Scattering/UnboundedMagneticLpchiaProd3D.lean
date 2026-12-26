/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSplit3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D

/-!
# The split of `∂ₗ∂̄_e(χu)` (rung A2-3d-2b of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Haberman's Lemma lpchia (arXiv 1512.01580), not the theorem.

If `∂̄_e u = −i g u` (the transport equation of the CGO amplitude), then
`∂ₗ∂̄_e(χu) = ∂ₗ((∂̄_e χ) u) − i (∂ₗ g) χu − i g ∂ₗ(χu)`: an `L²` term, the `a∇A` term (d4) and
the `A∇a` term (d3). `habXHat_lapE_le_three` puts this into `habXHat_lapE_le`, with
`∑_{i,j} 2^{-i-j} = 4` for the `L²` term.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open scoped ENNReal ContDiff FourierTransform

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Product rule for `∂̄_e`. -/
theorem dbarE_mul (F : HabFrame) {χ u : R3 → ℂ} (hχ : Differentiable ℝ χ)
    (hu : Differentiable ℝ u) (x : R3) :
    dbarE F (fun y => χ y * u y) x = dbarE F χ x * u x + χ x * dbarE F u x := by
  simp only [dbarE, pd_mul hχ hu, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `∂̄_e(χu)` under the transport equation `∂̄_e u = −i g u`. -/
theorem dbarE_mul_transport (F : HabFrame) {χ u g : R3 → ℂ} (hχ : Differentiable ℝ χ)
    (hu : Differentiable ℝ u) (ht : ∀ x, dbarE F u x = -Complex.I * g x * u x) (x : R3) :
    dbarE F (fun y => χ y * u y) x =
      dbarE F χ x * u x - Complex.I * (g x * (χ x * u x)) := by
  rw [dbarE_mul F hχ hu, ht]; ring

/-- **The split.** `∂ₗ∂̄_e(χu) = ∂ₗ((∂̄_e χ) u) − i (∂ₗ g) χu − i g ∂ₗ(χu)`. -/
theorem pd_dbarE_mul_transport (F : HabFrame) {χ u g : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (hg : Differentiable ℝ g)
    (ht : ∀ x, dbarE F u x = -Complex.I * g x * u x) (l : Fin 3) (x : R3) :
    pd l (dbarE F (fun y => χ y * u y)) x =
      pd l (fun y => dbarE F χ y * u y) x - Complex.I * (pd l g x * (χ x * u x)) -
        Complex.I * (g x * pd l (fun y => χ y * u y) x) := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hcu : Differentiable ℝ fun y => χ y * u y := hχd.mul hud
  have hdu : Differentiable ℝ fun y => dbarE F χ y * u y :=
    ((contDiff_dbarE F hχ).differentiable (by simp)).mul hud
  have e : dbarE F (fun y => χ y * u y) =
      fun y => dbarE F χ y * u y + (-Complex.I) * (g y * (χ y * u y)) := by
    funext y; rw [dbarE_mul_transport F hχd hud ht]; ring
  have hgc : Differentiable ℝ fun y => g y * (χ y * u y) := hg.mul hcu
  rw [e, pd_add' hdu (hgc.const_mul (-Complex.I))]
  rw [show (fun y => -Complex.I * (g y * (χ y * u y))) =
    fun y => (-Complex.I) * (fun z => g z * (χ z * u z)) y from rfl]
  rw [pd_const_mul' hgc,
    pd_mul hg hcu]
  ring

theorem tsum_two_pow_inv : ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ = 4 := by
  have h : ∀ q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ = 2⁻¹ ^ q.1 * 2⁻¹ ^ q.2 := fun q => by
    rw [pow_add, ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, ENNReal.inv_pow]
  simp_rw [h]
  rw [ENNReal.tsum_prod (f := fun a b => (2 : ℝ≥0∞)⁻¹ ^ a * 2⁻¹ ^ b)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv]
  norm_num

theorem fourier_add3 {f g h : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (k : R3) : 𝓕 (fun x => f x + g x + h x) k = 𝓕 f k + 𝓕 g k + 𝓕 h k := by
  have e : (fun x => f x + g x + h x) = fun x => ∑ j : Fin 3, (1 : ℂ) * ![f, g, h] j x := by
    funext x; simp [Fin.sum_univ_three]
  have hi : ∀ j, Integrable (![f, g, h] j) := fun j => by fin_cases j <;> simpa
  rw [e, fourier_sum_const_mul hi]
  simp [Fin.sum_univ_three]

theorem enorm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ₑ ^ 2 ≤ 3 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 + ‖c‖ₑ ^ 2) := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_add₃_le (a := a) (b := b) (c := c)
  have h0 := norm_nonneg (a + b + c)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖),
    norm_nonneg a, norm_nonneg b, norm_nonneg c]

/-- **A2-3d-2b.** With `∂ₗ∂̄_e φ = T₁ₗ + T₂ₗ + T₃ₗ` (`L²` term, `a∇A` term, `A∇a` term):
`‖Δφ‖²_{X̂^{-1/2}} ≤ 84 ∫|2πξ|²|φ̂|² + 192 ∑ₗ ‖T₁ₗ‖²
+ 48 ∑ 2^{-i-j} ∑ₗ (‖T₂ₗ‖²_{box} + ‖T₃ₗ‖²_{box})`. -/
theorem habXHat_lapE_le_three {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {T₁ T₂ T₃ : Fin 3 → R3 → ℂ}
    (h₁ : ∀ l, Integrable (T₁ l)) (h₂ : ∀ l, Integrable (T₂ l)) (h₃ : ∀ l, Integrable (T₃ l))
    (hT : ∀ l x, pd l (dbarE F φ) x = T₁ l x + T₂ l x + T₃ l x) :
    habXHat τ F (-(1 / 2)) (𝓕 (lapE φ)) ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 φ ξ‖ₑ ^ 2) +
        192 * (∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          48 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
            ∑ l, ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
  refine (habXHat_lapE_le hτ F hφ hc).trans ?_
  rw [add_assoc]
  gcongr
  have hF : ∀ l ξ, 𝓕 (pd l (dbarE F φ)) ξ = 𝓕 (T₁ l) ξ + 𝓕 (T₂ l) ξ + 𝓕 (T₃ l) ξ := by
    intro l ξ
    rw [show pd l (dbarE F φ) = fun x => T₁ l x + T₂ l x + T₃ l x from funext (hT l),
      fourier_add3 (h₁ l) (h₂ l) (h₃ l)]
  have hm : ∀ (T : R3 → ℂ), Integrable T → AEMeasurable fun ξ => ‖𝓕 T ξ‖ₑ ^ 2 := fun T hT =>
    ((continuous_fourier_int hT).measurable.aemeasurable.eNorm).pow_const 2
  have hbox : ∀ q l, ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ ^ 2 ≤
      3 * ((∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) + ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
        ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := by
    intro q l
    calc ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ in boxSet F q, 3 * (‖𝓕 (T₁ l) ξ‖ₑ ^ 2 + ‖𝓕 (T₂ l) ξ‖ₑ ^ 2 +
            ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
          refine lintegral_mono fun ξ => ?_
          rw [hF]; exact enorm_add3_sq_le _ _ _
      _ = 3 * ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) + ((∫⁻ ξ in boxSet F q,
            ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := by
          have h12 : AEMeasurable (fun ξ => ‖𝓕 (T₁ l) ξ‖ₑ ^ 2 + ‖𝓕 (T₂ l) ξ‖ₑ ^ 2)
              (volume.restrict (boxSet F q)) := ((hm _ (h₁ l)).add (hm _ (h₂ l))).restrict
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' h12,
            lintegral_add_left' (hm _ (h₁ l)).restrict, add_assoc]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  calc 16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∑ l, ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ ^ 2
      ≤ 16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, 3 * ((∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := by
        gcongr with q l; exact hbox q l
    _ = 48 * ((∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹) * ∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          48 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
            ∑ l, ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
        have hq : ∀ q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, 3 * ((∫⁻ ξ,
            ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) + ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) =
            3 * (((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
              3 * (((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∑ l, ((∫⁻ ξ in boxSet F q,
                ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2)) := fun q => by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        simp_rw [hq]
        rw [tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        ring
    _ = _ := by rw [tsum_two_pow_inv]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
