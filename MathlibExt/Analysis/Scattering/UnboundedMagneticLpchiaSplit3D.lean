/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaBox3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCurl3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

/-!
# `‖Δφ‖²_{X^{-1/2}_ζ}` through `∂ⱼ∂̄_e φ` (rung A2-3d-2a of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Haberman's Lemma lpchia (arXiv 1512.01580), not the theorem.

For `φ ∈ C_c^∞` and `∂̄_e = ∑ⱼ (e₁ⱼ + i e₂ⱼ) ∂ⱼ`:
`|2πξ|² ℓ(2πξ)² |φ̂(ξ)|² = ∑ⱼ |𝓕(∂ⱼ ∂̄_e φ)(ξ)|²`, so
`‖Δφ‖²_{X̂^{-1/2}} ≤ 84 ∫ |2πξ|²|φ̂|² + 16 ∑_{i,j} 2^{-i-j} ∑ₗ ∫_{box i j} |𝓕(∂ₗ∂̄_e φ)|²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open scoped ENNReal ContDiff FourierTransform

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coefficients of `∂̄_e`: `e₁ⱼ + i e₂ⱼ`. -/
def dbarC (F : HabFrame) (j : Fin 3) : ℂ := (F.e1 j : ℂ) + Complex.I * (F.e2 j : ℂ)

/-- `∂̄_e φ = ∑ⱼ (e₁ⱼ + i e₂ⱼ) ∂ⱼ φ`. -/
def dbarE (F : HabFrame) (φ : R3 → ℂ) (x : R3) : ℂ := ∑ j, dbarC F j * pd j φ x

/-- `Δφ = ∑ⱼ ∂ⱼ∂ⱼ φ`. -/
def lapE (φ : R3 → ℂ) (x : R3) : ℂ := ∑ j, pd j (pd j φ) x

theorem integrable_pd {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 3) :
    Integrable (pd j φ) :=
  (BoundedMagneticCalderonIdentity3D.continuous_pd hφ j).integrable_of_hasCompactSupport
    (hasCompactSupport_pd hc j)

theorem contDiff_pd_inf {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    ContDiff ℝ ∞ (pd j φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_dbarE (F : HabFrame) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dbarE F φ) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pd_inf hφ j)

theorem hasCompactSupport_dbarE (F : HabFrame) {φ : R3 → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (dbarE F φ) := by
  have : dbarE F φ = ∑ j, fun x => dbarC F j * pd j φ x := by
    funext x; simp [dbarE]
  rw [this]
  exact HasCompactSupport.finset_sum fun j _ => (hasCompactSupport_pd hc j).mul_left

/-- `𝓕` of a finite linear combination. -/
theorem fourier_sum_const_mul {G : Fin 3 → R3 → ℂ} (hG : ∀ j, Integrable (G j)) (c : Fin 3 → ℂ)
    (k : R3) : 𝓕 (fun x => ∑ j, c j * G j x) k = ∑ j, c j * 𝓕 (G j) k := by
  simp_rw [Real.fourier_eq', Finset.smul_sum]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    congr 1; funext v
    simp only [smul_eq_mul]; ring
  · simp only [smul_eq_mul]
    refine ((hG j).const_mul (c j)).bdd_mul (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

theorem inner_eq_sum (e k : R3) : inner ℝ e k = ∑ j, e j * k j := by
  simp [PiLp.inner_apply, mul_comm]

/-- `𝓕(∂̄_e φ)(k) = 2πi (⟨e₁,k⟩ + i⟨e₂,k⟩) 𝓕φ(k)`. -/
theorem fourier_dbarE (F : HabFrame) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (k : R3) : 𝓕 (dbarE F φ) k = 2 * Real.pi * Complex.I *
      ((inner ℝ F.e1 k : ℂ) + Complex.I * (inner ℝ F.e2 k : ℂ)) * 𝓕 φ k := by
  have hi : ∀ j, Integrable (pd j φ) := integrable_pd hφ hc
  rw [show dbarE F φ = fun x => ∑ j, dbarC F j * pd j φ x from rfl, fourier_sum_const_mul hi]
  simp_rw [fourier_pd hφ hc, inner_eq_sum, dbarC]
  push_cast
  simp only [Fin.sum_univ_three]
  ring

theorem ellE_freq (F : HabFrame) (ξ : R3) : ellE F (freq ξ) = 2 * Real.pi * ellE F ξ := by
  simp only [ellE, freq, inner_smul_right]
  rw [show (2 * π * inner ℝ F.e1 ξ) ^ 2 + (2 * π * inner ℝ F.e2 ξ) ^ 2 =
    (2 * π) ^ 2 * (inner ℝ F.e1 ξ ^ 2 + inner ℝ F.e2 ξ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem norm_dbarSym (F : HabFrame) (k : R3) :
    ‖(inner ℝ F.e1 k : ℂ) + Complex.I * (inner ℝ F.e2 k : ℂ)‖ = ellE F k := by
  rw [ellE, mul_comm, Complex.norm_add_mul_I]

theorem continuous_fourier_int {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem norm_freq_sq (ξ : R3) : ‖freq ξ‖ ^ 2 = (2 * π) ^ 2 * ∑ j, ξ j ^ 2 := by
  rw [freq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_eq,
    Real.sq_sqrt (by positivity)]
  simp [sq_abs]

/-- **Real form.** `∑ⱼ |𝓕(∂ⱼ∂̄_e φ)(ξ)|² = (|2πξ| ℓ(2πξ))² |φ̂(ξ)|²`. -/
theorem sum_norm_fourier_pd_dbarE_sq (F : HabFrame) {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (ξ : R3) :
    ∑ j, ‖𝓕 (pd j (dbarE F φ)) ξ‖ ^ 2 = (‖freq ξ‖ * ellE F (freq ξ)) ^ 2 * ‖𝓕 φ ξ‖ ^ 2 := by
  have hn : ∀ j, ‖𝓕 (pd j (dbarE F φ)) ξ‖ = 2 * π * |ξ j| * (2 * π * ellE F ξ) * ‖𝓕 φ ξ‖ := by
    intro j
    rw [fourier_pd (contDiff_dbarE F hφ) (hasCompactSupport_dbarE F hc), fourier_dbarE F hφ hc]
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, norm_dbarSym,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  simp_rw [hn, mul_pow, sq_abs]
  rw [norm_freq_sq, ellE_freq, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- `|𝓕(Δφ)(ξ)| = |2πξ|² |φ̂(ξ)|`. -/
theorem norm_fourier_lapE {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ξ : R3) :
    ‖𝓕 (lapE φ) ξ‖ = ‖freq ξ‖ ^ 2 * ‖𝓕 φ ξ‖ := by
  have hi : ∀ j, Integrable (pd j (pd j φ)) := fun j =>
    integrable_pd (contDiff_pd_inf hφ j) (hasCompactSupport_pd hc j) j
  have e : lapE φ = fun x => ∑ j, (1 : ℂ) * pd j (pd j φ) x := by
    funext x; simp [lapE]
  rw [e, fourier_sum_const_mul hi]
  simp_rw [one_mul, fourier_pd (contDiff_pd_inf hφ _) (hasCompactSupport_pd hc _), fourier_pd hφ hc]
  rw [norm_freq_sq]
  have : ∑ j, 2 * (π : ℂ) * Complex.I * (ξ j : ℂ) * (2 * π * Complex.I * (ξ j : ℂ) * 𝓕 φ ξ) =
      -((2 * π) ^ 2 * ∑ j, ξ j ^ 2 : ℝ) * 𝓕 φ ξ := by
    push_cast
    simp only [Fin.sum_univ_three]
    ring_nf; rw [Complex.I_sq]; ring
  rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- **A2-3d-2a.** `‖Δφ‖²_{X̂^{-1/2}} ≤ 84 ∫ |2πξ|²|φ̂|²
+ 16 ∑ 2^{-i-j} ∑ₗ ∫_{box} |𝓕(∂ₗ∂̄_e φ)|²`. -/
theorem habXHat_lapE_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    habXHat τ F (-(1 / 2)) (𝓕 (lapE φ)) ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 φ ξ‖ₑ ^ 2) +
        16 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∑ l, ∫⁻ ξ in boxSet F q, ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ ^ 2 := by
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hm : AEMeasurable (𝓕 φ) :=
    (continuous_fourier_int hφi).measurable.aemeasurable
  refine (habXHat_neg_half_le_box hτ F hm (norm_fourier_lapE hφ hc)).trans_eq ?_
  congr 2
  refine tsum_congr fun q => ?_
  congr 1
  have hml : ∀ l, AEMeasurable fun ξ => ‖𝓕 (pd l (dbarE F φ)) ξ‖ₑ ^ 2 := fun l =>
    ((continuous_fourier_int (integrable_pd (contDiff_dbarE F hφ) (hasCompactSupport_dbarE F hc)
      l)).measurable.aemeasurable.eNorm).pow_const 2
  rw [← lintegral_finsetSum' _ fun l _ => (hml l).restrict]
  refine setLIntegral_congr_fun (measurableSet_boxSet F q) fun ξ _ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity, sum_norm_fourier_pd_dbarE_sq F hφ hc]

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
