/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

/-!
# Caro–Rogers Theorem 2 on `𝓢(ℝ³)` (AH78, rung 4)

WIP.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian
open scoped SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Leibniz rules for `χ(x₂)` -/

section Leibniz

/-- The derivative `χ'` of a Schwartz function on `ℝ`. -/
def dχ (χ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := derivCLM ℝ ℂ χ

theorem fderiv_comp_x2 (χ : 𝓢(ℝ, ℂ)) (ξ v : R3) :
    fderiv ℝ (fun x : R3 ↦ χ (x 2)) ξ v = ((v 2 : ℝ) : ℂ) * dχ χ (ξ 2) := by
  have h : HasFDerivAt (fun x : R3 ↦ χ (x 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ (ξ 2))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) ξ :=
    (χ.hasDerivAt (ξ 2)).hasFDerivAt.comp ξ
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  rw [h.fderiv]
  simp [dχ, derivCLM_apply, Complex.real_smul]

/-- `∂ᵥ (χ(x₂) w) = v₂ χ'(x₂) w + χ(x₂) ∂ᵥ w`. -/
theorem lineDerivOp_mulChi (χ : 𝓢(ℝ, ℂ)) (v : R3) (w : 𝓢(R3, ℂ)) :
    ∂_{v} (mulChi χ w) = ((v 2 : ℝ) : ℂ) • mulChi (dχ χ) w + mulChi χ (∂_{v} w) := by
  rw [mulChi, lineDerivOp_smulLeftCLM (hasTemperateGrowth_comp_x2 χ)]
  congr 1
  ext x
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_fderiv_apply (hasTemperateGrowth_comp_x2 χ) v),
    fderiv_comp_x2, smul_apply, mulChi_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- `Δ (χ(x₂) w) = χ Δw + 2 χ' ∂₂w + χ'' w`. -/
theorem laplacian_mulChi (χ : 𝓢(ℝ, ℂ)) (w : 𝓢(R3, ℂ)) :
    Δ (mulChi χ w) =
      mulChi χ (Δ w) + (2 : ℂ) • mulChi (dχ χ) (∂_{e2} w) + mulChi (dχ (dχ χ)) w := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : ∀ i, b i = EuclideanSpace.single i 1 := fun i ↦ by simp [b]
  rw [laplacian_eq_sum b, laplacian_eq_sum b, map_sum]
  simp only [lineDerivOp_mulChi, lineDerivOp_add, lineDerivOp_smul]
  simp only [Fin.sum_univ_three, hb, e2]
  simp
  module

/-- `χ(x₂)` commutes with `x₂`. -/
theorem mulChi_mulX2 (χ : 𝓢(ℝ, ℂ)) (w : 𝓢(R3, ℂ)) :
    mulChi χ (mulX2 w) = mulX2 (mulChi χ w) := by
  ext x; simp only [mulChi_apply, mulX2_apply]; ring

/-- **The commutator `[P_φ, χ(x₂)]`**:
`P_φ(χ w) = χ P_φ w - χ'' w - 2 χ' ∂₂w + 2τ χ' w + 2M x₂ χ' w`. -/
theorem crPPhi_mulChi (τ M : ℝ) (χ : 𝓢(ℝ, ℂ)) (w : 𝓢(R3, ℂ)) :
    crPPhi τ M (mulChi χ w) = mulChi χ (crPPhi τ M w) - mulChi (dχ (dχ χ)) w
      - (2 : ℂ) • mulChi (dχ χ) (∂_{e2} w) + ((2 * τ : ℝ) : ℂ) • mulChi (dχ χ) w
      + ((2 * M : ℝ) : ℂ) • mulX2 (mulChi (dχ χ) w) := by
  have h2 : ∂_{e2} (mulChi χ w) = mulChi (dχ χ) w + mulChi χ (∂_{e2} w) := by
    rw [lineDerivOp_mulChi]; simp [e2]
  simp only [crPPhi, crPTau, h2, laplacian_mulChi, map_add, map_sub, map_smul, map_neg,
    ← mulChi_mulX2]
  module

end Leibniz

/-! ## Section 2: `L²` bounds for multiplication by functions of `x₂` -/

section Bounds

theorem norm_mulChi_le {g : 𝓢(ℝ, ℂ)} {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (w : 𝓢(R3, ℂ)) :
    ‖(mulChi g w).toLp 2‖ ≤ C * ‖w.toLp 2‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h := norm_toL2_sq_le_of_le (f := mulChi g w) (g := w) (c := C) fun x ↦ by
    rw [mulChi_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    (by rw [mul_pow]; exact h)

theorem norm_mulX2_mulChi_le {g : 𝓢(ℝ, ℂ)} {C : ℝ} (hC : ∀ y, |y| * ‖g y‖ ≤ C)
    (w : 𝓢(R3, ℂ)) : ‖(mulX2 (mulChi g w)).toLp 2‖ ≤ C * ‖w.toLp 2‖ := by
  have hC0 : 0 ≤ C := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hC 0)
  have h := norm_toL2_sq_le_of_le (f := mulX2 (mulChi g w)) (g := w) (c := C) fun x ↦ by
    rw [mulX2_apply, mulChi_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    (by rw [mul_pow]; exact h)

theorem norm_le_seminorm_zero (g : 𝓢(ℝ, ℂ)) (y : ℝ) : ‖g y‖ ≤ SchwartzMap.seminorm ℝ 0 0 g :=
  norm_le_seminorm ℝ g y

theorem abs_mul_norm_le_seminorm_one (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    |y| * ‖g y‖ ≤ SchwartzMap.seminorm ℝ 1 0 g := by
  have := norm_pow_mul_le_seminorm ℝ g 1 y
  simpa [Real.norm_eq_abs] using this

end Bounds

end MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
