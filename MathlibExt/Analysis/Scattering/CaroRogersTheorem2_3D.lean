/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

/-!
# Caro–Rogers Theorem 2 on `𝓢(ℝ³)` (AH78, rung 4)

Caro–Rogers (2016, *Global uniqueness for the Calderón problem with Lipschitz conductivities*),
Theorem 2 in dimension 3, for the convex weight `φ = τ x₂ + M x₂²/2`: for `R ≥ 1` there are
`M₀(R) ≥ 1`, `C(R) ≥ 0` with `‖u‖_{Y^{1/2}} ≤ C ‖e^{φ}(-Δ)(e^{-φ}u)‖_{Y^{-1/2}}` whenever
`M ≥ M₀`, `τ > 8MR` and `u ∈ 𝓢(ℝ³)` vanishes on `{|x₂| > R}`.

The paper's pseudo-locality lemma is replaced by a commutator with a Schwartz cutoff:
`w = m(D)^{-1/2} u = χ w + [m(D)^{-1/2}, χ] u` (since `χ u = u`), the second term is
`O(M⁻¹) Y^{1/2}(u)` in `Y¹` (`crY_one_cutComm_le`), the first is supported in `|x₂| ≤ 2R` so
Proposition 4.1 applies to it, and `P_φ(χ w)` is expanded by Leibniz (`crPPhi_mulChi`), with
`P_φ w = m^{-1/2}(P_φ u) + [P_φ, m^{-1/2}] u` handled by Lemma 4.4 (`norm_crPPhi_comm_le`).
All error terms are `O(M^{-1/2}) Y^{1/2}(u)` and are absorbed for `M ≥ M₀`.

## Main results

* `crPPhi_mulChi`: `[P_φ, χ(x₂)]` in closed form.
* `crChi R`: the cutoff, `1` on `[-R, R]`, `0` off `(-2R, 2R)`.
* `crY_half_le_crPPhi`: Theorem 2 with explicit `M₀ = thm2M0 R`, `C = thm2C R`.
* `caroRogers_theorem2`: the existential form.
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

/-! ## Section 3: the cutoff `χ_R` -/

section Cutoff

/-- The real bump on `ℝ` equal to `1` on `[-R, R]` and vanishing off `(-2R, 2R)`. -/
def crBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) := ⟨R, 2 * R, hR, by linarith⟩

/-- The cutoff `χ_R ∈ 𝓢(ℝ, ℂ)`: `χ_R = 1` on `[-R, R]`, `χ_R = 0` off `(-2R, 2R)`. -/
def crChi (R : ℝ) (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  ((crBump R hR).hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (crBump R hR).contDiff)

theorem crChi_apply (R : ℝ) (hR : 0 < R) (y : ℝ) : crChi R hR y = ((crBump R hR y : ℝ) : ℂ) :=
  rfl

theorem crChi_eq_one {R : ℝ} (hR : 0 < R) {y : ℝ} (hy : |y| ≤ R) : crChi R hR y = 1 := by
  rw [crChi_apply, (crBump R hR).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, Real.dist_eq, crBump] using hy)]
  simp

theorem crChi_eq_zero {R : ℝ} (hR : 0 < R) {y : ℝ} (hy : 2 * R ≤ |y|) : crChi R hR y = 0 := by
  rw [crChi_apply, (crBump R hR).zero_of_le_dist (by simpa [Real.dist_eq, crBump] using hy)]
  simp

/-- `χ_R u = u` when `u` vanishes on `{|x₂| > R}`. -/
theorem mulChi_crChi_of_support {R : ℝ} (hR : 0 < R) {u : 𝓢(R3, ℂ)}
    (hu : ∀ x : R3, R < |x 2| → u x = 0) : mulChi (crChi R hR) u = u := by
  ext x
  rw [mulChi_apply]
  by_cases h : |x 2| ≤ R
  · rw [crChi_eq_one hR h, one_mul]
  · rw [hu x (lt_of_not_ge h), mul_zero]

/-- `χ_R w` vanishes on `{|x₂| > 2R}`. -/
theorem mulChi_crChi_support {R : ℝ} (hR : 0 < R) (w : 𝓢(R3, ℂ)) :
    ∀ x : R3, 2 * R < |x 2| → mulChi (crChi R hR) w x = 0 := fun x hx ↦ by
  rw [mulChi_apply, crChi_eq_zero hR hx.le, zero_mul]

end Cutoff

/-! ## Section 4: Theorem 2 -/

section Theorem2

/-- The scalar bookkeeping of Theorem 2, with `s = √M`. -/
theorem thm2_arith {s τ M Y Y1 Y2 nP nPw nC nw nDw F A c0 c1 c2 c3 K : ℝ}
    (hs : 1 ≤ s) (hMs : M = s ^ 2) (hMτ : M ≤ τ)
    (hA : 0 ≤ A) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hK : 0 ≤ K)
    (hY : 0 ≤ Y) (hnw : 0 ≤ nw)
    (hsplit : Y ≤ Y1 + Y2) (hY2 : Y2 ≤ K / M * Y) (hY1 : Y1 ≤ A * nP)
    (hnP : nP ≤ c0 * nPw + c2 * nw + 2 * (c1 * nDw) + 2 * τ * (c1 * nw) + 2 * M * (c3 * nw))
    (hnPw : nPw ≤ F + nC) (hC : s * nC ≤ 4 * Y) (hw : s * τ * nw ≤ Y) (hDw : τ * nDw ≤ s * Y)
    (hsbig : 2 * (A * (4 * c0 + c2 + 2 * c1 + 2 * c1 + 2 * c3) + K) ≤ s) :
    Y ≤ 2 * (A * c0) * F := by
  have hs0 : 0 < s := by linarith
  have hss : s ≤ M := by rw [hMs]; nlinarith
  have hM1 : 1 ≤ M := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hM0 : 0 < M := by linarith
  have hMY : M * Y ≤ τ * Y := mul_le_mul_of_nonneg_right hMτ hY
  -- the five lower-order terms, each `≤ Y` after multiplying by `s`
  have h1 : s * nw ≤ Y := by
    have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hs0.le hnw)
    linarith
  have h2 : s * nDw ≤ Y := by
    have e1 := mul_le_mul_of_nonneg_left hDw hs0.le
    have e2 : s * (s * Y) = M * Y := by rw [hMs]; ring
    have : τ * (s * nDw) ≤ τ * Y := by linarith
    exact le_of_mul_le_mul_left this hτ0
  have h4 : s * M * nw ≤ Y := by
    have e1 := mul_le_mul_of_nonneg_left hw hM0.le
    have : τ * (s * M * nw) ≤ τ * Y := by linarith
    exact le_of_mul_le_mul_left this hτ0
  have hP0 : s * nPw ≤ s * F + 4 * Y := by
    have := mul_le_mul_of_nonneg_left hnPw hs0.le
    linarith
  have h5 : s * nP ≤ c0 * (s * F) + (4 * c0 + c2 + 2 * c1 + 2 * c1 + 2 * c3) * Y := by
    have e0 := mul_le_mul_of_nonneg_left hnP hs0.le
    have f0 := mul_le_mul_of_nonneg_left hP0 hc0
    have f1 := mul_le_mul_of_nonneg_left h1 hc2
    have f2 := mul_le_mul_of_nonneg_left h2 hc1
    have f3 := mul_le_mul_of_nonneg_left hw hc1
    have f4 := mul_le_mul_of_nonneg_left h4 hc3
    have e : s * (c0 * nPw + c2 * nw + 2 * (c1 * nDw) + 2 * τ * (c1 * nw) + 2 * M * (c3 * nw)) =
        c0 * (s * nPw) + c2 * (s * nw) + 2 * (c1 * (s * nDw)) + 2 * (c1 * (s * τ * nw))
          + 2 * (c3 * (s * M * nw)) := by ring
    linarith
  have h6 : s * Y2 ≤ K * Y := by
    have e1 := mul_le_mul_of_nonneg_left hY2 hs0.le
    have : s * (K / M * Y) ≤ K * Y := by
      rw [show s * (K / M * Y) = (s / M) * (K * Y) by ring]
      have : s / M ≤ 1 := (div_le_one hM0).mpr hss
      exact mul_le_of_le_one_left (mul_nonneg hK hY) this
    linarith
  have h7 : s * Y1 ≤ A * (c0 * (s * F)) + A * (4 * c0 + c2 + 2 * c1 + 2 * c1 + 2 * c3) * Y := by
    have e1 := mul_le_mul_of_nonneg_left hY1 hs0.le
    have e2 := mul_le_mul_of_nonneg_left h5 hA
    linarith
  set B := A * (4 * c0 + c2 + 2 * c1 + 2 * c1 + 2 * c3) with hB
  have h8 : s * Y ≤ A * (c0 * (s * F)) + (B + K) * Y := by
    have := mul_le_mul_of_nonneg_left hsplit hs0.le
    linarith
  have h9 : 2 * ((B + K) * Y) ≤ s * Y := by
    have := mul_le_mul_of_nonneg_right hsbig hY
    linarith
  have : s * Y ≤ s * (2 * (A * c0) * F) := by
    have e : s * (2 * (A * c0) * F) = 2 * (A * (c0 * (s * F))) := by ring
    linarith
  exact le_of_mul_le_mul_left this hs0

variable {M τ R : ℝ}

/-- `‖P_φ(χ w)‖ ≤ ‖χ P_φ w‖ + ‖χ'' w‖ + 2‖χ' ∂₂w‖ + 2τ‖χ' w‖ + 2M‖x₂ χ' w‖`. -/
theorem norm_crPPhi_mulChi_le (hτ : 0 ≤ τ) (hM : 0 ≤ M) (χ : 𝓢(ℝ, ℂ)) (w : 𝓢(R3, ℂ)) :
    ‖(crPPhi τ M (mulChi χ w)).toLp 2‖ ≤
      ‖(mulChi χ (crPPhi τ M w)).toLp 2‖ + ‖(mulChi (dχ (dχ χ)) w).toLp 2‖
        + 2 * ‖(mulChi (dχ χ) (∂_{e2} w)).toLp 2‖ + 2 * τ * ‖(mulChi (dχ χ) w).toLp 2‖
        + 2 * M * ‖(mulX2 (mulChi (dχ χ) w)).toLp 2‖ := by
  rw [crPPhi_mulChi]
  have n2 : ‖((2 : ℂ) • mulChi (dχ χ) (∂_{e2} w)).toLp 2‖ =
      2 * ‖(mulChi (dχ χ) (∂_{e2} w)).toLp 2‖ := by
    rw [norm_toL2_smul]; norm_num
  have n3 : ‖(((2 * τ : ℝ) : ℂ) • mulChi (dχ χ) w).toLp 2‖ =
      2 * τ * ‖(mulChi (dχ χ) w).toLp 2‖ := by
    rw [norm_toL2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have n4 : ‖(((2 * M : ℝ) : ℂ) • mulX2 (mulChi (dχ χ) w)).toLp 2‖ =
      2 * M * ‖(mulX2 (mulChi (dχ χ) w)).toLp 2‖ := by
    rw [norm_toL2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have t1 := norm_toL2_add_le
    (mulChi χ (crPPhi τ M w) - mulChi (dχ (dχ χ)) w - (2 : ℂ) • mulChi (dχ χ) (∂_{e2} w)
      + ((2 * τ : ℝ) : ℂ) • mulChi (dχ χ) w) (((2 * M : ℝ) : ℂ) • mulX2 (mulChi (dχ χ) w))
  have t2 := norm_toL2_add_le
    (mulChi χ (crPPhi τ M w) - mulChi (dχ (dχ χ)) w - (2 : ℂ) • mulChi (dχ χ) (∂_{e2} w))
    (((2 * τ : ℝ) : ℂ) • mulChi (dχ χ) w)
  have t3 := norm_toL2_sub_le (mulChi χ (crPPhi τ M w) - mulChi (dχ (dχ χ)) w)
    ((2 : ℂ) • mulChi (dχ χ) (∂_{e2} w))
  have t4 := norm_toL2_sub_le (mulChi χ (crPPhi τ M w)) (mulChi (dχ (dχ χ)) w)
  linarith

/-- The constant `B` of the absorbed error terms. -/
def thm2B (R : ℝ) (hR : 0 < R) : ℝ :=
  Real.sqrt 50 * (2 * R) *
      (4 * SchwartzMap.seminorm ℝ 0 0 (crChi R hR)
        + SchwartzMap.seminorm ℝ 0 0 (dχ (dχ (crChi R hR)))
        + 2 * SchwartzMap.seminorm ℝ 0 0 (dχ (crChi R hR))
        + 2 * SchwartzMap.seminorm ℝ 0 0 (dχ (crChi R hR))
        + 2 * SchwartzMap.seminorm ℝ 1 0 (dχ (crChi R hR)))
    + cutK (crChi R hR)

/-- The threshold `M₀ = max 1 (2B)²` of Theorem 2. -/
def thm2M0 (R : ℝ) (hR : 0 < R) : ℝ := max 1 ((2 * thm2B R hR) ^ 2)

/-- The constant `C = 2 √50 (2R) sup|χ_R|` of Theorem 2. -/
def thm2C (R : ℝ) (hR : 0 < R) : ℝ :=
  2 * (Real.sqrt 50 * (2 * R) * SchwartzMap.seminorm ℝ 0 0 (crChi R hR))

/-- **Caro–Rogers Theorem 2 on `𝓢(ℝ³)`, explicit constants**: for `R ≥ 1`, `M ≥ M₀(R)`,
`τ > 8MR` and `u ∈ 𝓢(ℝ³)` vanishing on `{|x₂| > R}`,
`‖u‖_{Y^{1/2}} ≤ C(R) ‖e^{φ}(-Δ)(e^{-φ}u)‖_{Y^{-1/2}}`, `φ = τ x₂ + M x₂²/2`. -/
theorem crY_half_le_crPPhi (hR : 1 ≤ R) (hM : thm2M0 R (by linarith) ≤ M)
    (hτ : 8 * M * R < τ) (u : 𝓢(R3, ℂ)) (hu : ∀ x : R3, R < |x 2| → u x = 0) :
    crY M τ (1 / 2) u ≤ thm2C R (by linarith) * crY M τ (-(1 / 2)) (crPPhi τ M u) := by
  have hR0 : 0 < R := by linarith
  set χ := crChi R hR0 with hχ
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hMτ : M ≤ τ := by linarith
  set w := crMD M τ (-(1 / 2)) u with hw
  set s := Real.sqrt M with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hM1
  have hMs : M = s ^ 2 := by rw [hs, Real.sq_sqrt hM0.le]
  -- `Y^{1/2} u = Y¹ w` and the split `w = χ w + [m^{-1/2}, χ] u`
  have hYw : crY M τ (1 / 2) u = crY M τ 1 w := by
    rw [hw, crY_crMD hM0 hτ0]; norm_num
  have hχu : mulChi χ u = u := mulChi_crChi_of_support hR0 hu
  have hsplitw : w = mulChi χ w + cutComm M τ (-(1 / 2)) χ u := by
    rw [cutComm, hχu, ← hw]; abel
  have hsplit : crY M τ 1 w ≤ crY M τ 1 (mulChi χ w) + crY M τ 1 (cutComm M τ (-(1 / 2)) χ u) := by
    conv_lhs => rw [hsplitw]
    exact crY_add_le _ _ _
  have hY2 := crY_one_cutComm_le hM1 hMτ χ u
  have hMR0 : 0 < M * R := by positivity
  have h4MR : 2 * M * (2 * R) < τ := by linarith
  have hY1 := crY_one_le_crPPhi hM1 (by linarith : (1 : ℝ) ≤ 2 * R) h4MR (mulChi χ w)
    (mulChi_crChi_support hR0 w)
  -- the Leibniz expansion and its terms
  have hnP := norm_crPPhi_mulChi_le hτ0.le hM0.le χ w
  have b0 := norm_mulChi_le (norm_le_seminorm_zero χ) (crPPhi τ M w)
  have b2 := norm_mulChi_le (norm_le_seminorm_zero (dχ (dχ χ))) w
  have b1 := norm_mulChi_le (norm_le_seminorm_zero (dχ χ)) (∂_{e2} w)
  have b1' := norm_mulChi_le (norm_le_seminorm_zero (dχ χ)) w
  have b3 := norm_mulX2_mulChi_le (abs_mul_norm_le_seminorm_one (dχ χ)) w
  have hnP' : ‖(crPPhi τ M (mulChi χ w)).toLp 2‖ ≤
      SchwartzMap.seminorm ℝ 0 0 χ * ‖(crPPhi τ M w).toLp 2‖
        + SchwartzMap.seminorm ℝ 0 0 (dχ (dχ χ)) * ‖w.toLp 2‖
        + 2 * (SchwartzMap.seminorm ℝ 0 0 (dχ χ) * ‖(∂_{e2} w).toLp 2‖)
        + 2 * τ * (SchwartzMap.seminorm ℝ 0 0 (dχ χ) * ‖w.toLp 2‖)
        + 2 * M * (SchwartzMap.seminorm ℝ 1 0 (dχ χ) * ‖w.toLp 2‖) := by
    have := mul_le_mul_of_nonneg_left b1' (by positivity : (0 : ℝ) ≤ 2 * τ)
    have := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 2 * M)
    linarith
  -- `P_φ w = m^{-1/2}(P_φ u) + [P_φ, m^{-1/2}] u`
  have hnPw : ‖(crPPhi τ M w).toLp 2‖ ≤ crY M τ (-(1 / 2)) (crPPhi τ M u)
      + ‖(crPPhi τ M w - crMD M τ (-(1 / 2)) (crPPhi τ M u)).toLp 2‖ := by
    have := norm_toL2_add_le (crMD M τ (-(1 / 2)) (crPPhi τ M u))
      (crPPhi τ M w - crMD M τ (-(1 / 2)) (crPPhi τ M u))
    rwa [add_sub_cancel] at this
  have hC := norm_crPPhi_comm_le hM1 hR hτ u hu
  have hwn : s * τ * ‖w.toLp 2‖ ≤ crY M τ (1 / 2) u := crY_neg_half_le hM0 hτ0 u
  have hDw : τ * ‖(∂_{e2} w).toLp 2‖ ≤ s * crY M τ (1 / 2) u := by
    have hD : ∂_{e2} w = crMD M τ (-(1 / 2)) (∂_{e2} u) := by
      rw [hw, crMD, lineDerivOp_fourierMultiplierCLM (hasTemperateGrowth_crSymC hM0 hτ0 _)]
    have h := crY_neg_half_lineDeriv_le hM0 hτ0 u
    rw [crY, ← hD] at h
    have := mul_le_mul_of_nonneg_left h hτ0.le
    rwa [show τ * (s / τ * crY M τ (1 / 2) u) = s * crY M τ (1 / 2) u by field_simp] at this
  have hbig : 2 * (Real.sqrt 50 * (2 * R) *
      (4 * SchwartzMap.seminorm ℝ 0 0 χ + SchwartzMap.seminorm ℝ 0 0 (dχ (dχ χ))
        + 2 * SchwartzMap.seminorm ℝ 0 0 (dχ χ) + 2 * SchwartzMap.seminorm ℝ 0 0 (dχ χ)
        + 2 * SchwartzMap.seminorm ℝ 1 0 (dχ χ)) + cutK χ) ≤ s := by
    have hB0 : 0 ≤ thm2B R hR0 := by unfold thm2B; have := cutK_nonneg (crChi R hR0); positivity
    have h2 : (2 * thm2B R hR0) ^ 2 ≤ M := (le_max_right _ _).trans hM
    have : 2 * thm2B R hR0 ≤ s := by
      rw [hs]; exact Real.le_sqrt_of_sq_le h2
    simpa [thm2B, hχ] using this
  rw [hYw] at hwn hDw hC hY2 ⊢
  have := thm2_arith hs1 hMs hMτ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (cutK_nonneg χ) (crY_nonneg _ _) (norm_nonneg _)
    hsplit hY2 hY1 hnP' hnPw hC hwn hDw hbig
  simpa [thm2C, hχ] using this

/-- **Caro–Rogers Theorem 2 on `𝓢(ℝ³)`**: for every `R ≥ 1` there are `M₀ ≥ 1` and `C ≥ 0` such
that for `M ≥ M₀`, `τ > 8MR` and `u ∈ 𝓢(ℝ³)` vanishing on `{|x₂| > R}`,
`‖u‖_{Y^{1/2}} ≤ C ‖e^{φ}(-Δ)(e^{-φ}u)‖_{Y^{-1/2}}`. -/
theorem caroRogers_theorem2 {R : ℝ} (hR : 1 ≤ R) :
    ∃ M₀ C : ℝ, 1 ≤ M₀ ∧ 0 ≤ C ∧ ∀ M τ : ℝ, M₀ ≤ M → 8 * M * R < τ →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < |x 2| → u x = 0) →
        crY M τ (1 / 2) u ≤ C * crY M τ (-(1 / 2)) (crPPhi τ M u) := by
  have hR0 : 0 < R := by linarith
  refine ⟨thm2M0 R hR0, thm2C R hR0, le_max_left _ _, by unfold thm2C; positivity,
    fun M τ hM hτ u hu ↦ crY_half_le_crPPhi hR hM hτ u hu⟩

end Theorem2

end MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
