/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D

/-!
# Caro–Rogers Lemma 4.4 on `𝓢(ℝ³)` (AH78, rung 3a)

WIP.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian
open scoped SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `L²` and `Y^s` norm helpers -/

section Norms

theorem norm_toL2_add_le (f g : 𝓢(R3, ℂ)) : ‖(f + g).toLp 2‖ ≤ ‖f.toLp 2‖ + ‖g.toLp 2‖ := by
  have h : (f + g).toLp 2 (volume : Measure R3) = f.toLp 2 volume + g.toLp 2 volume :=
    (toLpCLM ℂ ℂ 2 (volume : Measure R3)).map_add f g
  rw [h]; exact norm_add_le _ _

theorem norm_toL2_sub_le (f g : 𝓢(R3, ℂ)) : ‖(f - g).toLp 2‖ ≤ ‖f.toLp 2‖ + ‖g.toLp 2‖ := by
  have h : (f - g).toLp 2 (volume : Measure R3) = f.toLp 2 volume - g.toLp 2 volume :=
    (toLpCLM ℂ ℂ 2 (volume : Measure R3)).map_sub f g
  rw [h]; exact norm_sub_le _ _

theorem norm_toL2_smul (c : ℂ) (f : 𝓢(R3, ℂ)) : ‖(c • f).toLp 2‖ = ‖c‖ * ‖f.toLp 2‖ := by
  have h : (c • f).toLp 2 (volume : Measure R3) = c • f.toLp 2 volume :=
    (toLpCLM ℂ ℂ 2 (volume : Measure R3)).map_smul c f
  rw [h, norm_smul]

variable {M τ : ℝ}

theorem crY_crMD (hM : 0 < M) (hτ : 0 < τ) (s t : ℝ) (u : 𝓢(R3, ℂ)) :
    crY M τ t (crMD M τ s u) = crY M τ (s + t) u := by
  rw [crY, crMD_crMD hM hτ, add_comm, crY]

theorem crY_add_le (s : ℝ) (u v : 𝓢(R3, ℂ)) :
    crY M τ s (u + v) ≤ crY M τ s u + crY M τ s v := by
  simp only [crY, map_add]; exact norm_toL2_add_le _ _

theorem crY_sub_le (s : ℝ) (u v : 𝓢(R3, ℂ)) :
    crY M τ s (u - v) ≤ crY M τ s u + crY M τ s v := by
  simp only [crY, map_sub]; exact norm_toL2_sub_le _ _

/-- The `Y^s` integrand: `|m^s 𝓕u|² = m^{2s} |𝓕u|²`. -/
theorem norm_sq_crSym_fourier (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    ‖(smulLeftCLM ℂ (crSymC M τ s) (𝓕 u)) ξ‖ ^ 2 = crSym M τ (2 * s) ξ * ‖𝓕 u ξ‖ ^ 2 := by
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_crSymC hM hτ s), norm_smul, crSymC,
    Complex.norm_real, Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le, two_mul, crSym_add hM hτ]
  ring

theorem integrable_crSym_fourier (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    Integrable (fun ξ ↦ crSym M τ (2 * s) ξ * ‖𝓕 u ξ‖ ^ 2) := by
  have := integrable_norm_sq (smulLeftCLM ℂ (crSymC M τ s) (𝓕 u))
  simpa only [norm_sq_crSym_fourier hM hτ] using this

/-- **Pointwise comparison of `Y^s` norms on the Fourier side.** -/
theorem crY_le_of_fourier_le (hM : 0 < M) (hτ : 0 < τ) {s t C : ℝ} (hC : 0 ≤ C)
    {u v : 𝓢(R3, ℂ)}
    (h : ∀ ξ, crSym M τ (2 * s) ξ * ‖𝓕 u ξ‖ ^ 2 ≤ C ^ 2 * (crSym M τ (2 * t) ξ * ‖𝓕 v ξ‖ ^ 2)) :
    crY M τ s u ≤ C * crY M τ t v := by
  have hsq : crY M τ s u ^ 2 ≤ (C * crY M τ t v) ^ 2 := by
    rw [mul_pow, crY_sq_eq_integral hM hτ, crY_sq_eq_integral hM hτ, ← integral_const_mul]
    exact integral_mono (integrable_crSym_fourier hM hτ s u)
      ((integrable_crSym_fourier hM hτ t v).const_mul _) h
  exact (pow_le_pow_iff_left₀ (crY_nonneg s u) (mul_nonneg hC (crY_nonneg t v)) two_ne_zero).mp hsq

/-- `√M τ ‖u‖_{Y^{-1/2}} ≤ ‖u‖_{Y^{1/2}}` (from `m ≥ √M τ`). -/
theorem crY_neg_half_le (hM : 0 < M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    Real.sqrt M * τ * crY M τ (-(1 / 2)) u ≤ crY M τ (1 / 2) u := by
  have hs : 0 < Real.sqrt M * τ := by positivity
  suffices h : crY M τ (-(1 / 2)) u ≤ (Real.sqrt M * τ)⁻¹ * crY M τ (1 / 2) u by
    calc Real.sqrt M * τ * crY M τ (-(1 / 2)) u
        ≤ Real.sqrt M * τ * ((Real.sqrt M * τ)⁻¹ * crY M τ (1 / 2) u) :=
          mul_le_mul_of_nonneg_left h hs.le
      _ = crY M τ (1 / 2) u := by field_simp
  refine crY_le_of_fourier_le hM hτ (by positivity) fun ξ ↦ ?_
  have hq := crSymSq_ge hM τ (freq ξ)
  have hp := crSymSq_pos hM hτ (freq ξ)
  have e1 : crSym M τ (2 * (1 / 2)) ξ = crSym M τ (2 * -(1 / 2)) ξ * crSymSq M τ (freq ξ) := by
    rw [← crSym_two, ← crSym_add hM hτ]; ring_nf
  rw [e1, inv_pow, mul_pow, Real.sq_sqrt hM.le]
  have h0 := crSym_pos hM hτ (2 * -(1 / 2)) ξ
  have hn := sq_nonneg ‖𝓕 u ξ‖
  rw [show (M * τ ^ 2)⁻¹ * (crSym M τ (2 * -(1 / 2)) ξ * crSymSq M τ (freq ξ) * ‖𝓕 u ξ‖ ^ 2) =
    (crSym M τ (2 * -(1 / 2)) ξ * ‖𝓕 u ξ‖ ^ 2) * (crSymSq M τ (freq ξ) / (M * τ ^ 2)) by
      field_simp]
  have : 1 ≤ crSymSq M τ (freq ξ) / (M * τ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  nlinarith [mul_nonneg h0.le hn]

/-- `‖∂₂u‖_{Y^{-1/2}} ≤ (√M / τ) ‖u‖_{Y^{1/2}}` (from `m² ≥ M⁻¹ τ² k₂²`). -/
theorem crY_neg_half_lineDeriv_le (hM : 0 < M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    crY M τ (-(1 / 2)) (∂_{e2} u) ≤ Real.sqrt M / τ * crY M τ (1 / 2) u := by
  refine crY_le_of_fourier_le hM hτ (by positivity) fun ξ ↦ ?_
  have hp := crSymSq_pos hM hτ (freq ξ)
  have e1 : crSym M τ (2 * (1 / 2)) ξ = crSym M τ (2 * -(1 / 2)) ξ * crSymSq M τ (freq ξ) := by
    rw [← crSym_two, ← crSym_add hM hτ]; ring_nf
  have h0 := crSym_pos hM hτ (2 * -(1 / 2)) ξ
  have hF : ‖𝓕 (∂_{e2} u) ξ‖ ^ 2 = (2 * π * ξ 2) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    have : inner ℝ ξ e2 = ξ 2 := by simp [e2, EuclideanSpace.inner_single_right]
    rw [fourier_lineDerivOp_apply, this]
    simp only [norm_smul, Complex.norm_mul, Complex.norm_I, Real.norm_eq_abs, Complex.norm_ofNat,
      Complex.norm_real, abs_of_pos pi_pos, mul_one]
    rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  have hk : M⁻¹ * τ ^ 2 * (2 * π * ξ 2) ^ 2 ≤ crSymSq M τ (freq ξ) := by
    have : freq ξ 2 = 2 * π * ξ 2 := by simp [freq]
    unfold crSymSq; rw [this]
    have hMi : 0 < M⁻¹ := inv_pos.mpr hM
    nlinarith [sq_nonneg (‖freq ξ‖ ^ 2 - τ ^ 2), mul_pos hM (pow_pos hτ 2)]
  rw [hF, e1, div_pow, Real.sq_sqrt hM.le]
  have hn := sq_nonneg ‖𝓕 u ξ‖
  have key : (2 * π * ξ 2) ^ 2 ≤ M / τ ^ 2 * crSymSq M τ (freq ξ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : M * (M⁻¹ * τ ^ 2 * (2 * π * ξ 2) ^ 2) = τ ^ 2 * (2 * π * ξ 2) ^ 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk hM.le]
  calc crSym M τ (2 * -(1 / 2)) ξ * ((2 * π * ξ 2) ^ 2 * ‖𝓕 u ξ‖ ^ 2)
      = (crSym M τ (2 * -(1 / 2)) ξ * ‖𝓕 u ξ‖ ^ 2) * (2 * π * ξ 2) ^ 2 := by ring
    _ ≤ (crSym M τ (2 * -(1 / 2)) ξ * ‖𝓕 u ξ‖ ^ 2) * (M / τ ^ 2 * crSymSq M τ (freq ξ)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg h0.le hn)
    _ = _ := by ring

/-- `‖x₂ u‖_{L²} ≤ R ‖u‖_{L²}` when `u` vanishes on `{|x₂| > R}`. -/
theorem norm_mulX2_le {R : ℝ} (hR : 0 ≤ R) {u : 𝓢(R3, ℂ)}
    (hu : ∀ x : R3, R < |x 2| → u x = 0) : ‖(mulX2 u).toLp 2‖ ≤ R * ‖u.toLp 2‖ := by
  have h := norm_toL2_sq_le_of_le (f := mulX2 u) (g := u) (c := R) fun x ↦ by
    rw [mulX2_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : R < |x 2|
    · rw [hu x hx]; simp
    · exact mul_le_mul_of_nonneg_right (not_lt.mp hx) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    (by rw [mul_pow]; exact h)

end Norms

/-! ## Section 2: multiplier bounds and the second `ξ₂`-derivative of `m^s` -/

section Second

variable {M τ : ℝ}

/-- `‖g(D) u‖_{L²} ≤ C ‖u‖_{Y^t}` when `|g| ≤ C m^t`. -/
theorem norm_fourierMultiplierCLM_le_crY (hM : 0 < M) (hτ : 0 < τ) {g : R3 → ℂ}
    (hg : g.HasTemperateGrowth) {t C : ℝ} (hC : ∀ ξ, ‖g ξ‖ ≤ C * crSym M τ t ξ)
    (u : 𝓢(R3, ℂ)) :
    ‖(fourierMultiplierCLM ℂ g u).toLp 2‖ ≤ C * crY M τ t u := by
  set h : R3 → ℂ := g * crSymC M τ (-t) with hh_def
  have hh : h.HasTemperateGrowth := hg.mul (hasTemperateGrowth_crSymC hM hτ (-t))
  have e : fourierMultiplierCLM ℂ g u = fourierMultiplierCLM ℂ h (crMD M τ t u) := by
    rw [crMD, fourierMultiplierCLM_fourierMultiplierCLM_apply hh
      (hasTemperateGrowth_crSymC hM hτ t)]
    congr 2
    funext ξ
    simp only [hh_def, Pi.mul_apply, crSymC, mul_assoc, ← Complex.ofReal_mul,
      ← crSym_add hM hτ, neg_add_cancel, crSym_zero, Complex.ofReal_one, mul_one]
  rw [e, crY]
  refine norm_fourierMultiplierCLM_toL2_le hh (fun ξ ↦ ?_) _
  rw [hh_def, Pi.mul_apply, norm_mul, crSymC, Complex.norm_real,
    Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le]
  have h1 := crSym_pos hM hτ (-t) ξ
  calc ‖g ξ‖ * crSym M τ (-t) ξ ≤ C * crSym M τ t ξ * crSym M τ (-t) ξ :=
        mul_le_mul_of_nonneg_right (hC ξ) h1.le
    _ = C := by rw [mul_assoc, ← crSym_add hM hτ, add_neg_cancel, crSym_zero, mul_one]

/-- `∂_{k₂} qD`, the second `k₂`-derivative of `m²`. -/
def qD2 (M τ : ℝ) (k : R3) : ℝ :=
  8 * M⁻¹ * k 2 ^ 2 + 4 * M⁻¹ * (‖k‖ ^ 2 - τ ^ 2) + 2 * M⁻¹ * τ ^ 2

theorem qD_line (M τ : ℝ) (ξ : R3) (t : ℝ) :
    qD M τ (freq (ξ + t • e2)) =
      4 * M⁻¹ * ((2 * π) ^ 2 * (‖ξ‖ ^ 2 + 2 * t * ξ 2 + t ^ 2) - τ ^ 2) * (2 * π * (ξ 2 + t))
        + 2 * M⁻¹ * τ ^ 2 * (2 * π * (ξ 2 + t)) := by
  have hc : ((2 * π) • (ξ + t • e2)) 2 = 2 * π * (ξ 2 + t) := by simp [e2]; ring
  rw [qD, freq, norm_smul, mul_pow, norm_add_e2_sq, hc, Real.norm_of_nonneg (by positivity)]

theorem hasDerivAt_qD_line (M τ : ℝ) (ξ : R3) :
    HasDerivAt (fun t : ℝ ↦ qD M τ (freq (ξ + t • e2))) ((2 * π) * qD2 M τ (freq ξ)) 0 := by
  simp_rw [qD_line]
  have h1 : HasDerivAt (fun t : ℝ ↦ ‖ξ‖ ^ 2 + 2 * t * ξ 2 + t ^ 2) (2 * ξ 2) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul (2 * ξ 2)).const_add (‖ξ‖ ^ 2) |>.add
      ((hasDerivAt_id (0:ℝ)).pow 2)
    convert this using 1
    · funext t; simp; ring
    · simp
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * π * (ξ 2 + t)) (2 * π) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add (ξ 2)).const_mul (2 * π)
    exact this.congr_deriv (mul_one _)
  have h2 := (((h1.const_mul ((2 * π) ^ 2)).sub_const (τ ^ 2)).const_mul (4 * M⁻¹)).mul hl
  have h3 := hl.const_mul (2 * M⁻¹ * τ ^ 2)
  have := h2.add h3
  convert this using 1
  have hn : ‖freq ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    simp [freq, norm_smul, mul_pow, abs_of_pos pi_pos]
  have hk : freq ξ 2 = 2 * π * ξ 2 := by simp [freq]
  simp only [qD2, hn, hk]
  ring

/-- **Explicit second derivative**: `∂²_{ξ₂} m(2πξ)^s =
(s/2)(2π)² ( ((s-2)/2) m^{s-4} qD² + m^{s-2} qD2 )`, evaluated at `2πξ`. -/
theorem fderiv_crSymD_eq (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (ξ : R3) :
    fderiv ℝ (crSymD M τ s) ξ e2 =
      (((s / 2) * (2 * π) ^ 2 * (((s - 2) / 2) * crSym M τ (s - 4) ξ * qD M τ (freq ξ) ^ 2
        + crSym M τ (s - 2) ξ * qD2 M τ (freq ξ)) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (crSymD M τ s) ξ :=
    ((hasTemperateGrowth_crSymD hM hτ s).1.differentiable (by simp)).differentiableAt
  rw [← hd.lineDeriv_eq_fderiv]
  have : lineDeriv ℝ (crSymD M τ s) ξ e2 = deriv (fun t : ℝ ↦ crSymD M τ s (ξ + t • e2)) 0 := rfl
  rw [this]
  have hfun : (fun t : ℝ ↦ crSymD M τ s (ξ + t • e2)) = fun t ↦
      (((s / 2) * crSymSq M τ (freq (ξ + t • e2)) ^ ((s - 2) / 2) *
        ((2 * π) * qD M τ (freq (ξ + t • e2))) : ℝ) : ℂ) := by
    funext t; rw [crSymD_eq hM hτ]; rfl
  have hpos : crSymSq M τ (freq (ξ + (0 : ℝ) • e2)) ≠ 0 := (crSymSq_pos hM hτ _).ne'
  have hP := (hasDerivAt_crSymSq_line M τ ξ).rpow_const (p := (s - 2) / 2) (Or.inl hpos)
  have hR := ((hP.const_mul (s / 2)).mul ((hasDerivAt_qD_line M τ ξ).const_mul (2 * π))).ofReal_comp
  rw [hfun]
  refine hR.deriv.trans ?_
  simp only [zero_smul, add_zero]
  congr 1
  rw [show (s - 2) / 2 - 1 = (s - 4) / 2 by ring]
  simp only [crSym]
  ring

/-- `|qD| ≤ (4/M) m²` once `M ≤ τ`. -/
theorem abs_qD_le_of_le (hM : 0 < M) (hMτ : M ≤ τ) (k : R3) :
    |qD M τ k| ≤ 4 / M * crSymSq M τ k := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  have h := abs_qD_le hM hτ k
  have h1 : 2 / τ ≤ 2 / M := div_le_div_of_nonneg_left (by norm_num) hM hMτ
  have h2 := (crSymSq_pos hM hτ k).le
  calc |qD M τ k| ≤ (2 / τ + 2 / M) * crSymSq M τ k := h
    _ ≤ (2 / M + 2 / M) * crSymSq M τ k := by gcongr
    _ = 4 / M * crSymSq M τ k := by ring

/-- `|qD2| ≤ (12/M²) m²` once `M ≤ τ`. -/
theorem abs_qD2_le (hM : 0 < M) (hMτ : M ≤ τ) (k : R3) :
    |qD2 M τ k| ≤ 12 / M ^ 2 * crSymSq M τ k := by
  set A := ‖k‖ ^ 2 - τ ^ 2
  set b := k 2
  have hq : crSymSq M τ k = M⁻¹ * A ^ 2 + M⁻¹ * τ ^ 2 * b ^ 2 + M * τ ^ 2 := rfl
  have hq2 : qD2 M τ k = 8 * M⁻¹ * b ^ 2 + 4 * M⁻¹ * A + 2 * M⁻¹ * τ ^ 2 := rfl
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have htri : |qD2 M τ k| ≤ 8 * M⁻¹ * b ^ 2 + 4 * M⁻¹ * |A| + 2 * M⁻¹ * τ ^ 2 := by
    rw [hq2]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans ?_) ?_
    · rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 8 * M⁻¹ * b ^ 2), abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < 4 * M⁻¹)]
    · rw [abs_of_nonneg (by positivity)]
  have hτ2 : M ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hM.le hMτ 2
  have key : 0 ≤ 12 * A ^ 2 + 12 * τ ^ 2 * b ^ 2 - 8 * b ^ 2 * M ^ 2 + 10 * τ ^ 2 * M ^ 2
      - 4 * |A| * M ^ 2 := by
    have e1 : 0 ≤ (12 * τ ^ 2 - 8 * M ^ 2) * b ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg M]) (sq_nonneg b)
    have e2 : 0 ≤ 10 * (τ ^ 2 - M ^ 2) * M ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg M)
    have e3 : 0 ≤ 12 * |A| ^ 2 - 4 * |A| * M ^ 2 + 10 * M ^ 2 * M ^ 2 := by
      nlinarith [sq_nonneg (6 * |A| - M ^ 2), sq_nonneg M]
    rw [← sq_abs A]
    nlinarith
  have e : 12 / M ^ 2 * (M⁻¹ * A ^ 2 + M⁻¹ * τ ^ 2 * b ^ 2 + M * τ ^ 2)
      - (8 * M⁻¹ * b ^ 2 + 4 * M⁻¹ * |A| + 2 * M⁻¹ * τ ^ 2) =
      (12 * A ^ 2 + 12 * τ ^ 2 * b ^ 2 - 8 * b ^ 2 * M ^ 2 + 10 * τ ^ 2 * M ^ 2
        - 4 * |A| * M ^ 2) / M ^ 3 := by
    field_simp; ring
  have : 0 ≤ (12 * A ^ 2 + 12 * τ ^ 2 * b ^ 2 - 8 * b ^ 2 * M ^ 2 + 10 * τ ^ 2 * M ^ 2
        - 4 * |A| * M ^ 2) / M ^ 3 := div_nonneg key (by positivity)
  rw [hq]
  linarith

/-- **Second-derivative symbol bound**:
`|∂²_{ξ₂} m^s| ≤ (|s|/2) (2π)² ((8|s-2| + 12)/M²) m^s` once `M ≤ τ`. -/
theorem norm_fderiv_crSymD_le (hM : 0 < M) (hMτ : M ≤ τ) (s : ℝ) (ξ : R3) :
    ‖fderiv ℝ (crSymD M τ s) ξ e2‖ ≤
      |s| / 2 * (2 * π) ^ 2 * ((8 * |s - 2| + 12) / M ^ 2) * crSym M τ s ξ := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  rw [fderiv_crSymD_eq hM hτ, Complex.norm_real, Real.norm_eq_abs]
  have hs4 : crSym M τ s ξ =
      crSym M τ (s - 4) ξ * (crSymSq M τ (freq ξ) * crSymSq M τ (freq ξ)) := by
    rw [← crSym_two, ← crSym_add hM hτ, ← crSym_add hM hτ]; ring_nf
  have hs2 : crSym M τ s ξ = crSym M τ (s - 2) ξ * crSymSq M τ (freq ξ) := by
    rw [← crSym_two, ← crSym_add hM hτ]; ring_nf
  set m2 := crSymSq M τ (freq ξ)
  have hm2 : 0 < m2 := crSymSq_pos hM hτ _
  have p4 := crSym_pos hM hτ (s - 4) ξ
  have p2 := crSym_pos hM hτ (s - 2) ξ
  have hq := abs_qD_le_of_le hM hMτ (freq ξ)
  have hq2 := abs_qD2_le hM hMτ (freq ξ)
  have hqsq : qD M τ (freq ξ) ^ 2 ≤ (4 / M * m2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hX : |(s - 2) / 2 * crSym M τ (s - 4) ξ * qD M τ (freq ξ) ^ 2
      + crSym M τ (s - 2) ξ * qD2 M τ (freq ξ)| ≤ (8 * |s - 2| + 12) / M ^ 2 * crSym M τ s ξ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_two, abs_of_pos p4, abs_of_pos p2,
      abs_of_nonneg (sq_nonneg (qD M τ (freq ξ)))]
    have t1 : |s - 2| / 2 * crSym M τ (s - 4) ξ * qD M τ (freq ξ) ^ 2 ≤
        |s - 2| / 2 * crSym M τ (s - 4) ξ * (4 / M * m2) ^ 2 :=
      mul_le_mul_of_nonneg_left hqsq (by positivity)
    have t2 : crSym M τ (s - 2) ξ * |qD2 M τ (freq ξ)| ≤
        crSym M τ (s - 2) ξ * (12 / M ^ 2 * m2) :=
      mul_le_mul_of_nonneg_left hq2 p2.le
    have e : (8 * |s - 2| + 12) / M ^ 2 * crSym M τ s ξ =
        |s - 2| / 2 * crSym M τ (s - 4) ξ * (4 / M * m2) ^ 2
          + crSym M τ (s - 2) ξ * (12 / M ^ 2 * m2) := by
      rw [show (8 * |s - 2| + 12) / M ^ 2 * crSym M τ s ξ =
        8 * |s - 2| / M ^ 2 * crSym M τ s ξ + 12 / M ^ 2 * crSym M τ s ξ by ring]
      nth_rewrite 1 [hs4]; rw [hs2]
      field_simp; ring
    linarith
  rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos (by positivity : (0:ℝ) < (2 * π) ^ 2)]
  have h0 : 0 ≤ |s| / 2 * (2 * π) ^ 2 := by positivity
  calc |s| / 2 * (2 * π) ^ 2 * |(s - 2) / 2 * crSym M τ (s - 4) ξ * qD M τ (freq ξ) ^ 2
        + crSym M τ (s - 2) ξ * qD2 M τ (freq ξ)|
      ≤ |s| / 2 * (2 * π) ^ 2 * ((8 * |s - 2| + 12) / M ^ 2 * crSym M τ s ξ) :=
        mul_le_mul_of_nonneg_left hX h0
    _ = _ := by ring

/-- **The double commutator** `[x₂, [x₂, m(D)^s]] = (i/2π)² (∂²_{ξ₂} m^s)(D)`. -/
theorem crComm_comm (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    mulX2 (crComm M τ s u) - crComm M τ s (mulX2 u) =
      (Complex.I / (2 * π) * (Complex.I / (2 * π))) •
        fourierMultiplierCLM ℂ (fun ξ ↦ fderiv ℝ (crSymD M τ s) ξ e2) u := by
  have h1 := mulX2_comm_fourierMultiplierCLM (hasTemperateGrowth_crSymD hM hτ s) u
  rw [crComm_eq hM hτ, crComm_eq hM hτ]
  rw [map_smul]
  rw [← smul_sub]
  rw [h1]
  rw [smul_smul]

/-- `‖[x₂, [x₂, m(D)^s]] u‖_{L²} ≤ (|s|/2) ((8|s-2| + 12)/M²) ‖u‖_{Y^s}` once `M ≤ τ`. -/
theorem norm_crComm_comm_le (hM : 0 < M) (hMτ : M ≤ τ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    ‖(mulX2 (crComm M τ s u) - crComm M τ s (mulX2 u)).toLp 2‖ ≤
      |s| / 2 * ((8 * |s - 2| + 12) / M ^ 2) * crY M τ s u := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  rw [crComm_comm hM hτ, norm_toL2_smul]
  have hb := norm_fourierMultiplierCLM_le_crY hM hτ
    (hasTemperateGrowth_fderiv_apply (hasTemperateGrowth_crSymD hM hτ s) e2)
    (norm_fderiv_crSymD_le hM hMτ s) u
  have hn : ‖Complex.I / (2 * π) * (Complex.I / (2 * π))‖ = 1 / (2 * π) ^ 2 := by
    rw [norm_mul, norm_div, Complex.norm_I,
      show ((2 : ℂ) * π) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hn]
  have hp : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  set N := ‖(fourierMultiplierCLM ℂ (fun ξ ↦ fderiv ℝ (crSymD M τ s) ξ e2) u).toLp 2‖
  set K := |s| / 2 * ((8 * |s - 2| + 12) / M ^ 2) * crY M τ s u
  have hb' : N ≤ (2 * π) ^ 2 * K := by
    refine hb.trans (le_of_eq ?_); simp only [K]; ring
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  linarith

end Second

/-! ## Section 3: Caro–Rogers Lemma 4.4 -/

section Lemma44

variable {M τ : ℝ}

/-- `‖[x₂, m(D)^{-1/2}] v‖_{L²} ≤ M⁻¹ ‖v‖_{Y^{-1/2}}` once `M ≤ τ`. -/
theorem norm_crComm_neg_half_le (hM : 0 < M) (hMτ : M ≤ τ) (v : 𝓢(R3, ℂ)) :
    ‖(crComm M τ (-(1 / 2)) v).toLp 2‖ ≤ 1 / M * crY M τ (-(1 / 2)) v := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  have h := crY_crComm_le hM hτ (-(1 / 2)) 0 v
  rw [crY_zero, add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (crY_nonneg _ _))
  have : 1 / τ ≤ 1 / M := one_div_le_one_div_of_le hM hMτ
  rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

/-- `(M^{-1/4} τ^{-1/2})² = (√M τ)⁻¹`. -/
theorem rpow_quarter_sq (hM : 0 < M) (hτ : 0 < τ) :
    (M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ)) ^ 2 = (Real.sqrt M * τ)⁻¹ := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hτ.le, Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg hM.le,
    ← Real.rpow_neg_one τ]
  norm_num

/-- The numerical bookkeeping of Lemma 4.4 (pure real arithmetic). -/
theorem lemma44_arith {M τ R Y y nX nY nZ nW nD : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hτ : 8 * M * R < τ) (hY0 : 0 ≤ Y)
    (hZ : nZ ≤ nD + nW) (hX : nX ≤ 1 / M * (Real.sqrt M / τ * Y)) (hYb : nY ≤ 1 / M * y)
    (hW : nW ≤ 1 / M * (R * (Real.sqrt M * τ)⁻¹ * Y)) (hD : nD ≤ 8 / M ^ 2 * y)
    (hy : Real.sqrt M * τ * y ≤ Y) :
    Real.sqrt M * (2 * M * nX + 2 * τ * M * nY + M ^ 2 * (nZ + nW)) ≤ 4 * Y := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hss : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
  have t1 : Real.sqrt M * (2 * M * nX) ≤ 2 * (M / τ) * Y := by
    calc Real.sqrt M * (2 * M * nX) ≤ Real.sqrt M * (2 * M * (1 / M * (Real.sqrt M / τ * Y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (by positivity)) hsM.le
      _ = 2 * ((Real.sqrt M * Real.sqrt M) / τ) * Y := by field_simp
      _ = 2 * (M / τ) * Y := by rw [hss]
  have t2 : Real.sqrt M * (2 * τ * M * nY) ≤ 2 * Y := by
    calc Real.sqrt M * (2 * τ * M * nY) ≤ Real.sqrt M * (2 * τ * M * (1 / M * y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYb (by positivity)) hsM.le
      _ = 2 * (Real.sqrt M * τ * y) := by field_simp
      _ ≤ 2 * Y := by linarith
  have t3 : Real.sqrt M * (M ^ 2 * nD) ≤ 8 / τ * Y := by
    calc Real.sqrt M * (M ^ 2 * nD) ≤ Real.sqrt M * (M ^ 2 * (8 / M ^ 2 * y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) hsM.le
      _ = 8 / τ * (Real.sqrt M * τ * y) := by field_simp
      _ ≤ 8 / τ * Y := mul_le_mul_of_nonneg_left hy (by positivity)
  have t4 : Real.sqrt M * (M ^ 2 * (2 * nW)) ≤ 2 * (M * R / τ) * Y := by
    calc Real.sqrt M * (M ^ 2 * (2 * nW))
        ≤ Real.sqrt M * (M ^ 2 * (2 * (1 / M * (R * (Real.sqrt M * τ)⁻¹ * Y)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity)) hsM.le
      _ = 2 * (M * R / τ) * Y := by field_simp
  have f1 : M / τ ≤ 1 / 8 := by
    rw [div_le_iff₀ hτ0]; nlinarith
  have f2 : M * R / τ ≤ 1 / 8 := by
    rw [div_le_iff₀ hτ0]; nlinarith
  have f3 : 8 / τ ≤ 1 := by
    rw [div_le_iff₀ hτ0]; nlinarith
  have g1 : 2 * (M / τ) * Y ≤ 1 / 4 * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
  have g2 : 2 * (M * R / τ) * Y ≤ 1 / 4 * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
  have g3 : 8 / τ * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right f3 hY0
  have h5 : M ^ 2 * (nZ + nW) ≤ M ^ 2 * nD + M ^ 2 * (2 * nW) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hZ nW) (sq_nonneg M)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hsM.le
  have e : Real.sqrt M * (2 * M * nX + 2 * τ * M * nY + M ^ 2 * (nZ + nW)) =
      Real.sqrt M * (2 * M * nX) + Real.sqrt M * (2 * τ * M * nY)
        + Real.sqrt M * (M ^ 2 * (nZ + nW)) := by ring
  have e2 : Real.sqrt M * (M ^ 2 * nD + M ^ 2 * (2 * nW)) =
      Real.sqrt M * (M ^ 2 * nD) + Real.sqrt M * (M ^ 2 * (2 * nW)) := by ring
  linarith

/-- **Caro–Rogers Lemma 4.4 on `𝓢(ℝ³)`**: for `M, R ≥ 1`, `τ > 8MR` and `u` vanishing on
`{|x₂| > R}`, `√M ‖[P_φ, m(D)^{-1/2}] u‖_{L²} ≤ 4 ‖u‖_{Y^{1/2}}`. -/
theorem norm_crPPhi_comm_le {R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hτ : 8 * M * R < τ)
    (u : 𝓢(R3, ℂ)) (hu : ∀ x : R3, R < |x 2| → u x = 0) :
    Real.sqrt M * ‖(crPPhi τ M (crMD M τ (-(1 / 2)) u)
      - crMD M τ (-(1 / 2)) (crPPhi τ M u)).toLp 2‖ ≤ 4 * crY M τ (1 / 2) u := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hMτ : M ≤ τ := by linarith
  have hTot : ‖(crPPhi τ M (crMD M τ (-(1 / 2)) u)
      - crMD M τ (-(1 / 2)) (crPPhi τ M u)).toLp 2‖ ≤
        2 * M * ‖(crComm M τ (-(1 / 2)) (∂_{e2} u)).toLp 2‖
          + 2 * τ * M * ‖(crComm M τ (-(1 / 2)) u).toLp 2‖
          + M ^ 2 * (‖(mulX2 (crComm M τ (-(1 / 2)) u)).toLp 2‖
            + ‖(crComm M τ (-(1 / 2)) (mulX2 u)).toLp 2‖) := by
    rw [crPPhi_comm_crMD hM0 hτ0]
    refine (norm_toL2_sub_le _ _).trans ?_
    refine add_le_add ((norm_toL2_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)))
      ?_
    · rw [norm_toL2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [norm_toL2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [norm_toL2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_toL2_add_le _ _) (by positivity)
  have hZ : ‖(mulX2 (crComm M τ (-(1 / 2)) u)).toLp 2‖ ≤
      ‖(mulX2 (crComm M τ (-(1 / 2)) u) - crComm M τ (-(1 / 2)) (mulX2 u)).toLp 2‖
        + ‖(crComm M τ (-(1 / 2)) (mulX2 u)).toLp 2‖ := by
    have := norm_toL2_add_le (mulX2 (crComm M τ (-(1 / 2)) u) - crComm M τ (-(1 / 2)) (mulX2 u))
      (crComm M τ (-(1 / 2)) (mulX2 u))
    rwa [sub_add_cancel] at this
  have hX := (norm_crComm_neg_half_le hM0 hMτ (∂_{e2} u)).trans (mul_le_mul_of_nonneg_left
      (crY_neg_half_lineDeriv_le hM0 hτ0 u) (by positivity))
  have hYb := norm_crComm_neg_half_le hM0 hMτ u
  have hW1 := crY_neg_half_le_norm_toL2 hM0 hτ0 (mulX2 u)
  have h2 := norm_mulX2_le hR0.le hu
  have h3 := norm_toL2_le_crY_half hM0 hτ0 u
  have hk : 0 ≤ M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ) := by positivity
  have hW2 : crY M τ (-(1 / 2)) (mulX2 u) ≤ R * (Real.sqrt M * τ)⁻¹ * crY M τ (1 / 2) u := by
    have := (hW1.trans (mul_le_mul_of_nonneg_left h2 hk)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hR0.le) hk)
    rw [← rpow_quarter_sq hM0 hτ0]
    linarith [show M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ) *
        (R * (M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ) * crY M τ (1 / 2) u)) =
        R * (M ^ (-(1 / 4) : ℝ) * τ ^ (-(1 / 2) : ℝ)) ^ 2 * crY M τ (1 / 2) u by ring]
  have hW := (norm_crComm_neg_half_le hM0 hMτ (mulX2 u)).trans
    (mul_le_mul_of_nonneg_left hW2 (by positivity))
  have hD : ‖(mulX2 (crComm M τ (-(1 / 2)) u) - crComm M τ (-(1 / 2)) (mulX2 u)).toLp 2‖ ≤
      8 / M ^ 2 * crY M τ (-(1 / 2)) u := by
    have := norm_crComm_comm_le hM0 hMτ (-(1 / 2)) u
    have e : |(-(1 / 2) : ℝ)| / 2 * ((8 * |-(1 / 2) - 2| + 12) / M ^ 2) = 8 / M ^ 2 := by
      rw [show (-(1 / 2) : ℝ) - 2 = -(5 / 2) by norm_num, abs_neg, abs_neg,
        abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_of_pos (by norm_num : (0:ℝ) < 5 / 2)]
      ring
    rwa [e] at this
  have hy := crY_neg_half_le hM0 hτ0 u
  exact (mul_le_mul_of_nonneg_left hTot (Real.sqrt_nonneg M)).trans
    (lemma44_arith hM hR hτ (crY_nonneg _ _) hZ hX hYb hW hD hy)

end Lemma44

end MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
