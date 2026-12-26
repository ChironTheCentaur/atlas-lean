/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

/-!
# Caro–Rogers Lemma 2.1 on `ℝ³` in `Y^{1/2}` form (AH78, rung R5e)

Caro–Rogers, *Global uniqueness for the Calderón problem with Lipschitz conductivities*,
Forum Math. Pi **4** (2016) e2 (arXiv:1411.8001v2), Lemma 2.1, in the normal-form setting of
the `ℝ³` chain: the weak first-order potential pairing of the contract module
`CaroRogersProp24R3Contract`,
`⟨q u, v⟩ = ∫ |a|² u v̄ - Σⱼ ∫ aⱼ (∂ⱼu v̄ + u ∂ⱼv̄)`,
is small against the `Y^{1/2}` norms of `CaroRogersFourierMultiplier3D`:

`|⟨q u, v⟩| ≤ 9 (A + A²) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}` for `1 ≤ M ≤ τ`, `|aⱼ| ≤ A`.

## Main results

* `norm_toL2_le_beta_crY`: `‖v‖_{L²} ≤ (√M τ)^{-1/2} ‖v‖_{Y^{1/2}}`.
* `norm_lineDeriv_toL2_le_crY`: `‖∂ⱼu‖_{L²} ≤ (2τ/√M)^{1/2} ‖u‖_{Y^{1/2}}` for `0 < M ≤ τ`
  (from `|k|⁴ ≤ (4τ²/M) m(k)²`: split `|k|² ≤ 2τ²` / `|k|² > 2τ²`).
* `integral_norm_mul_norm_le`: Cauchy–Schwarz `∫ |f| |g| ≤ ‖f‖_{L²} ‖g‖_{L²}` on `𝓢`.
* `norm_crQForm_le` (**Lemma 2.1, `Y` form**, the statement fixed in `R5_INTERFACE.md`).

No support hypothesis is needed: the bound is global on `𝓢(ℝ³)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {M τ : ℝ}

/-- `crSym M τ (-1/2) = (m⁴ root)⁻¹`, written through `S^{1/4}` with `S = crSymSq`. -/
theorem crSym_neg_half_eq (hM : 0 < M) (hτ : 0 < τ) (ξ : R3) :
    crSym M τ (-(1 / 2)) ξ = (crSymSq M τ (freq ξ) ^ ((1 : ℝ) / 4))⁻¹ := by
  unfold crSym
  rw [← Real.rpow_neg (crSymSq_pos hM hτ _).le]
  norm_num

theorem rpow_quarter_pow_four {S : ℝ} (hS : 0 ≤ S) : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num

/-- `‖v‖_{L²} ≤ β ‖v‖_{Y^{1/2}}`, `β = (√M τ)^{-1/2}`. -/
theorem norm_toL2_le_beta_crY (hM : 0 < M) (hτ : 0 < τ) (v : 𝓢(R3, ℂ)) :
    ‖v.toLp 2‖ ≤ Real.sqrt (1 / (Real.sqrt M * τ)) * crY M τ (1 / 2) v := by
  have h := crY_le_of_crSym_le hM hτ (s := 0) (t := 1 / 2)
    (C := Real.sqrt (1 / (Real.sqrt M * τ))) (fun ξ ↦ by
      have hS := crSymSq_pos hM hτ (freq ξ)
      have hge := crSymSq_ge hM τ (freq ξ)
      set S := crSymSq M τ (freq ξ)
      have h4 : 0 < S ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hS _
      rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, crSym_neg_half_eq hM hτ,
        inv_le_iff_one_le_mul₀ h4]
      have hb : 0 ≤ Real.sqrt (1 / (Real.sqrt M * τ)) := Real.sqrt_nonneg _
      have hsM := Real.sqrt_pos.mpr hM
      have hsq : Real.sqrt (1 / (Real.sqrt M * τ)) ^ 2 = 1 / (Real.sqrt M * τ) :=
        Real.sq_sqrt (by positivity)
      have hsM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
      rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (4 : ℕ) ≠ 0),
        one_pow, mul_pow,
        rpow_quarter_pow_four hS.le, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
      rw [div_pow, one_pow, mul_pow, hsM2, one_div, inv_mul_eq_div, one_le_div (by positivity)]
      linarith) v
  simpa using h

/-- Pointwise symbol bound behind `‖∂ⱼu‖`: `|k|⁴ ≤ (4τ²/M) m(k)²` for `0 < M ≤ τ`. -/
theorem norm_freq_pow_four_le (hM : 0 < M) (hMτ : M ≤ τ) (k : R3) :
    (‖k‖ ^ 2) ^ 2 ≤ 4 * τ ^ 2 / M * crSymSq M τ k := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  set r := ‖k‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  rw [crSymSq, ← hr]
  have hMi : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
  have h2 : 0 ≤ M⁻¹ * τ ^ 2 * k 2 ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  have hexp : 4 * τ ^ 2 * (M⁻¹ * (r - τ ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * k 2 ^ 2 + M * τ ^ 2) =
      4 * τ ^ 2 * (M⁻¹ * (r - τ ^ 2) ^ 2) + 4 * τ ^ 2 * (M⁻¹ * τ ^ 2 * k 2 ^ 2) +
        4 * M * τ ^ 4 := by ring
  rw [hexp]
  have h3 : 0 ≤ 4 * τ ^ 2 * (M⁻¹ * τ ^ 2 * k 2 ^ 2) := by positivity
  rcases le_or_gt r (2 * τ ^ 2) with hle | hgt
  · have h1 : 0 ≤ 4 * τ ^ 2 * (M⁻¹ * (r - τ ^ 2) ^ 2) := by positivity
    have : r ^ 2 ≤ (2 * τ ^ 2) ^ 2 := pow_le_pow_left₀ hr0 hle 2
    nlinarith
  · -- `r - τ² ≥ r/2`, so `4τ² M⁻¹ (r-τ²)² ≥ τ² M⁻¹ r² ≥ M r²` (as `τ ≥ M`).
    have hh : r / 2 ≤ r - τ ^ 2 := by linarith
    have hsq : (r / 2) ^ 2 ≤ (r - τ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
    have hMτ2 : M ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hM.le hMτ 2
    have hA : 4 * τ ^ 2 * (M⁻¹ * (r / 2) ^ 2) ≤ 4 * τ ^ 2 * (M⁻¹ * (r - τ ^ 2) ^ 2) := by
      have : 0 ≤ 4 * τ ^ 2 * M⁻¹ := by positivity
      nlinarith
    have hB : M * r ^ 2 ≤ 4 * τ ^ 2 * (M⁻¹ * (r / 2) ^ 2) := by
      have e : 4 * τ ^ 2 * (M⁻¹ * (r / 2) ^ 2) = τ ^ 2 * r ^ 2 * M⁻¹ := by ring
      rw [e, le_mul_inv_iff₀ hM]
      have : M ^ 2 * r ^ 2 ≤ τ ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hMτ2 (by positivity)
      nlinarith
    have h4 : 0 ≤ 4 * M * τ ^ 4 := by positivity
    have : r ^ 2 * M = M * r ^ 2 := by ring
    linarith

/-- `∂_{eⱼ}` is the Fourier multiplier with symbol `2πi ξⱼ`. -/
theorem lineDeriv_ej_eq_fourierMultiplierCLM (j : Fin 3) (u : 𝓢(R3, ℂ)) :
    ∂_{ej j} u = fourierMultiplierCLM ℂ
      (fun ξ : R3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ)) u := by
  have hi : (fun ξ : R3 ↦ (2 * π * Complex.I) *
      ((inner ℝ ξ (ej j) : ℝ) : ℂ)).HasTemperateGrowth := by
    have := Function.hasTemperateGrowth_inner_left (ej j)
    fun_prop
  have h : 𝓕 (∂_{ej j} u) = 𝓕 (fourierMultiplierCLM ℂ
      (fun ξ : R3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ)) u) := by
    ext ξ
    rw [fourier_fourierMultiplierCLM, smulLeftCLM_apply_apply hi, fourier_lineDerivOp_eq]
    simp [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left (ej j)),
      Complex.real_smul]
    ring
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-- `∂_{eⱼ}` as a Fourier multiplier composed with `m(D)^{1/2}`. -/
theorem lineDeriv_eq_mult_crMD (hM : 0 < M) (hτ : 0 < τ) (j : Fin 3) (u : 𝓢(R3, ℂ)) :
    ∂_{ej j} u = fourierMultiplierCLM ℂ
      (fun ξ ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) * crSymC M τ (-(1 / 2)) ξ)
      (crMD M τ (1 / 2) u) := by
  have hg : (fun ξ : R3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) *
      crSymC M τ (-(1 / 2)) ξ).HasTemperateGrowth := by
    have := hasTemperateGrowth_crSymC hM hτ (-(1 / 2))
    have := Function.hasTemperateGrowth_inner_left (ej j)
    fun_prop
  rw [crMD, fourierMultiplierCLM_fourierMultiplierCLM_apply hg (hasTemperateGrowth_crSymC hM hτ _),
    lineDeriv_ej_eq_fourierMultiplierCLM]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, crSymC]
  have h1 : crSym M τ (-(1 / 2)) ξ * crSym M τ (1 / 2) ξ = 1 := by
    rw [← crSym_add hM hτ]; norm_num
  rw [mul_assoc _ (((crSym M τ (-(1 / 2)) ξ : ℝ) : ℂ)), ← Complex.ofReal_mul, h1]
  simp


theorem sq_apply_le_norm_sq (k : R3) (j : Fin 3) : k j ^ 2 ≤ ‖k‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have := Finset.single_le_sum (f := fun i ↦ ‖k i‖ ^ 2) (fun i _ ↦ by positivity)
    (Finset.mem_univ j)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- **Derivative bound**: `‖∂ⱼu‖_{L²} ≤ (2τ/√M)^{1/2} ‖u‖_{Y^{1/2}}` for `0 < M ≤ τ`. -/
theorem norm_lineDeriv_toL2_le_crY (hM : 0 < M) (hMτ : M ≤ τ) (j : Fin 3) (u : 𝓢(R3, ℂ)) :
    ‖(∂_{ej j} u).toLp 2‖ ≤ Real.sqrt (2 * τ / Real.sqrt M) * crY M τ (1 / 2) u := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  have hg : (fun ξ : R3 ↦ (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) *
      crSymC M τ (-(1 / 2)) ξ).HasTemperateGrowth := by
    have := hasTemperateGrowth_crSymC hM hτ (-(1 / 2))
    have := Function.hasTemperateGrowth_inner_left (ej j)
    fun_prop
  rw [lineDeriv_eq_mult_crMD hM hτ j u]
  refine norm_fourierMultiplierCLM_toL2_le hg (fun ξ ↦ ?_) _
  have hS := crSymSq_pos hM hτ (freq ξ)
  set S := crSymSq M τ (freq ξ) with hSdef
  have h4 : 0 < S ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hS _
  have hk : (2 * π) * inner ℝ ξ (ej j) = freq ξ j := by
    simp [freq, ej, EuclideanSpace.inner_single_right]
  have hnorm : ‖(2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) * crSymC M τ (-(1 / 2)) ξ‖ =
      |freq ξ j| * (S ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [norm_mul, norm_mul, crSymC, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (crSym_pos hM hτ _ ξ).le, crSym_neg_half_eq hM hτ, ← hk, abs_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos, Real.norm_eq_abs, hSdef]
  rw [hnorm, mul_inv_le_iff₀ h4]
  have hα : 0 ≤ Real.sqrt (2 * τ / Real.sqrt M) := Real.sqrt_nonneg _
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0), mul_pow,
    rpow_quarter_pow_four hS.le, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
    Real.sq_sqrt (by positivity), sq_abs]
  have hsM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have e : (2 * τ / Real.sqrt M) ^ 2 = 4 * τ ^ 2 / M := by rw [div_pow, hsM2]; ring
  rw [e]
  have h1 := sq_apply_le_norm_sq (freq ξ) j
  have h2 : (freq ξ j ^ 2) ^ 2 ≤ (‖freq ξ‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := norm_freq_pow_four_le hM hMτ (freq ξ)
  linarith

/-- Cauchy–Schwarz on `𝓢`: `∫ |f| |g| ≤ ‖f‖_{L²} ‖g‖_{L²}`. -/
theorem integral_norm_mul_norm_le (f g : 𝓢(R3, ℂ)) :
    ∫ x, ‖f x‖ * ‖g x‖ ≤ ‖f.toLp 2‖ * ‖g.toLp 2‖ := by
  have hf : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) := by
    simpa using (f.memLp 2).norm
  have hg : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal 2) := by
    simpa using (g.memLp 2).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure R3))
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x ↦ norm_nonneg (f x))
    (Filter.Eventually.of_forall fun x ↦ norm_nonneg (g x)) hf hg
  have ef : ∀ h : 𝓢(R3, ℂ), (∫ x, ‖h x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖h.toLp 2‖ := fun h ↦ by
    have : (∫ x, ‖h x‖ ^ (2 : ℝ)) = ‖h.toLp 2‖ ^ 2 := by
      rw [norm_toL2_sq]; congr 1; funext x; exact Real.rpow_natCast _ 2
    rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rwa [ef, ef] at h


theorem integrable_norm_mul_norm (f g : 𝓢(R3, ℂ)) : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) := by
  refine (g.integrable.norm).bdd_mul (c := ‖f.toBoundedContinuousFunction‖)
    f.continuous.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_norm]
  exact f.toBoundedContinuousFunction.norm_coe_le_norm x

/-- `|∫ c f ḡ| ≤ C ∫ |f||g|` for a pointwise bound `|c| ≤ C`. -/
theorem norm_integral_mul_le {c : R3 → ℂ} {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (f g : 𝓢(R3, ℂ)) :
    ‖∫ x, c x * f x * conj (g x)‖ ≤ C * (‖f.toLp 2‖ * ‖g.toLp 2‖) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  have hI : Integrable (fun x ↦ C * (‖f x‖ * ‖g x‖)) := (integrable_norm_mul_norm f g).const_mul C
  have hb : ∀ x, ‖c x * f x * conj (g x)‖ ≤ C * (‖f x‖ * ‖g x‖) := fun x ↦ by
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc x) (by positivity)
  have h1 : ‖∫ x, c x * f x * conj (g x)‖ ≤ ∫ x, C * (‖f x‖ * ‖g x‖) :=
    norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall hb)
  have h2 : ∫ x, C * (‖f x‖ * ‖g x‖) = C * ∫ x, ‖f x‖ * ‖g x‖ := integral_const_mul _ _
  have h3 := mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le f g) hC
  linarith

/-- The `j`-th first-order term: `|∫ aⱼ (∂ⱼu v̄ + u ∂ⱼv̄)| ≤ A (‖∂ⱼu‖ ‖v‖ + ‖u‖ ‖∂ⱼv‖)`. -/
theorem norm_integral_first_order_le {b : R3 → ℝ} {A : ℝ} (hb : ∀ x, |b x| ≤ A) (j : Fin 3)
    (u v : 𝓢(R3, ℂ)) :
    ‖∫ x, ((b x : ℝ) : ℂ) * (∂_{ej j} u x * conj (v x) + u x * conj (∂_{ej j} v x))‖ ≤
      A * (‖(∂_{ej j} u).toLp 2‖ * ‖v.toLp 2‖ + ‖u.toLp 2‖ * ‖(∂_{ej j} v).toLp 2‖) := by
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (hb 0)
  calc _ ≤ ∫ x, A * (‖∂_{ej j} u x‖ * ‖v x‖ + ‖u x‖ * ‖∂_{ej j} v x‖) := by
        refine norm_integral_le_of_norm_le
          (((integrable_norm_mul_norm _ v).add (integrable_norm_mul_norm u _)).const_mul A)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (hb x) ?_ (norm_nonneg _) hA
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    _ = A * ((∫ x, ‖∂_{ej j} u x‖ * ‖v x‖) + ∫ x, ‖u x‖ * ‖∂_{ej j} v x‖) := by
        rw [integral_const_mul, integral_add (integrable_norm_mul_norm _ v)
          (integrable_norm_mul_norm u _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (integral_norm_mul_norm_le _ v)
          (integral_norm_mul_norm_le u _)) hA

/-- **Caro–Rogers Lemma 2.1 (`ℝ³`, `Y^{1/2}` form).** For `1 ≤ M ≤ τ` and a continuous vector
field with `|aⱼ| ≤ A`,
`|⟨q u, v⟩| ≤ 9 (A + A²) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}`. -/
theorem norm_crQForm_le {M τ A : ℝ} (hM : 1 ≤ M) (hMτ : M ≤ τ) (hA : 0 ≤ A)
    (a : R3 → Fin 3 → ℝ) (_ha : Continuous a) (haA : ∀ x j, |a x j| ≤ A) (u v : 𝓢(R3, ℂ)) :
    ‖crQForm a u v‖ ≤ 9 * (A + A ^ 2) / Real.sqrt M * crY M τ (1 / 2) u * crY M τ (1 / 2) v := by
  have hM0 : 0 < M := by linarith
  have hτ : 0 < τ := by linarith
  set α := Real.sqrt (2 * τ / Real.sqrt M)
  set β := Real.sqrt (1 / (Real.sqrt M * τ))
  set Yu := crY M τ (1 / 2) u
  set Yv := crY M τ (1 / 2) v
  have hYu : 0 ≤ Yu := crY_nonneg _ _
  have hYv : 0 ≤ Yv := crY_nonneg _ _
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hsM := Real.sqrt_pos.mpr hM0
  have hsM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  -- constants
  have hβ2 : β ^ 2 ≤ 1 / Real.sqrt M := by
    rw [Real.sq_sqrt (by positivity)]
    exact one_div_le_one_div_of_le hsM (le_mul_of_one_le_right hsM.le (by linarith))
  have hαβ : α * β ≤ (3 / 2) / Real.sqrt M := by
    have e : (α * β) ^ 2 = 2 / M := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
      rw [hsM2]
    have : (α * β) ^ 2 ≤ ((3 / 2) / Real.sqrt M) ^ 2 := by
      rw [e, div_pow, hsM2]
      exact div_le_div_of_nonneg_right (by norm_num) hM0.le
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
  -- L² and derivative bounds
  have hu0 := norm_toL2_le_beta_crY hM0 hτ u
  have hv0 := norm_toL2_le_beta_crY hM0 hτ v
  have hu1 := fun j ↦ norm_lineDeriv_toL2_le_crY hM0 hMτ j u
  have hv1 := fun j ↦ norm_lineDeriv_toL2_le_crY hM0 hMτ j v
  -- zeroth-order term
  have h0 : ‖∫ x, ((∑ j, a x j ^ 2 : ℝ) : ℂ) * u x * conj (v x)‖ ≤ 3 * A ^ 2 * β ^ 2 * Yu * Yv := by
    have hc : ∀ x, ‖((∑ j, a x j ^ 2 : ℝ) : ℂ)‖ ≤ 3 * A ^ 2 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Fin.sum_univ_three]
      have := fun j ↦ (sq_le_sq₀ (abs_nonneg _) hA).2 (haA x j)
      simp only [sq_abs] at this
      linarith [this 0, this 1, this 2]
    refine (norm_integral_mul_le hc u v).trans ?_
    have : ‖u.toLp 2‖ * ‖v.toLp 2‖ ≤ (β * Yu) * (β * Yv) :=
      mul_le_mul hu0 hv0 (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * A ^ 2)]
  -- first-order terms
  have h1 : ∀ j : Fin 3, ‖∫ x, ((a x j : ℝ) : ℂ) * (∂_{ej j} u x * conj (v x) +
      u x * conj (∂_{ej j} v x))‖ ≤ 2 * A * (α * β) * Yu * Yv := fun j ↦ by
    refine (norm_integral_first_order_le (fun x ↦ haA x j) j u v).trans ?_
    have p1 : ‖(∂_{ej j} u).toLp 2‖ * ‖v.toLp 2‖ ≤ (α * Yu) * (β * Yv) :=
      mul_le_mul (hu1 j) hv0 (norm_nonneg _) (by positivity)
    have p2 : ‖u.toLp 2‖ * ‖(∂_{ej j} v).toLp 2‖ ≤ (β * Yu) * (α * Yv) :=
      mul_le_mul hu0 (hv1 j) (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left (add_le_add p1 p2) hA
    have e : A * (α * Yu * (β * Yv) + β * Yu * (α * Yv)) = 2 * A * (α * β) * Yu * Yv := by ring
    linarith
  -- assemble
  have hsum : ‖crQForm a u v‖ ≤ 3 * A ^ 2 * β ^ 2 * Yu * Yv + 3 * (2 * A * (α * β) * Yu * Yv) := by
    unfold crQForm
    refine (norm_sub_le _ _).trans (add_le_add h0 ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2]
  have hYY : 0 ≤ Yu * Yv := by positivity
  have k1 : 3 * A ^ 2 * β ^ 2 * Yu * Yv ≤ 3 * A ^ 2 * (1 / Real.sqrt M) * (Yu * Yv) := by
    have := mul_le_mul_of_nonneg_left hβ2 (by positivity : (0 : ℝ) ≤ 3 * A ^ 2)
    have := mul_le_mul_of_nonneg_right this hYY
    linarith [show 3 * A ^ 2 * β ^ 2 * Yu * Yv = 3 * A ^ 2 * β ^ 2 * (Yu * Yv) by ring]
  have k2 : 3 * (2 * A * (α * β) * Yu * Yv) ≤ 6 * A * ((3 / 2) / Real.sqrt M) * (Yu * Yv) := by
    have := mul_le_mul_of_nonneg_left hαβ (by positivity : (0 : ℝ) ≤ 6 * A)
    have := mul_le_mul_of_nonneg_right this hYY
    linarith [show 3 * (2 * A * (α * β) * Yu * Yv) = 6 * A * (α * β) * (Yu * Yv) by ring]
  have e : 9 * (A + A ^ 2) / Real.sqrt M * Yu * Yv =
      3 * A ^ 2 * (1 / Real.sqrt M) * (Yu * Yv) + 6 * A * ((3 / 2) / Real.sqrt M) * (Yu * Yv) +
        6 * A ^ 2 * (1 / Real.sqrt M) * (Yu * Yv) := by ring
  have k3 : 0 ≤ 6 * A ^ 2 * (1 / Real.sqrt M) * (Yu * Yv) := by positivity
  linarith

end MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D
