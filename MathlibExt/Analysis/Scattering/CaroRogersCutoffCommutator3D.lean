/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D

/-!
# Cutoff commutators for the Caro–Rogers multiplier on `𝓢(ℝ³)` (AH78, rung 3c)

WIP.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

open MeasureTheory Real SchwartzMap FourierTransform
open scoped SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: multiplication by a function of `x₂` -/

section Mul

theorem hasTemperateGrowth_comp_x2 (χ : 𝓢(ℝ, ℂ)) :
    (fun x : R3 ↦ χ (x 2)).HasTemperateGrowth :=
  χ.hasTemperateGrowth.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasTemperateGrowth

/-- Multiplication by `χ(x₂)` on `𝓢(ℝ³, ℂ)`. -/
def mulChi (χ : 𝓢(ℝ, ℂ)) : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) :=
  smulLeftCLM ℂ (fun x : R3 ↦ χ (x 2))

theorem mulChi_apply (χ : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) (x : R3) : mulChi χ u x = χ (x 2) * u x := by
  rw [mulChi, smulLeftCLM_apply_apply (hasTemperateGrowth_comp_x2 χ), smul_eq_mul]

theorem inner_e2 (x : R3) (η : ℝ) : inner ℝ x (η • e2) = η * x 2 := by
  rw [inner_smul_right]; simp [e2, EuclideanSpace.inner_single_right]

/-- **Fourier transform of `χ(x₂) u`**: `𝓕(χ(x₂) u)(ξ) = ∫ 𝓕χ(η) 𝓕u(ξ - η e₂) dη`. -/
theorem fourier_mulChi (χ : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (mulChi χ u) ξ = ∫ η : ℝ, 𝓕 χ η * 𝓕 u (ξ - η • e2) := by
  have hχ : ∀ y : ℝ, χ y = ∫ η : ℝ, Complex.exp (↑(2 * π * (η * y)) * Complex.I) * 𝓕 χ η :=
    fun y ↦ by
      have h := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f y)
        (FourierTransform.fourierInv_fourier_eq χ : 𝓕⁻ (𝓕 χ) = χ)
      rw [← h, fourierInv_coe, fourierInv_eq]
      congr 1; funext η
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      have : inner ℝ η y = η * y := by simp [mul_comm]
      rw [this]
  set ψ := 𝓕 χ
  set F : R3 → ℝ → ℂ := fun x η ↦
    ψ η * u x * Complex.exp (↑(-2 * π * (inner ℝ x ξ - η * x 2)) * Complex.I) with hF
  have hL : 𝓕 (mulChi χ u) ξ = ∫ x : R3, ∫ η : ℝ, F x η := by
    rw [fourier_coe, fourier_eq']
    congr 1; funext x
    rw [mulChi_apply, hχ, smul_eq_mul, ← integral_mul_const, ← integral_const_mul]
    congr 1; funext η
    simp only [hF]
    rw [show Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I) *
        (Complex.exp (↑(2 * π * (η * x 2)) * Complex.I) * ψ η * u x) =
        ψ η * u x * (Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I) *
          Complex.exp (↑(2 * π * (η * x 2)) * Complex.I)) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hR : (∫ η : ℝ, ψ η * 𝓕 u (ξ - η • e2)) = ∫ η : ℝ, ∫ x : R3, F x η := by
    congr 1; funext η
    have hu : ∀ w, 𝓕 u w = ∫ x : R3, Complex.exp (↑(-2 * π * inner ℝ x w) * Complex.I) • u x :=
      fun w ↦ by rw [fourier_coe, fourier_eq']
    rw [hu, ← integral_const_mul]
    congr 1; funext x
    simp only [hF, smul_eq_mul, inner_sub_right, inner_e2]
    ring
  rw [hL, hR]
  refine integral_integral_swap ?_
  have hcont : Continuous (Function.uncurry F) := by
    simp only [hF]
    have h1 : Continuous fun p : R3 × ℝ ↦ ψ p.2 := ψ.continuous.comp continuous_snd
    have h2 : Continuous fun p : R3 × ℝ ↦ u p.1 := u.continuous.comp continuous_fst
    fun_prop
  refine Integrable.mono' ((u.integrable.norm).mul_prod (ψ.integrable.norm))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.uncurry, hF, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [mul_comm]

end Mul

/-! ## Section 2: a Schur bound for `e₂`-convolutions (in `ℝ≥0∞`) -/

section Schur

open scoped ENNReal

/-- Cauchy–Schwarz against a weight: `(∫ k g)² ≤ (∫ k)(∫ k g²)`. -/
theorem lintegral_mul_sq_le {k g : ℝ → ℝ≥0∞} (hk : Measurable k) (hg : Measurable g) :
    (∫⁻ η, k η * g η) ^ 2 ≤ (∫⁻ η, k η) * ∫⁻ η, k η * g η ^ 2 := by
  have hf1 : Measurable fun η ↦ k η ^ (1 / 2 : ℝ) := hk.pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf1.aemeasurable (hf1.mul hg).aemeasurable
  have e1 : ∀ η, k η ^ (1 / 2 : ℝ) * (k η ^ (1 / 2 : ℝ) * g η) = k η * g η := fun η ↦ by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ η, (k η ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = k η := fun η ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ η, (k η ^ (1 / 2 : ℝ) * g η) ^ (2 : ℝ) = k η * g η ^ 2 := fun η ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ η, k η * g η) ^ 2
      ≤ ((∫⁻ η, k η) ^ (1 / 2 : ℝ) * (∫⁻ η, k η * g η ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) h 2
    _ = (∫⁻ η, k η) * ∫⁻ η, k η * g η ^ 2 := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- **Schur bound**: `∫ (∫ k(η) G(ξ - η e₂) dη)² dξ ≤ (∫ k)² ∫ G²`. -/
theorem lintegral_schur_e2 {k : ℝ → ℝ≥0∞} {G : R3 → ℝ≥0∞} (hk : Measurable k)
    (hG : Measurable G) :
    ∫⁻ ξ, (∫⁻ η, k η * G (ξ - η • e2)) ^ 2 ≤ (∫⁻ η, k η) ^ 2 * ∫⁻ ξ, G ξ ^ 2 := by
  have hsh : Measurable fun p : R3 × ℝ ↦ p.1 - p.2 • e2 := by fun_prop
  have hGsh : Measurable fun p : R3 × ℝ ↦ G (p.1 - p.2 • e2) := hG.comp hsh
  have hU : Measurable (Function.uncurry fun (ξ : R3) (η : ℝ) ↦ k η * G (ξ - η • e2) ^ 2) :=
    (hk.comp measurable_snd).mul (hGsh.pow_const 2)
  calc ∫⁻ ξ, (∫⁻ η, k η * G (ξ - η • e2)) ^ 2
      ≤ ∫⁻ ξ, (∫⁻ η, k η) * ∫⁻ η, k η * G (ξ - η • e2) ^ 2 :=
        lintegral_mono fun ξ ↦ lintegral_mul_sq_le hk (hG.comp (by fun_prop))
    _ = (∫⁻ η, k η) * ∫⁻ ξ, ∫⁻ η, k η * G (ξ - η • e2) ^ 2 :=
        lintegral_const_mul _ hU.lintegral_prod_right'
    _ = (∫⁻ η, k η) * ∫⁻ η, ∫⁻ ξ, k η * G (ξ - η • e2) ^ 2 := by
        rw [lintegral_lintegral_swap hU.aemeasurable]
    _ = (∫⁻ η, k η) * ∫⁻ η, k η * ∫⁻ ξ, G ξ ^ 2 := by
        congr 1; congr 1; funext η
        have hm : Measurable fun ξ : R3 ↦ G (ξ - η • e2) ^ 2 :=
          (hG.comp (by fun_prop : Measurable fun ξ : R3 ↦ ξ - η • e2)).pow_const 2
        rw [lintegral_const_mul _ hm]
        congr 1
        simp_rw [sub_eq_add_neg]
        exact lintegral_add_right_eq_self (fun ξ ↦ G ξ ^ 2) (-(η • e2))
    _ = (∫⁻ η, k η) ^ 2 * ∫⁻ ξ, G ξ ^ 2 := by
        rw [lintegral_mul_const _ hk, sq, mul_assoc]

end Schur

/-! ## Section 3: the cutoff commutator `[m(D)^s, χ(x₂)]` on the Fourier side -/

section CutComm

variable {M τ : ℝ}

theorem integrable_mul_shift (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(R3, ℂ)) (ξ : R3) :
    Integrable (fun η : ℝ ↦ ψ η * g (ξ - η • e2)) :=
  ψ.integrable.mul_bdd ((g.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η ↦ norm_le_seminorm ℝ g _)

/-- The cutoff commutator `[m(D)^s, χ(x₂)] u = m(D)^s (χ u) - χ m(D)^s u`. -/
def cutComm (M τ s : ℝ) (χ : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  crMD M τ s (mulChi χ u) - mulChi χ (crMD M τ s u)

theorem fourier_crMD_apply (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (v : 𝓢(R3, ℂ)) (w : R3) :
    𝓕 (crMD M τ s v) w = (crSym M τ s w : ℂ) * 𝓕 v w := by
  rw [fourier_crMD, smulLeftCLM_apply_apply (hasTemperateGrowth_crSymC hM hτ s), smul_eq_mul,
    crSymC]

/-- `𝓕[m(D)^s, χ] u (ξ) = ∫ 𝓕χ(η) (m^s(ξ) - m^s(ξ - η e₂)) 𝓕u(ξ - η e₂) dη`. -/
theorem fourier_cutComm (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (χ : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ))
    (ξ : R3) :
    𝓕 (cutComm M τ s χ u) ξ = ∫ η : ℝ, 𝓕 χ η *
      ((((crSym M τ s ξ - crSym M τ s (ξ - η • e2)) : ℝ) : ℂ) * 𝓕 u (ξ - η • e2)) := by
  rw [cutComm, FourierTransform.fourier_sub, sub_apply, fourier_crMD_apply hM hτ,
    fourier_mulChi, fourier_mulChi, ← integral_const_mul]
  simp_rw [fourier_crMD_apply hM hτ]
  have h1 : Integrable fun η : ℝ ↦ (crSym M τ s ξ : ℂ) * (𝓕 χ η * 𝓕 u (ξ - η • e2)) :=
    (integrable_mul_shift (𝓕 χ) (𝓕 u) ξ).const_mul _
  have h2 : Integrable fun η : ℝ ↦ 𝓕 χ η * ((crSym M τ s (ξ - η • e2) : ℂ) * 𝓕 u (ξ - η • e2)) :=
    by
      have := integrable_mul_shift (𝓕 χ) (𝓕 (crMD M τ s u)) ξ
      simpa only [fourier_crMD_apply hM hτ] using this
  rw [← integral_sub h1 h2]
  congr 1; funext η
  push_cast; ring

end CutComm

/-! ## Section 4: the symbol along `e₂`-shifts -/

section Shift

variable {M τ : ℝ}

/-- **Shift comparison** `m²(k + t e₂) ≤ 3 (1 + |t|/M)⁴ m²(k)` once `M ≤ τ`. -/
theorem crSymSq_shift_le (hM : 0 < M) (hMτ : M ≤ τ) (k : R3) (t : ℝ) :
    crSymSq M τ (k + t • e2) ≤ 3 * (1 + |t| / M) ^ 4 * crSymSq M τ k := by
  have hτ : 0 < τ := lt_of_lt_of_le hM hMτ
  set A := ‖k‖ ^ 2 - τ ^ 2
  set b := k 2
  set a := |t| / M with ha_def
  have ha : 0 ≤ a := by positivity
  have hq : crSymSq M τ k = M⁻¹ * A ^ 2 + M⁻¹ * τ ^ 2 * b ^ 2 + M * τ ^ 2 := rfl
  have hc : (k + t • e2) 2 = b + t := by simp [b, e2]
  have hqt : crSymSq M τ (k + t • e2) =
      M⁻¹ * (A + 2 * t * b + t ^ 2) ^ 2 + M⁻¹ * τ ^ 2 * (b + t) ^ 2 + M * τ ^ 2 := by
    rw [crSymSq, norm_add_e2_sq, hc]; simp only [A, b]; ring
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have htM : t ^ 2 = a ^ 2 * M ^ 2 := by
    rw [ha_def, div_pow, sq_abs]; field_simp
  have hτ2 : M ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hM.le hMτ 2
  have s1 : (A + 2 * t * b + t ^ 2) ^ 2 ≤ 3 * (A ^ 2 + 4 * (t ^ 2 * b ^ 2) + (t ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (A - 2 * t * b), sq_nonneg (A - t ^ 2), sq_nonneg (2 * t * b - t ^ 2)]
  have s2 : (b + t) ^ 2 ≤ 2 * b ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (b - t)]
  -- each new term against the three old ones
  have e1 : M⁻¹ * (t ^ 2 * b ^ 2) ≤ a ^ 2 * (M⁻¹ * τ ^ 2 * b ^ 2) := by
    rw [htM]
    have : a ^ 2 * M ^ 2 * b ^ 2 ≤ a ^ 2 * τ ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2 (sq_nonneg a)) (sq_nonneg b)
    nlinarith [mul_le_mul_of_nonneg_left this hMi.le]
  have e2 : M⁻¹ * (t ^ 2) ^ 2 ≤ a ^ 4 * (M * τ ^ 2) := by
    rw [htM]
    have hMM : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
    have : M⁻¹ * (a ^ 2 * M ^ 2) ^ 2 = a ^ 4 * (M * M ^ 2) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ2 hM.le) (by positivity)
  have e3 : M⁻¹ * τ ^ 2 * t ^ 2 = a ^ 2 * (M * τ ^ 2) := by
    rw [htM]; field_simp
  have hA : 0 ≤ M⁻¹ * A ^ 2 := by positivity
  have hB : 0 ≤ M⁻¹ * τ ^ 2 * b ^ 2 := by positivity
  have hC : 0 ≤ M * τ ^ 2 := by positivity
  set c := 3 * (1 + a) ^ 4 with hc
  have hexp : c = 3 + 12 * a + 18 * a ^ 2 + 12 * a ^ 3 + 3 * a ^ 4 := by rw [hc]; ring
  have ha2 := sq_nonneg a
  have ha3 := pow_nonneg ha 3
  have ha4 := pow_nonneg ha 4
  have c1 : 3 ≤ c := by linarith
  have c2 : 2 + 12 * a ^ 2 ≤ c := by linarith
  have c3 : 1 + 2 * a ^ 2 + 3 * a ^ 4 ≤ c := by linarith
  rw [hqt, hq]
  have step1 : M⁻¹ * (A + 2 * t * b + t ^ 2) ^ 2 ≤
      3 * (M⁻¹ * A ^ 2) + 12 * (M⁻¹ * (t ^ 2 * b ^ 2)) + 3 * (M⁻¹ * (t ^ 2) ^ 2) := by
    have := mul_le_mul_of_nonneg_left s1 hMi.le
    linarith
  have step2 :
      M⁻¹ * τ ^ 2 * (b + t) ^ 2 ≤ 2 * (M⁻¹ * τ ^ 2 * b ^ 2) + 2 * (M⁻¹ * τ ^ 2 * t ^ 2) := by
    have := mul_le_mul_of_nonneg_left s2 (by positivity : (0:ℝ) ≤ M⁻¹ * τ ^ 2)
    linarith
  have f1 : 3 * (M⁻¹ * A ^ 2) ≤ c * (M⁻¹ * A ^ 2) := mul_le_mul_of_nonneg_right c1 hA
  have f2 : (2 + 12 * a ^ 2) * (M⁻¹ * τ ^ 2 * b ^ 2) ≤ c * (M⁻¹ * τ ^ 2 * b ^ 2) :=
    mul_le_mul_of_nonneg_right c2 hB
  have f3 : (1 + 2 * a ^ 2 + 3 * a ^ 4) * (M * τ ^ 2) ≤ c * (M * τ ^ 2) :=
    mul_le_mul_of_nonneg_right c3 hC
  linarith

theorem freq_add_e2 (a : R3) (t : ℝ) : freq (a + t • e2) = freq a + (2 * π * t) • e2 := by
  simp only [freq, smul_add, smul_smul]

theorem crSym_neg_half_pow_four (hM : 0 < M) (hτ : 0 < τ) (ξ : R3) :
    crSym M τ (-(1 / 2)) ξ ^ 4 = (crSymSq M τ (freq ξ))⁻¹ := by
  have : crSym M τ (-(1 / 2)) ξ ^ 4 = crSym M τ (-2) ξ := by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one,
      ← crSym_add hM hτ, ← crSym_add hM hτ, ← crSym_add hM hτ]; norm_num
  rw [this, crSym, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

theorem crSym_one_sq (hM : 0 < M) (hτ : 0 < τ) (ξ : R3) :
    crSym M τ 1 ξ ^ 2 = crSymSq M τ (freq ξ) := by
  rw [sq, ← crSym_add hM hτ, show (1 : ℝ) + 1 = 2 by norm_num, crSym_two]

/-- The `ξ₂`-line derivative of `m^s`. -/
theorem hasDerivAt_crSym_line (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) (a : R3) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ crSym M τ s (a + t • e2))
      ((s / 2) * crSym M τ (s - 2) (a + t₀ • e2) * ((2 * π) * qD M τ (freq (a + t₀ • e2)))) t₀ := by
  have h0 := hasDerivAt_crSymSq_line M τ (a + t₀ • e2)
  have h1 : HasDerivAt (fun t : ℝ ↦ crSymSq M τ (freq (a + t • e2)))
      ((2 * π) * qD M τ (freq (a + t₀ • e2))) t₀ := by
    have := HasDerivAt.comp_sub_const (f := fun h : ℝ ↦ crSymSq M τ (freq (a + t₀ • e2 + h • e2)))
      t₀ t₀ (by rwa [sub_self])
    convert this using 2 with t
    congr 2
    rw [sub_smul]; abel
  have h2 := h1.rpow_const (p := s / 2) (Or.inl (crSymSq_pos hM hτ _).ne')
  refine h2.congr_deriv ?_
  unfold crSym
  rw [show (s - 2) / 2 = s / 2 - 1 by ring]
  ring

/-- **Pointwise symbol estimate for the cutoff commutator** (`M ≥ 1`, `M ≤ τ`):
`m(a + η e₂) |m^{-1/2}(a + η e₂) - m^{-1/2}(a)| ≤ (8π|η| (1 + 2π|η|)³ / M) m^{1/2}(a)`. -/
theorem crSym_diff_le (hM : 1 ≤ M) (hMτ : M ≤ τ) (a : R3) (η : ℝ) :
    crSym M τ 1 (a + η • e2) * |crSym M τ (-(1 / 2)) (a + η • e2) - crSym M τ (-(1 / 2)) a| ≤
      8 * π * |η| * (1 + 2 * π * |η|) ^ 3 / M * crSym M τ (1 / 2) a := by
  have hM0 : 0 < M := by linarith
  have hτ : 0 < τ := by linarith
  set B := 1 + 2 * π * |η| / M with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 2 * π * |η| / M := by positivity
    rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  -- (i) the weight `m^{-1/2}` along the segment
  have hi : ∀ t : ℝ, |t| ≤ |η| →
      crSym M τ (-(1 / 2)) (a + t • e2) ≤ 2 * B * crSym M τ (-(1 / 2)) a := by
    intro t ht
    have hsh := crSymSq_shift_le hM0 hMτ (freq (a + t • e2)) (-(2 * π * t))
    rw [freq_add_e2, add_assoc, ← add_smul, show 2 * π * t + -(2 * π * t) = 0 by ring, zero_smul,
      add_zero, ← freq_add_e2] at hsh
    have hbt : 1 + |-(2 * π * t)| / M ≤ B := by
      rw [hB, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
      gcongr
    have hq0 := crSymSq_pos hM0 hτ (freq (a + t • e2))
    have hqa := crSymSq_pos hM0 hτ (freq a)
    have h4 : crSymSq M τ (freq a) ≤ (2 * B) ^ 4 * crSymSq M τ (freq (a + t • e2)) := by
      have : 3 * (1 + |-(2 * π * t)| / M) ^ 4 ≤ (2 * B) ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) hbt 4
        nlinarith [pow_pos hB0 4]
      nlinarith
    have hX := crSym_pos hM0 hτ (-(1 / 2)) (a + t • e2)
    have hY := crSym_pos hM0 hτ (-(1 / 2)) a
    refine (pow_le_pow_iff_left₀ hX.le (by positivity) (by norm_num : (4:ℕ) ≠ 0)).mp ?_
    rw [mul_pow, crSym_neg_half_pow_four hM0 hτ, crSym_neg_half_pow_four hM0 hτ]
    rw [inv_le_comm₀ hq0 (by positivity), mul_inv, inv_inv]
    calc ((2 * B) ^ 4)⁻¹ * crSymSq M τ (freq a)
        ≤ ((2 * B) ^ 4)⁻¹ * ((2 * B) ^ 4 * crSymSq M τ (freq (a + t • e2))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = crSymSq M τ (freq (a + t • e2)) := by field_simp
  -- (ii) the weight `m` at the far point
  have hii : crSym M τ 1 (a + η • e2) ≤ 2 * B ^ 2 * crSym M τ 1 a := by
    have hsh := crSymSq_shift_le hM0 hMτ (freq a) (2 * π * η)
    rw [← freq_add_e2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), ← hB] at hsh
    have hqa := crSymSq_pos hM0 hτ (freq a)
    have h4 : crSymSq M τ (freq (a + η • e2)) ≤ (2 * B ^ 2) ^ 2 * crSymSq M τ (freq a) := by
      have : 3 * B ^ 4 ≤ (2 * B ^ 2) ^ 2 := by nlinarith [pow_pos hB0 4]
      nlinarith
    have hX := crSym_pos hM0 hτ 1 (a + η • e2)
    have h1a := crSym_pos hM0 hτ 1 a
    refine (pow_le_pow_iff_left₀ hX.le (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp ?_
    rw [mul_pow, crSym_one_sq hM0 hτ, crSym_one_sq hM0 hτ]
    exact h4
  -- (iii) the mean value theorem along `t ↦ a + t e₂`
  have hiii : |crSym M τ (-(1 / 2)) (a + η • e2) - crSym M τ (-(1 / 2)) a| ≤
      2 * π / M * (2 * B * crSym M τ (-(1 / 2)) a) * |η| := by
    set f' : ℝ → ℝ := fun t ↦ (-(1 / 2)) / 2 * crSym M τ (-(1 / 2) - 2) (a + t • e2) *
      ((2 * π) * qD M τ (freq (a + t • e2)))
    have hd : ∀ t ∈ Set.uIcc 0 η, HasDerivWithinAt (fun t : ℝ ↦ crSym M τ (-(1 / 2)) (a + t • e2))
        (f' t) (Set.uIcc 0 η) t := fun t _ ↦
      (hasDerivAt_crSym_line hM0 hτ (-(1 / 2)) a t).hasDerivWithinAt
    have hb : ∀ t ∈ Set.uIcc 0 η, ‖f' t‖ ≤ 2 * π / M * (2 * B * crSym M τ (-(1 / 2)) a) := by
      intro t ht
      have htη : |t| ≤ |η| := by
        have := Set.abs_sub_left_of_mem_uIcc ht
        simpa using this
      have hq := abs_qD_le_of_le hM0 hMτ (freq (a + t • e2))
      have p5 := crSym_pos hM0 hτ (-(1 / 2) - 2) (a + t • e2)
      have e5 : crSym M τ (-(1 / 2) - 2) (a + t • e2) * crSymSq M τ (freq (a + t • e2)) =
          crSym M τ (-(1 / 2)) (a + t • e2) := by
        rw [← crSym_two, ← crSym_add hM0 hτ]; norm_num
      have hval : ‖f' t‖ ≤ 2 * π / M * crSym M τ (-(1 / 2)) (a + t • e2) := by
        simp only [f', Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_two,
          abs_of_pos p5, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
        rw [abs_one]
        calc 1 / 2 / 2 * crSym M τ (-(1 / 2) - 2) (a + t • e2)
              * (2 * π * |qD M τ (freq (a + t • e2))|)
            ≤ 1 / 2 / 2 * crSym M τ (-(1 / 2) - 2) (a + t • e2) *
                (2 * π * (4 / M * crSymSq M τ (freq (a + t • e2)))) := by gcongr
          _ = 2 * π / M * (crSym M τ (-(1 / 2) - 2) (a + t • e2) *
                crSymSq M τ (freq (a + t • e2))) := by ring
          _ = _ := by rw [e5]
      exact hval.trans (mul_le_mul_of_nonneg_left (hi t htη) (by positivity))
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 η)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero] using this
  -- (iv) combine
  have hY := crSym_pos hM0 hτ (-(1 / 2)) a
  have h1 := crSym_pos hM0 hτ 1 a
  have hhalf : crSym M τ 1 a * crSym M τ (-(1 / 2)) a = crSym M τ (1 / 2) a := by
    rw [← crSym_add hM0 hτ]; norm_num
  have hBle : B ≤ 1 + 2 * π * |η| := by
    rw [hB]
    have : 2 * π * |η| / M ≤ 2 * π * |η| := div_le_self (by positivity) hM
    linarith
  have hB3 : B ^ 3 ≤ (1 + 2 * π * |η|) ^ 3 := pow_le_pow_left₀ hB0.le hBle 3
  calc crSym M τ 1 (a + η • e2) * |crSym M τ (-(1 / 2)) (a + η • e2) - crSym M τ (-(1 / 2)) a|
      ≤ (2 * B ^ 2 * crSym M τ 1 a) * (2 * π / M * (2 * B * crSym M τ (-(1 / 2)) a) * |η|) :=
        mul_le_mul hii hiii (abs_nonneg _) (by positivity)
    _ = 8 * π * |η| * B ^ 3 / M * (crSym M τ 1 a * crSym M τ (-(1 / 2)) a) := by ring
    _ ≤ 8 * π * |η| * (1 + 2 * π * |η|) ^ 3 / M * (crSym M τ 1 a * crSym M τ (-(1 / 2)) a) := by
        gcongr
    _ = _ := by rw [hhalf]

end Shift

/-! ## Section 5: the `Y¹ ← Y^{1/2}` bound for `[m(D)^{-1/2}, χ(x₂)]` -/

section Main

variable {M τ : ℝ}

/-- The weight `8π|η|(1 + 2π|η|)³` of the cutoff commutator. -/
def cutW (η : ℝ) : ℝ := 8 * π * |η| * (1 + 2 * π * |η|) ^ 3

/-- The cutoff constant `K(χ) = ∫ |𝓕χ(η)| 8π|η|(1 + 2π|η|)³ dη`. -/
def cutK (χ : 𝓢(ℝ, ℂ)) : ℝ := ∫ η, ‖𝓕 χ η‖ * cutW η

theorem cutW_nonneg (η : ℝ) : 0 ≤ cutW η := by unfold cutW; positivity

theorem integrable_cutW (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun η ↦ ‖ψ η‖ * cutW η) := by
  set C : ℝ := 32 * π * (1 + 2 * π) ^ 3
  have hg : Integrable (fun η : ℝ ↦ C * (‖η‖ ^ 1 * ‖ψ η‖ + ‖η‖ ^ 4 * ‖ψ η‖)) :=
    ((ψ.integrable_pow_mul volume 1).add (ψ.integrable_pow_mul volume 4)).const_mul C
  refine hg.mono' ((ψ.continuous.norm.mul (by unfold cutW; fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (cutW_nonneg η)), Real.norm_eq_abs]
  set x := |η|
  have hx : 0 ≤ x := abs_nonneg η
  have hp : 0 ≤ ‖ψ η‖ := norm_nonneg _
  have h1 : 1 + 2 * π * x ≤ (1 + 2 * π) * (1 + x) := by nlinarith [pi_pos]
  have h2 : (1 + 2 * π * x) ^ 3 ≤ (1 + 2 * π) ^ 3 * (1 + x) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (1 + x) ^ 3 ≤ 4 * (1 + x ^ 3) := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  have h4 : x * (1 + x) ^ 3 ≤ 4 * (x + x ^ 4) := by nlinarith
  have hW : cutW η ≤ C * (x + x ^ 4) := by
    unfold cutW
    calc 8 * π * x * (1 + 2 * π * x) ^ 3 ≤ 8 * π * x * ((1 + 2 * π) ^ 3 * (1 + x) ^ 3) := by
          gcongr
      _ = 8 * π * (1 + 2 * π) ^ 3 * (x * (1 + x) ^ 3) := by ring
      _ ≤ 8 * π * (1 + 2 * π) ^ 3 * (4 * (x + x ^ 4)) := by gcongr
      _ = C * (x + x ^ 4) := by simp only [C]; ring
  calc ‖ψ η‖ * cutW η ≤ ‖ψ η‖ * (C * (x + x ^ 4)) := mul_le_mul_of_nonneg_left hW hp
    _ = C * (x ^ 1 * ‖ψ η‖ + x ^ 4 * ‖ψ η‖) := by ring

theorem cutK_nonneg (χ : 𝓢(ℝ, ℂ)) : 0 ≤ cutK χ :=
  integral_nonneg fun η ↦ mul_nonneg (norm_nonneg _) (cutW_nonneg η)

theorem continuous_crSym (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) : Continuous (crSym M τ s) :=
  (hasTemperateGrowth_crSym hM hτ s).1.continuous

/-- **Cutoff commutator bound**: for `1 ≤ M ≤ τ` and `χ ∈ 𝓢(ℝ)`,
`‖[m(D)^{-1/2}, χ(x₂)] u‖_{Y¹} ≤ (K(χ)/M) ‖u‖_{Y^{1/2}}`. -/
theorem crY_one_cutComm_le (hM : 1 ≤ M) (hMτ : M ≤ τ) (χ : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) :
    crY M τ 1 (cutComm M τ (-(1 / 2)) χ u) ≤ cutK χ / M * crY M τ (1 / 2) u := by
  have hM0 : 0 < M := by linarith
  have hτ : 0 < τ := by linarith
  set ψ := 𝓕 χ with hψ
  set v := cutComm M τ (-(1 / 2)) χ u with hv
  set G : R3 → ℝ := fun ξ ↦ crSym M τ (1 / 2) ξ * ‖𝓕 u ξ‖ with hG_def
  set kR : ℝ → ℝ := fun η ↦ ‖ψ η‖ * cutW η / M with hkR
  have hpt : ∀ ξ, ENNReal.ofReal (crSym M τ 1 ξ * ‖𝓕 v ξ‖) ≤
      ∫⁻ η, ENNReal.ofReal (kR η) * ENNReal.ofReal (G (ξ - η • e2)) := by
    intro ξ
    have e : (crSym M τ 1 ξ : ℂ) * 𝓕 v ξ = ∫ η : ℝ, ψ η * (((crSym M τ 1 ξ *
        (crSym M τ (-(1 / 2)) ξ - crSym M τ (-(1 / 2)) (ξ - η • e2)) : ℝ) : ℂ) *
          𝓕 u (ξ - η • e2)) := by
      rw [hv, fourier_cutComm hM0 hτ, ← integral_const_mul]
      congr 1; funext η; push_cast; ring
    have hnorm : ENNReal.ofReal (crSym M τ 1 ξ * ‖𝓕 v ξ‖) = ‖(crSym M τ 1 ξ : ℂ) * 𝓕 v ξ‖ₑ := by
      rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (crSym_pos hM0 hτ 1 ξ).le]
    rw [hnorm, e]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun η ↦ ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul
      (div_nonneg (mul_nonneg (norm_nonneg _) (cutW_nonneg η)) hM0.le)]
    apply ENNReal.ofReal_le_ofReal
    have hd := crSym_diff_le hM hMτ (ξ - η • e2) η
    rw [sub_add_cancel] at hd
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (crSym_pos hM0 hτ 1 ξ)]
    have hp := norm_nonneg (ψ η)
    have hu := norm_nonneg (𝓕 u (ξ - η • e2))
    calc ‖ψ η‖ * (crSym M τ 1 ξ * |crSym M τ (-(1 / 2)) ξ - crSym M τ (-(1 / 2)) (ξ - η • e2)| *
          ‖𝓕 u (ξ - η • e2)‖)
        ≤ ‖ψ η‖ * (8 * π * |η| * (1 + 2 * π * |η|) ^ 3 / M * crSym M τ (1 / 2) (ξ - η • e2) *
          ‖𝓕 u (ξ - η • e2)‖) := by gcongr
      _ = kR η * G (ξ - η • e2) := by simp only [hkR, hG_def, cutW]; ring
  have hk : Measurable fun η ↦ ENNReal.ofReal (kR η) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    simp only [hkR, cutW]; exact (ψ.continuous.norm.mul (by fun_prop)).div_const M
  have hGm : Measurable fun ξ ↦ ENNReal.ofReal (G ξ) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    exact (continuous_crSym hM0 hτ _).mul (𝓕 u).continuous.norm
  have hL : ∫⁻ ξ, ENNReal.ofReal (crSym M τ 1 ξ * ‖𝓕 v ξ‖) ^ 2 ≤
      (∫⁻ η, ENNReal.ofReal (kR η)) ^ 2 * ∫⁻ ξ, ENNReal.ofReal (G ξ) ^ 2 :=
    (lintegral_mono fun ξ ↦ pow_le_pow_left₀ zero_le (hpt ξ) 2).trans
      (lintegral_schur_e2 hk hGm)
  have c1 : ∫⁻ ξ, ENNReal.ofReal (crSym M τ 1 ξ * ‖𝓕 v ξ‖) ^ 2 =
      ENNReal.ofReal (crY M τ 1 v ^ 2) := by
    rw [crY_sq_eq_integral hM0 hτ, ofReal_integral_eq_lintegral_ofReal
      (integrable_crSym_fourier hM0 hτ 1 v)
      (Filter.Eventually.of_forall fun ξ ↦ by
        have := (crSym_pos hM0 hτ (2 * 1) ξ).le; simp only [Pi.zero_apply]; positivity)]
    congr 1; funext ξ
    rw [← ENNReal.ofReal_pow (by have := (crSym_pos hM0 hτ 1 ξ).le; positivity)]
    congr 1
    rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, crSym_add hM0 hτ]; ring
  have c2 : ∫⁻ ξ, ENNReal.ofReal (G ξ) ^ 2 = ENNReal.ofReal (crY M τ (1 / 2) u ^ 2) := by
    rw [crY_sq_eq_integral hM0 hτ, ofReal_integral_eq_lintegral_ofReal
      (integrable_crSym_fourier hM0 hτ (1 / 2) u)
      (Filter.Eventually.of_forall fun ξ ↦ by
        have := (crSym_pos hM0 hτ (2 * (1 / 2)) ξ).le; simp only [Pi.zero_apply]; positivity)]
    congr 1; funext ξ
    rw [← ENNReal.ofReal_pow (by
      have := (crSym_pos hM0 hτ (1 / 2) ξ).le; simp only [hG_def]; positivity)]
    congr 1
    simp only [hG_def]
    rw [show (2 : ℝ) * (1 / 2) = 1 / 2 + 1 / 2 by norm_num, crSym_add hM0 hτ]; ring
  have c3 : ∫⁻ η, ENNReal.ofReal (kR η) = ENNReal.ofReal (cutK χ / M) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_cutW ψ).div_const M)
      (Filter.Eventually.of_forall fun η ↦ by
        simp only [Pi.zero_apply]; have := cutW_nonneg η; positivity)]
    congr 1
    simp only [cutK, hψ]
    exact integral_div M _
  rw [c1, c2, c3, ← ENNReal.ofReal_pow (div_nonneg (cutK_nonneg χ) hM0.le),
    ← ENNReal.ofReal_mul (by have := cutK_nonneg χ; positivity),
    ENNReal.ofReal_le_ofReal_iff (by have := cutK_nonneg χ; positivity)] at hL
  have hK : 0 ≤ cutK χ / M * crY M τ (1 / 2) u :=
    mul_nonneg (div_nonneg (cutK_nonneg χ) hM0.le) (crY_nonneg _ _)
  refine (pow_le_pow_iff_left₀ (crY_nonneg _ _) hK (by norm_num : (2:ℕ) ≠ 0)).mp ?_
  rw [mul_pow]; exact hL

end Main

end MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
