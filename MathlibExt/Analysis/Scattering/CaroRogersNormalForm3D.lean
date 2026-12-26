/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D

/-!
# Caro–Rogers on `ℝ³`: rotation and modulation to the `P_τ` normal form (AH78, rung R5d)

For a Caro–Rogers CGO vector `ζ = Re ζ + i Im ζ` of size `s` (`IsCRZeta ζ s`), choose an
orthonormal basis `b` of `ℝ³` with `b₂ = Re ζ / s`, `b₁ = Im ζ / s`, let `Q = b.repr` (a rotation,
`Q Re ζ = s e₂`, `Q Im ζ = s e₁`) and

`T u (x) = e^{-i s x₁} u(Q⁻¹ x)`.

Then `T` is a unitary bijection of `𝓢(ℝ³)`, `𝓕 (T u)(η) = 𝓕 u (Q⁻¹(η + (s/2π) e₁))`, and the symbol
`p_ζ(k) = |k|² + 2i ζ·k` of `L_ζ` becomes `pTau s` (`|k|² - s² + 2isk₂`). Hence `T` carries
`L_ζ` to `P_s`, the `X^b_ζ` norms of the contract to the normal-form norms `crX0 s b`, balls into
slabs `|x₂| ≤ R`, and the weak potential pairing `crQForm a` to `crQForm a'` with the rotated field
`a'(x) = Q a(Q⁻¹ x)` (the modulation cancels in `u v̄` and in `∇(u v̄)`), `|a'ⱼ| ≤ 3A`.

## Main results

* `crX0` (normal-form weight norm, the definition fixed in `R5_INTERFACE.md`).
* `exists_crNormalForm` (the interface statement).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap InnerProductSpace
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The normal-form weight norm `‖u‖_{X^b_0} = ‖(|p_τ(D)|² + τ²)^{b/2} u‖_{L²}`. -/
def crX0 (τ b : ℝ) (u : 𝓢(R3, ℂ)) : ℝ :=
  ‖(fourierMultiplierCLM ℂ (fun ξ ↦ ((Real.sqrt (Complex.normSq (pTau τ ξ) + τ ^ 2) ^ b : ℝ) : ℂ))
    u).toLp 2‖

/-! ## Section 1: the rotation -/

section Rotation

/-- `Re ζ` and `Im ζ` as vectors of `ℝ³`. -/
def reV (ζ : Fin 3 → ℂ) : R3 := WithLp.toLp 2 fun j ↦ (ζ j).re
def imV (ζ : Fin 3 → ℂ) : R3 := WithLp.toLp 2 fun j ↦ (ζ j).im

theorem inner_reV (ζ : Fin 3 → ℂ) (x : R3) : ⟪reV ζ, x⟫_ℝ = ∑ j, (ζ j).re * x j := by
  simp [reV, PiLp.inner_apply, mul_comm]

theorem inner_imV (ζ : Fin 3 → ℂ) (x : R3) : ⟪imV ζ, x⟫_ℝ = ∑ j, (ζ j).im * x j := by
  simp [imV, PiLp.inner_apply, mul_comm]

/-- The candidate frame `(·, Im ζ / s, Re ζ / s)`. -/
def frame (ζ : Fin 3 → ℂ) (s : ℝ) : Fin 3 → R3 := ![0, s⁻¹ • imV ζ, s⁻¹ • reV ζ]

theorem exists_crBasis {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 1 = s⁻¹ • imV ζ ∧ b 2 = s⁻¹ • reV ζ := by
  obtain ⟨hs, hre, him, hri⟩ := hζ
  have hs2 : s ^ 2 ≠ 0 := by positivity
  have hii : ⟪s⁻¹ • imV ζ, s⁻¹ • imV ζ⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_imV]
    simp only [imV]
    rw [show ∑ j, (ζ j).im * (ζ j).im = ∑ j, (ζ j).im ^ 2 from by simp [sq], him]
    field_simp
  have hrr : ⟪s⁻¹ • reV ζ, s⁻¹ • reV ζ⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_reV]
    simp only [reV]
    rw [show ∑ j, (ζ j).re * (ζ j).re = ∑ j, (ζ j).re ^ 2 from by simp [sq], hre]
    field_simp
  have hir : ⟪s⁻¹ • imV ζ, s⁻¹ • reV ζ⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_imV]
    simp only [reV]
    rw [show ∑ j, (ζ j).im * (ζ j).re = ∑ j, (ζ j).re * (ζ j).im from by
      simp [mul_comm], hri]
    simp
  have hni : ‖s⁻¹ • imV ζ‖ = 1 := by
    have h := hii
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (s⁻¹ • imV ζ)]
  have hnr : ‖s⁻¹ • reV ζ‖ = 1 := by
    have h := hrr
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (s⁻¹ • reV ζ)]
  have hon : Orthonormal ℝ (({1, 2} : Set (Fin 3)).domRestrict (frame ζ s)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [frame, Set.domRestrict_apply, hni, hnr, hir, real_inner_comm]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 1 (by simp), hb 2 (by simp)⟩

end Rotation

/-! ## Section 2: the modulation and the transform `T` -/

section Transform

/-- The modulation `χ_s(x) = e^{-i s x₁}`. -/
def modChi (s : ℝ) (x : R3) : ℂ := Complex.exp (((-(s * x 1) : ℝ) : ℂ) * Complex.I)

theorem hasTemperateGrowth_modChi (s : ℝ) : (modChi s).HasTemperateGrowth := by
  have h : (fun x : R3 ↦ -(s * x 1)).HasTemperateGrowth := by
    have := hasTemperateGrowth_coord 1
    fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

theorem norm_modChi (s : ℝ) (x : R3) : ‖modChi s x‖ = 1 := by
  rw [modChi, Complex.norm_exp_ofReal_mul_I]

theorem modChi_mul_conj (s : ℝ) (x : R3) : modChi s x * conj (modChi s x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_modChi]; simp

/-- The conjugate modulation `e^{i s x₁}`. -/
def modChiInv (s : ℝ) (x : R3) : ℂ := Complex.exp ((((s * x 1) : ℝ) : ℂ) * Complex.I)

theorem hasTemperateGrowth_modChiInv (s : ℝ) : (modChiInv s).HasTemperateGrowth := by
  have h : (fun x : R3 ↦ s * x 1).HasTemperateGrowth := by
    have := hasTemperateGrowth_coord 1
    fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

theorem modChi_mul_modChiInv (s : ℝ) (x : R3) : modChi s x * modChiInv s x = 1 := by
  rw [modChi, modChiInv, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]; simp

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ)

/-- `T u (x) = e^{-i s x₁} u(Q⁻¹ x)`, `Q = b.repr`. -/
def crT : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) :=
  (smulLeftCLM ℂ (modChi s)).comp
    (compCLMOfContinuousLinearEquiv ℂ b.repr.symm.toLinearEquiv.toContinuousLinearEquiv)

theorem crT_apply (u : 𝓢(R3, ℂ)) (x : R3) : crT b s u x = modChi s x * u (b.repr.symm x) := by
  simp [crT, smulLeftCLM_apply_apply (hasTemperateGrowth_modChi s)]

theorem crT_surjective : Function.Surjective (crT b s) := by
  intro f
  refine ⟨compCLMOfContinuousLinearEquiv ℂ b.repr.toLinearEquiv.toContinuousLinearEquiv
    (smulLeftCLM ℂ (modChiInv s) f), ?_⟩
  ext x
  rw [crT_apply]
  simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    smulLeftCLM_apply_apply (hasTemperateGrowth_modChiInv s)]
  simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul]
  rw [← mul_assoc, modChi_mul_modChiInv, one_mul]

theorem abs_apply_le_norm (x : R3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  have := sq_apply_le_norm_sq x j
  exact abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg x]) (norm_nonneg x) |>.2 |>
    fun h ↦ abs_le.2 ⟨(abs_le_of_sq_le_sq' this (norm_nonneg x)).1, h⟩

theorem crT_support {R : ℝ} {u : 𝓢(R3, ℂ)} (hu : ∀ x : R3, R < ‖x‖ → u x = 0) (x : R3)
    (hx : R < |x 2|) : crT b s u x = 0 := by
  rw [crT_apply, hu _ (by rw [LinearIsometryEquiv.norm_map]; linarith [abs_apply_le_norm x 2]),
    mul_zero]

end Transform

/-! ## Section 3: `T` on the Fourier side, unitarity, intertwining -/

section Fourier

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ)

/-- The frequency shift `(s / 2π) e₁`. -/
def crShift : R3 := (s / (2 * π)) • ej 1

/-- The affine frequency change `ψ(η) = Q⁻¹(η + (s/2π) e₁)`. -/
def crPsi (η : R3) : R3 := b.repr.symm (η + crShift s)

theorem inner_crShift (v : R3) : ⟪v, crShift s⟫_ℝ = s / (2 * π) * v 1 := by
  simp [crShift, ej, real_inner_smul_right, EuclideanSpace.inner_single_right]

/-- **Fourier transform of `T`**: `𝓕 (T u) η = 𝓕 u (Q⁻¹(η + (s/2π) e₁))`. -/
theorem fourier_crT (u : 𝓢(R3, ℂ)) (η : R3) : 𝓕 (crT b s u) η = 𝓕 u (crPsi b s η) := by
  rw [fourier_coe, fourier_coe, crPsi, ← Real.fourier_comp_linearIsometry b.repr.symm,
    Real.fourier_eq', Real.fourier_eq']
  congr 1
  funext v
  rw [crT_apply, Function.comp_apply, inner_add_right, inner_crShift, modChi, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 4
  field_simp
  ring

theorem integral_comp_crRepr_symm (F : R3 → ℝ) :
    ∫ x, F (b.repr.symm x) = ∫ x, F x :=
  (b.measurePreserving_repr_symm).integral_comp
    b.repr.symm.toHomeomorph.measurableEmbedding F

theorem integral_comp_crRepr_symm_complex (F : R3 → ℂ) :
    ∫ x, F (b.repr.symm x) = ∫ x, F x :=
  (b.measurePreserving_repr_symm).integral_comp
    b.repr.symm.toHomeomorph.measurableEmbedding F

/-- `T` is an `L²` isometry. -/
theorem norm_toL2_crT (f : 𝓢(R3, ℂ)) : ‖(crT b s f).toLp 2‖ = ‖f.toLp 2‖ := by
  have h : ‖(crT b s f).toLp 2‖ ^ 2 = ‖f.toLp 2‖ ^ 2 := by
    rw [norm_toL2_sq, norm_toL2_sq]
    have : ∀ x, ‖crT b s f x‖ ^ 2 = ‖f (b.repr.symm x)‖ ^ 2 := fun x ↦ by
      rw [crT_apply, norm_mul, norm_modChi, one_mul]
    simp_rw [this]
    exact integral_comp_crRepr_symm b (fun y ↦ ‖f y‖ ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h

/-- `T` preserves the pairing `∫ f ḡ`. -/
theorem crPair_crT (f g : 𝓢(R3, ℂ)) : crPair (crT b s f) (crT b s g) = crPair f g := by
  unfold crPair
  have : ∀ x, crT b s f x * conj (crT b s g x) = f (b.repr.symm x) * conj (g (b.repr.symm x)) :=
    fun x ↦ by
      rw [crT_apply, crT_apply, map_mul]
      calc _ = (modChi s x * conj (modChi s x)) * (f (b.repr.symm x) * conj (g (b.repr.symm x))) :=
            by ring
        _ = _ := by rw [modChi_mul_conj, one_mul]
  simp_rw [this]
  exact integral_comp_crRepr_symm_complex b (fun y ↦ f y * conj (g y))

/-- **Intertwining**: if `g' = g ∘ ψ` then `g'(D) T = T g(D)`. -/
theorem fourierMultiplierCLM_crT {g g' : R3 → ℂ} (hg : g.HasTemperateGrowth)
    (hg' : g'.HasTemperateGrowth) (h : ∀ η, g' η = g (crPsi b s η)) (u : 𝓢(R3, ℂ)) :
    fourierMultiplierCLM ℂ g' (crT b s u) = crT b s (fourierMultiplierCLM ℂ g u) := by
  have hF : 𝓕 (fourierMultiplierCLM ℂ g' (crT b s u)) =
      𝓕 (crT b s (fourierMultiplierCLM ℂ g u)) := by
    ext η
    rw [fourier_fourierMultiplierCLM, smulLeftCLM_apply_apply hg', fourier_crT, fourier_crT,
      fourier_fourierMultiplierCLM, smulLeftCLM_apply_apply hg, h]
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

end Fourier

/-! ## Section 4: the symbol of `L_ζ` and the normal form `p_s` -/

section Symbol

theorem hasTemperateGrowth_crZetaSym (ζ : Fin 3 → ℂ) : (crZetaSym ζ).HasTemperateGrowth := by
  have h1 : (fun ξ : R3 ↦ ‖(2 * π) • ξ‖ ^ 2).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq R3).comp hasTemperateGrowth_freq
  have h2 : ∀ j : Fin 3, (fun ξ : R3 ↦ (2 * π) * ξ j).HasTemperateGrowth := fun j ↦ by
    have := hasTemperateGrowth_coord j
    fun_prop
  have h20 := h2 0
  have h21 := h2 1
  have h22 := h2 2
  unfold crZetaSym
  simp only [Fin.sum_univ_three]
  fun_prop

/-- Weights `(|p|² + τ²)^{b/2}` have temperate growth. -/
theorem hasTemperateGrowth_weight {p : R3 → ℂ} (hp : p.HasTemperateGrowth) {τ : ℝ} (hτ : 0 < τ)
    (b : ℝ) :
    (fun ξ ↦ ((Real.sqrt (Complex.normSq (p ξ) + τ ^ 2) ^ b : ℝ) : ℂ)).HasTemperateGrowth := by
  have hn : (fun ξ ↦ Complex.normSq (p ξ) + τ ^ 2).HasTemperateGrowth := by
    simp only [Complex.normSq_apply]
    have hre := Complex.hasTemperateGrowth_re.comp hp
    have him := Complex.hasTemperateGrowth_im.comp hp
    simp only [Function.comp_def] at hre him
    fun_prop
  have hr := hasTemperateGrowth_rpow_of_pos_le hn (by positivity : 0 < τ ^ 2)
    (fun ξ ↦ by have := Complex.normSq_nonneg (p ξ); linarith) (b / 2)
  have e : (fun ξ ↦ Real.sqrt (Complex.normSq (p ξ) + τ ^ 2) ^ b) =
      fun ξ ↦ (Complex.normSq (p ξ) + τ ^ 2) ^ (b / 2) := by
    funext ξ
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by have := Complex.normSq_nonneg (p ξ); positivity)]
    ring_nf
  have hr' : (fun ξ ↦ Real.sqrt (Complex.normSq (p ξ) + τ ^ 2) ^ b).HasTemperateGrowth := by
    rw [e]; exact hr
  fun_prop

/-- `L_ζ` is the Fourier multiplier with symbol `p_ζ`. -/
theorem crZetaOp_eq_fourierMultiplierCLM (ζ : Fin 3 → ℂ) (u : 𝓢(R3, ℂ)) :
    crZetaOp ζ u = fourierMultiplierCLM ℂ (crZetaSym ζ) u := by
  have hΔ : ∀ ξ, 𝓕 (Δ u) ξ = -(2 * π) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • 𝓕 u ξ) := fun ξ ↦ by
    rw [laplacian_eq_fourierMultiplierCLM (F := ℂ) u]
    simp [fourierMultiplierCLM_apply,
      smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq R3)]
  have hd : ∀ j ξ, 𝓕 (∂_{ej j} u) ξ = (2 * π * Complex.I) * ((inner ℝ ξ (ej j) : ℝ) : ℂ) *
      𝓕 u ξ := fun j ξ ↦ by
    rw [fourier_lineDerivOp_eq]
    simp [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left (ej j)),
      Complex.real_smul]
    ring
  have h : 𝓕 (crZetaOp ζ u) = 𝓕 (fourierMultiplierCLM ℂ (crZetaSym ζ) u) := by
    ext ξ
    rw [fourier_fourierMultiplierCLM, smulLeftCLM_apply_apply (hasTemperateGrowth_crZetaSym ζ)]
    simp only [crZetaOp, Fin.sum_univ_three, FourierTransform.fourier_add,
      FourierTransform.fourier_neg, FourierTransform.fourier_smul]
    simp only [add_apply, neg_apply, smul_apply, hΔ, hd]
    have hk : ∀ j, inner ℝ ξ (ej j) = ξ j := fun j ↦ by
      simp [ej, EuclideanSpace.inner_single_right]
    have hn : ‖(2 * π) • ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
      simp [norm_smul, mul_pow, abs_of_pos Real.pi_pos]
    simp only [crZetaSym, hk, hn, Fin.sum_univ_three, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-- `Σ ζⱼ rⱼ = ⟨Re ζ, r⟩ + i ⟨Im ζ, r⟩` for real `r`. -/
theorem sum_zeta_mul (ζ : Fin 3 → ℂ) (ξ : R3) :
    ∑ j, ζ j * (((2 * π) * ξ j : ℝ) : ℂ) =
      (((2 * π) * ⟪reV ζ, ξ⟫_ℝ : ℝ) : ℂ) + Complex.I * (((2 * π) * ⟪imV ζ, ξ⟫_ℝ : ℝ) : ℂ) := by
  rw [inner_reV, inner_imV]
  apply Complex.ext <;> simp [Fin.sum_univ_three] <;> ring

variable {ζ : Fin 3 → ℂ} {s : ℝ} (b : OrthonormalBasis (Fin 3) ℝ R3)

theorem inner_basis_repr_symm (i : Fin 3) (y : R3) : ⟪b i, b.repr.symm y⟫_ℝ = y i := by
  rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Symbol identity**: `p_s(2πη) = p_ζ(2π ψ(η))`. -/
theorem pTau_eq_crZetaSym (hζ : IsCRZeta ζ s) (hb1 : b 1 = s⁻¹ • imV ζ)
    (hb2 : b 2 = s⁻¹ • reV ζ) (η : R3) : pTau s η = crZetaSym ζ (crPsi b s η) := by
  have hs := hζ.1
  have hre : reV ζ = s • b 2 := by rw [hb2, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have him : imV ζ = s • b 1 := by rw [hb1, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  set y := η + crShift s with hy
  have h1 : ⟪reV ζ, crPsi b s η⟫_ℝ = s * η 2 := by
    rw [crPsi, hre, real_inner_smul_left, inner_basis_repr_symm, ← hy]
    simp [hy, crShift, ej]
  have h2 : ⟪imV ζ, crPsi b s η⟫_ℝ = s * (η 1 + s / (2 * π)) := by
    rw [crPsi, him, real_inner_smul_left, inner_basis_repr_symm, ← hy]
    simp [hy, crShift, ej]
  have hcs : ‖crShift s‖ ^ 2 = (s / (2 * π)) ^ 2 := by
    simp [crShift, ej, norm_smul, abs_of_pos hs]
  have h3 : ‖(2 * π) • crPsi b s η‖ ^ 2 =
      (2 * π) ^ 2 * (‖η‖ ^ 2 + 2 * (s / (2 * π) * η 1) + (s / (2 * π)) ^ 2) := by
    rw [norm_smul, mul_pow, crPsi, LinearIsometryEquiv.norm_map, norm_add_sq_real, hcs,
      inner_crShift]
    simp [abs_of_pos Real.pi_pos]
  unfold crZetaSym
  rw [sum_zeta_mul, h1, h2, h3]
  have hf : freq η 2 = 2 * π * η 2 := by simp [freq]
  have hn : ‖freq η‖ ^ 2 = (2 * π) ^ 2 * ‖η‖ ^ 2 := by
    simp [freq, norm_smul, mul_pow, abs_of_pos Real.pi_pos]
  unfold pTau
  rw [hf, hn]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im] <;>
    field_simp <;> ring

end Symbol

/-! ## Section 5: `T` carries `X_ζ` to `X_0` and `L_ζ` to `P_s` -/

section Carry

variable {ζ : Fin 3 → ℂ} {s : ℝ} (b : OrthonormalBasis (Fin 3) ℝ R3)

theorem crX_eq_crX0 (hζ : IsCRZeta ζ s) (hb1 : b 1 = s⁻¹ • imV ζ) (hb2 : b 2 = s⁻¹ • reV ζ)
    (β : ℝ) (u : 𝓢(R3, ℂ)) : crX ζ s β u = crX0 s β (crT b s u) := by
  have hs := hζ.1
  unfold crX crX0
  rw [fourierMultiplierCLM_crT b s (g := fun ξ ↦ ((crXWeight ζ s ξ ^ β : ℝ) : ℂ))
    (hasTemperateGrowth_weight (hasTemperateGrowth_crZetaSym ζ) hs β)
    (hasTemperateGrowth_weight (hasTemperateGrowth_pTau s) hs β)
    (fun η ↦ by rw [crXWeight, pTau_eq_crZetaSym b hζ hb1 hb2]), norm_toL2_crT]

theorem crPair_crZetaOp_eq (hζ : IsCRZeta ζ s) (hb1 : b 1 = s⁻¹ • imV ζ)
    (hb2 : b 2 = s⁻¹ • reV ζ) (u v : 𝓢(R3, ℂ)) :
    crPair (crZetaOp ζ u) v = crPair (crPTau s (crT b s u)) (crT b s v) := by
  rw [crPTau_eq_fourierMultiplierCLM, fourierMultiplierCLM_crT b s (hasTemperateGrowth_crZetaSym ζ)
    (hasTemperateGrowth_pTau s) (pTau_eq_crZetaSym b hζ hb1 hb2),
    ← crZetaOp_eq_fourierMultiplierCLM,
    crPair_crT]

end Carry

/-! ## Section 6: the potential pairing under `T` -/

section QForm

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ)

/-- `G_m(u, v)(y) = ∂_m u(y) v̄(y) + u(y) ∂_m v̄(y)`, the integrand of the first-order part. -/
def qG (u v : 𝓢(R3, ℂ)) (m : R3) (y : R3) : ℂ :=
  ∂_{m} u y * conj (v y) + u y * conj (∂_{m} v y)

theorem qG_sum (u v : 𝓢(R3, ℂ)) (c : Fin 3 → ℝ) (m : Fin 3 → R3) (y : R3) :
    qG u v (∑ i, c i • m i) y = ∑ i, (c i : ℂ) * qG u v (m i) y := by
  simp only [qG, lineDerivOp_apply_eq_fderiv, map_smul, Fin.sum_univ_three,
    Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
  ring

theorem sum_smul_ej (c : Fin 3 → ℝ) : ∑ j, c j • ej j = WithLp.toLp 2 c := by
  ext k
  fin_cases k <;> simp [ej, Fin.sum_univ_three]

/-- Derivative of the modulation along a line. -/
theorem hasLineDerivAt_modChi (x m : R3) :
    HasLineDerivAt ℝ (modChi s) (modChi s x * ((((-(s * m 1)) : ℝ) : ℂ) * Complex.I)) x m := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(s * (x 1 + t * m 1))) (-(s * m 1)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ s * (x 1 + t * m 1)) (s * m 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (m 1)).const_add (x 1)).const_mul s
    exact h0.fun_neg
  have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
  unfold HasLineDerivAt
  convert h2 using 1
  · funext t
    simp [modChi]
  · simp [modChi]

theorem lineDeriv_crT (u : 𝓢(R3, ℂ)) (m x : R3) :
    ∂_{m} (crT b s u) x = modChi s x * ((((-(s * m 1)) : ℝ) : ℂ) * Complex.I) *
      u (b.repr.symm x) + modChi s x * ∂_{b.repr.symm m} u (b.repr.symm x) := by
  set w := compCLMOfContinuousLinearEquiv ℂ b.repr.symm.toLinearEquiv.toContinuousLinearEquiv u
  have hw : ∀ y, w y = u (b.repr.symm y) := fun y ↦ rfl
  have hfun : (crT b s u : R3 → ℂ) = fun y ↦ modChi s y * w y := by
    funext y; rw [crT_apply, hw]
  have hwd : HasLineDerivAt ℝ (w : R3 → ℂ) (∂_{m} w x) x m := by
    rw [lineDerivOp_apply_eq_fderiv]
    exact (DifferentiableAt.hasFDerivAt (w.differentiableAt (x := x))).hasLineDerivAt m
  have hprod : HasLineDerivAt ℝ (fun y ↦ modChi s y * w y)
      (modChi s x * ((((-(s * m 1)) : ℝ) : ℂ) * Complex.I) * w x + modChi s x * ∂_{m} w x) x m := by
    have := (hasLineDerivAt_modChi s x m).mul hwd
    unfold HasLineDerivAt at this ⊢
    convert this using 1
    simp [add_comm]
  rw [lineDerivOp_apply, hfun, hprod.lineDeriv, hw]
  congr 2
  have := lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ) m
    b.repr.symm.toLinearEquiv.toContinuousLinearEquiv u
  rw [show ∂_{m} w x = (∂_{m} w) x from rfl, this]
  rfl

/-- **The modulation cancels**: `G_m(Tu, Tv)(x) = G_{Q⁻¹m}(u, v)(Q⁻¹x)`. -/
theorem qG_crT (u v : 𝓢(R3, ℂ)) (m x : R3) :
    qG (crT b s u) (crT b s v) m x = qG u v (b.repr.symm m) (b.repr.symm x) := by
  unfold qG
  rw [lineDeriv_crT, lineDeriv_crT, crT_apply, crT_apply]
  set χ := modChi s x
  set c : ℂ := (((-(s * m 1)) : ℝ) : ℂ) * Complex.I
  have hχ : χ * conj χ = 1 := modChi_mul_conj s x
  have hc : c + conj c = 0 := by
    simp only [c, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  simp only [map_add, map_mul]
  linear_combination (∂_{b.repr.symm m} u (b.repr.symm x) * conj (v (b.repr.symm x)) +
    u (b.repr.symm x) * conj (∂_{b.repr.symm m} v (b.repr.symm x)) +
    (c + conj c) * u (b.repr.symm x) * conj (v (b.repr.symm x))) * hχ +
    u (b.repr.symm x) * conj (v (b.repr.symm x)) * hc

end QForm

/-! ## Section 7: the rotated field and the pairing identity -/

section Pairing

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ)

/-- The rotated field `a'(x) = Q a(Q⁻¹ x)`. -/
def rotField (a : R3 → Fin 3 → ℝ) (x : R3) (j : Fin 3) : ℝ :=
  b.repr (WithLp.toLp 2 (a (b.repr.symm x))) j

theorem continuous_rotField {a : R3 → Fin 3 → ℝ} (ha : Continuous a) :
    Continuous (rotField b a) := by
  refine continuous_pi fun j ↦ ?_
  have h1 : Continuous fun x : R3 ↦ (WithLp.toLp 2 (a (b.repr.symm x)) : R3) :=
    (PiLp.continuous_toLp 2 _).comp (ha.comp b.repr.symm.continuous)
  exact (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp (b.repr.continuous.comp h1)

theorem norm_toLp_le {c : Fin 3 → ℝ} {A : ℝ} (hA : 0 ≤ A) (hc : ∀ j, |c j| ≤ A) :
    ‖(WithLp.toLp 2 c : R3)‖ ≤ 3 * A := by
  rw [EuclideanSpace.norm_eq, show 3 * A = Real.sqrt ((3 * A) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have := fun j ↦ (sq_le_sq₀ (abs_nonneg _) hA).2 (hc j)
  simp only [sq_abs] at this
  nlinarith [this 0, this 1, this 2, sq_nonneg A]

theorem abs_rotField_le {a : R3 → Fin 3 → ℝ} {A : ℝ} (hA : 0 ≤ A) (haA : ∀ x j, |a x j| ≤ A)
    (x : R3) (j : Fin 3) : |rotField b a x j| ≤ 3 * A := by
  refine (abs_apply_le_norm _ j).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact norm_toLp_le hA (haA _)

theorem sum_sq_toLp (c : Fin 3 → ℝ) : ∑ j, c j ^ 2 = ‖(WithLp.toLp 2 c : R3)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

theorem sum_sq_rotField (a : R3 → Fin 3 → ℝ) (x : R3) :
    ∑ j, rotField b a x j ^ 2 = ∑ j, a (b.repr.symm x) j ^ 2 := by
  have e : (fun j ↦ rotField b a x j) =
      (b.repr (WithLp.toLp 2 (a (b.repr.symm x))) : R3).ofLp := rfl
  rw [show ∑ j, rotField b a x j ^ 2 = ∑ j, (fun j ↦ rotField b a x j) j ^ 2 from rfl, e,
    sum_sq_toLp, sum_sq_toLp]
  simp

theorem integrable_qG {c : R3 → ℂ} (hc : Continuous c) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C)
    (u v : 𝓢(R3, ℂ)) (m : R3) : Integrable (fun x ↦ c x * qG u v m x) := by
  have hq : Integrable (qG u v m) := by
    refine ((integrable_norm_mul_norm (∂_{m} u) v).add
      (integrable_norm_mul_norm u (∂_{m} v))).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (((∂_{m} u).continuous.mul (Complex.continuous_conj.comp v.continuous)).add
        (u.continuous.mul (Complex.continuous_conj.comp (∂_{m} v).continuous))).aestronglyMeasurable
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      exact le_rfl
  exact hq.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem crQForm_eq_qG (a : R3 → Fin 3 → ℝ) (u v : 𝓢(R3, ℂ)) :
    crQForm a u v = (∫ x, ((∑ j, a x j ^ 2 : ℝ) : ℂ) * u x * conj (v x)) -
      ∑ j, ∫ x, ((a x j : ℝ) : ℂ) * qG u v (ej j) x := rfl

theorem sum_qG_eq (a : R3 → Fin 3 → ℝ) (u v : 𝓢(R3, ℂ)) (y : R3) :
    ∑ j, ((a y j : ℝ) : ℂ) * qG u v (ej j) y = qG u v (WithLp.toLp 2 (a y)) y := by
  rw [← sum_smul_ej, qG_sum]

theorem sum_qG_crT_eq (a : R3 → Fin 3 → ℝ) (u v : 𝓢(R3, ℂ)) (x : R3) :
    ∑ j, ((rotField b a x j : ℝ) : ℂ) * qG (crT b s u) (crT b s v) (ej j) x =
      qG u v (WithLp.toLp 2 (a (b.repr.symm x))) (b.repr.symm x) := by
  simp_rw [qG_crT]
  have hj : ∀ j, b.repr.symm (ej j) = b j := fun j ↦ b.repr_symm_single j
  simp_rw [hj]
  rw [← qG_sum]
  congr 1
  exact b.sum_repr _

/-- **The potential pairing is carried by `T`** with the rotated field. -/
theorem crQForm_crT {a : R3 → Fin 3 → ℝ} (ha : Continuous a) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ x j, |a x j| ≤ A) (u v : 𝓢(R3, ℂ)) :
    crQForm a u v = crQForm (rotField b a) (crT b s u) (crT b s v) := by
  have hc : ∀ j, Continuous fun x ↦ ((a x j : ℝ) : ℂ) := fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp ha)
  have hc' : ∀ j, Continuous fun x ↦ ((rotField b a x j : ℝ) : ℂ) := fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_rotField b ha))
  have hb : ∀ x j, ‖((a x j : ℝ) : ℂ)‖ ≤ A := fun x j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact haA x j
  have hb' : ∀ x j, ‖((rotField b a x j : ℝ) : ℂ)‖ ≤ 3 * A := fun x j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rotField_le b hA haA x j
  rw [crQForm_eq_qG, crQForm_eq_qG]
  congr 1
  · -- zeroth order
    have : ∀ x, ((∑ j, rotField b a x j ^ 2 : ℝ) : ℂ) * crT b s u x * conj (crT b s v x) =
        (fun y ↦ ((∑ j, a y j ^ 2 : ℝ) : ℂ) * u y * conj (v y)) (b.repr.symm x) := fun x ↦ by
      rw [sum_sq_rotField, crT_apply, crT_apply, map_mul]
      calc _ = (modChi s x * conj (modChi s x)) * (((∑ j, a (b.repr.symm x) j ^ 2 : ℝ) : ℂ) *
            u (b.repr.symm x) * conj (v (b.repr.symm x))) := by ring
        _ = _ := by rw [modChi_mul_conj, one_mul]
    simp_rw [this]
    exact (integral_comp_crRepr_symm_complex b _).symm
  · -- first order
    rw [← integral_finsetSum _ (fun j _ ↦ integrable_qG (hc j) (fun x ↦ hb x j) u v (ej j)),
      ← integral_finsetSum _ (fun j _ ↦ integrable_qG (hc' j) (fun x ↦ hb' x j) _ _ (ej j))]
    have e1 : (fun x ↦ ∑ j, ((a x j : ℝ) : ℂ) * qG u v (ej j) x) =
        fun x ↦ qG u v (WithLp.toLp 2 (a x)) x := funext (sum_qG_eq a u v)
    have e2 : (fun x ↦ ∑ j, ((rotField b a x j : ℝ) : ℂ) * qG (crT b s u) (crT b s v) (ej j) x) =
        fun x ↦ qG u v (WithLp.toLp 2 (a (b.repr.symm x))) (b.repr.symm x) :=
      funext (sum_qG_crT_eq b s a u v)
    beta_reduce
    rw [e1, e2]
    exact (integral_comp_crRepr_symm_complex b (fun y ↦ qG u v (WithLp.toLp 2 (a y)) y)).symm

end Pairing

/-! ## Section 8: the interface theorem -/

/-- **Normal form** (interface statement of `R5_INTERFACE.md`): rotation + modulation carries a
general CGO `ζ` of size `s` to the `P_s` normal form. -/
theorem exists_crNormalForm {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) :
    ∃ T : 𝓢(R3, ℂ) → 𝓢(R3, ℂ), Function.Surjective T ∧
      (∀ u, crX ζ s (1 / 2) u = crX0 s (1 / 2) (T u)) ∧
      (∀ (R : ℝ) u, (∀ x : R3, R < ‖x‖ → u x = 0) → ∀ x : R3, R < |x 2| → T u x = 0) ∧
      ∀ (a : R3 → Fin 3 → ℝ), Continuous a → ∀ A : ℝ, (∀ x j, |a x j| ≤ A) →
        ∃ a' : R3 → Fin 3 → ℝ, Continuous a' ∧ (∀ x j, |a' x j| ≤ 3 * A) ∧
          ∀ u v, crPair (crZetaOp ζ u) v + crQForm a u v =
            crPair (crPTau s (T u)) (T v) + crQForm a' (T u) (T v) := by
  obtain ⟨b, hb1, hb2⟩ := exists_crBasis hζ
  refine ⟨crT b s, crT_surjective b s, fun u ↦ crX_eq_crX0 b hζ hb1 hb2 _ u,
    fun R u hu x hx ↦ crT_support b s hu x hx, fun a ha A haA ↦ ?_⟩
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (haA 0 0)
  refine ⟨rotField b a, continuous_rotField b ha, abs_rotField_le b hA haA, fun u v ↦ ?_⟩
  rw [crPair_crZetaOp_eq b hζ hb1 hb2, crQForm_crT b s ha hA haA]

end MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D
