/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn

/-!
# A Berger–Coburn block: nonnegative heat transform, small Toeplitz form

PARTIAL — sections being filled in.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock

open MeasureTheory Complex MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn

instance : SFinite fockMeasure := by rw [fockMeasure]; infer_instance

/-! ### Gaussian integrals on `ℂ` with holomorphic and antiholomorphic linear terms -/

/-- The Gaussian `e^{-b|z|² + αz + βz̄}` read in real coordinates `z = v₀ + v₁ i`. -/
theorem gaussC_comp_equivPi (b : ℝ) (α β : ℂ) (v : Fin 2 → ℝ) :
    cexp (-(b : ℂ) * (‖measurableEquivPi.symm v‖ : ℂ) ^ 2 + α * measurableEquivPi.symm v +
        β * (starRingEnd ℂ) (measurableEquivPi.symm v)) =
      cexp (-(b : ℂ) * ∑ i, ((v i : ℝ) : ℂ) ^ 2 +
        ∑ i, (![α + β, I * (α - β)] : Fin 2 → ℂ) i * (v i : ℝ)) := by
  rw [measurableEquivPi_symm_apply]
  have hn : (‖((v 0 : ℝ) : ℂ) + (v 1 : ℝ) * I‖ : ℂ) ^ 2 = (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    push_cast; ring
  rw [hn]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem integrable_gaussC {b : ℝ} (hb : 0 < b) (α β : ℂ) :
    Integrable (fun z : ℂ => cexp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + α * z + β * (starRingEnd ℂ) z)) := by
  rw [← (Complex.volume_preserving_equiv_pi.symm _).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp only [Function.comp_def, gaussC_comp_equivPi]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add (by simpa using hb) _

/-- `∫ e^{-b|z|² + αz + βz̄} dA = (π/b) e^{αβ/b}`. -/
theorem integral_gaussC {b : ℝ} (hb : 0 < b) (α β : ℂ) :
    ∫ z : ℂ, cexp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + α * z + β * (starRingEnd ℂ) z) =
      (Real.pi / b : ℂ) * cexp (α * β / b) := by
  rw [← (Complex.volume_preserving_equiv_pi.symm _).integral_comp'
    (fun z : ℂ => cexp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + α * z + β * (starRingEnd ℂ) z))]
  simp only [gaussC_comp_equivPi]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using hb)]
  have hcard : ((Fintype.card (Fin 2) : ℂ) / 2) = 1 := by simp
  rw [hcard, Complex.cpow_one]
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  congr 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Plane waves against coherent states -/

/-- The plane wave `e_ξ(z) = e^{i⟨ξ, z⟩}` (real inner product on `ℂ ≅ ℝ²`). -/
noncomputable def planeWave (ξ z : ℂ) : ℂ := cexp (I * (inner ℝ ξ z : ℝ))

theorem continuous_planeWave : Continuous fun p : ℂ × ℂ => planeWave p.1 p.2 := by
  unfold planeWave; fun_prop

theorem norm_planeWave (ξ z : ℂ) : ‖planeWave ξ z‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem planeWave_zero_right (ξ : ℂ) : planeWave ξ 0 = 1 := by simp [planeWave]

theorem planeWave_zero_left (z : ℂ) : planeWave 0 z = 1 := by simp [planeWave]

theorem ofReal_inner (ξ z : ℂ) :
    ((inner ℝ ξ z : ℝ) : ℂ) = ((starRingEnd ℂ) ξ * z + ξ * (starRingEnd ℂ) z) / 2 := by
  rw [Complex.inner, Complex.re_eq_add_conj]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- `e_{ξ - η}(z) = e_ξ(z) · conj (e_η(z))`. -/
theorem planeWave_sub (ξ η z : ℂ) :
    planeWave (ξ - η) z = planeWave ξ z * (starRingEnd ℂ) (planeWave η z) := by
  unfold planeWave
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The plane-wave matrix coefficient `⟨e_ξ k_a, k_b⟩ = ∫ e_ξ k_a k̄_b dμ`. -/
noncomputable def matrixCoeff (ξ a b : ℂ) : ℂ :=
  ∫ z, planeWave ξ z * coherent a z * (starRingEnd ℂ) (coherent b z) ∂fockMeasure

/-- The integrand of `matrixCoeff` against Lebesgue measure is a Gaussian. -/
theorem fockDensity_smul_planeWave_coherent (ξ a b z : ℂ) :
    fockDensity z • (planeWave ξ z * coherent a z * (starRingEnd ℂ) (coherent b z)) =
      ((2 * Real.pi)⁻¹ : ℂ) * cexp (-(‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) *
        cexp (-((1 / 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 + ((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) / 2 * z +
          (b + I * ξ) / 2 * (starRingEnd ℂ) z) := by
  simp only [fockDensity, planeWave, coherent, Complex.real_smul, ← Complex.exp_conj, ofReal_inner]
  simp only [map_sub, map_mul, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal,
    map_ofNat]
  push_cast
  rw [mul_assoc ((2 * (Real.pi : ℂ))⁻¹), mul_assoc ((2 * (Real.pi : ℂ))⁻¹)]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem integrable_planeWave_coherent (ξ a b : ℂ) :
    Integrable (fun z => planeWave ξ z * coherent a z * (starRingEnd ℂ) (coherent b z))
      fockMeasure := by
  rw [integrable_fockMeasure_iff]
  simp only [fockDensity_smul_planeWave_coherent]
  exact (integrable_gaussC (by norm_num) _ _).const_mul _

/-- **Plane-wave matrix coefficients of coherent states:**
`⟨e_ξ k_a, k_b⟩ = e^{(ā + i ξ̄)(b + i ξ)/2 - |a|²/4 - |b|²/4}`. -/
theorem matrixCoeff_eq (ξ a b : ℂ) :
    matrixCoeff ξ a b = cexp (((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) * (b + I * ξ) / 2 -
      (‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) := by
  rw [matrixCoeff, integral_fockMeasure]
  simp only [fockDensity_smul_planeWave_coherent]
  rw [integral_const_mul, integral_gaussC (by norm_num)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (-(‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) =
      ((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) * (b + I * ξ) / 2 - (‖a‖ : ℂ) ^ 2 / 4 -
        (‖b‖ : ℂ) ^ 2 / 4 - ((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) * (b + I * ξ) / 2 by ring,
    Complex.exp_sub (_ - _ - _)]
  push_cast
  field_simp

theorem continuous_matrixCoeff (a b : ℂ) : Continuous fun ξ => matrixCoeff ξ a b := by
  simp only [matrixCoeff_eq]; fun_prop

/-! ### The Moyal identity for coherent states -/

/-- The Gaussian weight `e^{|ζ|²/2}` that undoes the plane-wave damping. -/
noncomputable def moyalWeight (ζ : ℂ) : ℂ := (Real.exp (‖ζ‖ ^ 2 / 2) : ℂ)

theorem moyal_term_pointwise (ξ a b c d : ℂ) :
    moyalWeight ξ * matrixCoeff ξ a b * (starRingEnd ℂ) (matrixCoeff ξ c d) =
      cexp (((starRingEnd ℂ) a * b + c * (starRingEnd ℂ) d) / 2 -
          ((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2 + (‖c‖ : ℂ) ^ 2 + (‖d‖ : ℂ) ^ 2) / 4) *
        cexp (-((1 / 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          I * ((starRingEnd ℂ) a - (starRingEnd ℂ) d) / 2 * ξ +
          I * (b - c) / 2 * (starRingEnd ℂ) ξ) := by
  simp only [moyalWeight, matrixCoeff_eq, ← Complex.exp_conj, Complex.ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_mul, map_add, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  have hI := Complex.I_sq
  have hξ := Complex.mul_conj' ξ
  push_cast
  linear_combination (ξ * (starRingEnd ℂ) ξ) * hI - hξ

theorem integrable_moyal_term (a b c d : ℂ) :
    Integrable fun ξ => moyalWeight ξ * matrixCoeff ξ a b * (starRingEnd ℂ) (matrixCoeff ξ c d) := by
  simp only [moyal_term_pointwise]
  exact (integrable_gaussC (by norm_num) _ _).const_mul _

/-- **Moyal identity, coherent-state form:**
`∫ e^{|ξ|²/2} ⟨e_ξ k_a, k_b⟩ conj ⟨e_ξ k_c, k_d⟩ dξ = 2π ⟨k_a, k_c⟩ conj ⟨k_b, k_d⟩`. -/
theorem integral_moyal_term (a b c d : ℂ) :
    ∫ ξ, moyalWeight ξ * matrixCoeff ξ a b * (starRingEnd ℂ) (matrixCoeff ξ c d) =
      2 * Real.pi * (∫ z, coherent a z * (starRingEnd ℂ) (coherent c z) ∂fockMeasure) *
        (starRingEnd ℂ) (∫ z, coherent b z * (starRingEnd ℂ) (coherent d z) ∂fockMeasure) := by
  simp only [moyal_term_pointwise]
  rw [integral_const_mul, integral_gaussC (by norm_num), integral_coherent_mul_conj,
    integral_coherent_mul_conj, ← Complex.exp_conj]
  push_cast
  rw [mul_comm (cexp _) _, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  · ring
  · simp only [map_sub, map_mul, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal,
      map_ofNat]
    have hI := Complex.I_sq
    field_simp
    linear_combination ((4 : ℂ) * ((starRingEnd ℂ) a - (starRingEnd ℂ) d) * (b - c)) * hI

end MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
