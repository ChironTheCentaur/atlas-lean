/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradDesign3D

/-!
# Sizes of the harmonic exponentials (Lemma X)

Rung R6 of `quadgrad-stab-3d` (`PAPER_STEP.md` §4 Lemma X). With `Z = Σ|ζᵢ|`, on `Q̄`:
`‖D^n Re(c e^{ζ·x})‖ ≤ |c| e^{πZ} Zⁿ`, so `‖gE c ζ‖_{C³(Q̄)} ≤ |c| e^{πZ}(1+Z)³`,
`|gE c ζ| ≤ |c| e^{πZ}` and `‖gE c ζ‖²_{L²(∂Q)} ≤ 6π²(|c| e^{πZ})²`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- `Z = Σ |ζᵢ|`. -/
def zN (ζ : Fin 3 → ℂ) : ℝ := ∑ i, ‖ζ i‖

lemma zN_nonneg (ζ : Fin 3 → ℂ) : 0 ≤ zN ζ := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_Lz_le (ζ : Fin 3 → ℂ) : ‖Lz ζ‖ ≤ zN ζ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zN_nonneg ζ) fun x => ?_
  rw [Lz_apply, zN, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)

lemma re_Lz_le (ζ : Fin 3 → ℂ) {x : R3} (hx : x ∈ cubeQc) : (Lz ζ x).re ≤ π * zN ζ := by
  rw [Lz_apply, Complex.re_sum, zN, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hxj := hx j (mem_univ _)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc (ζ j).re * x j ≤ |(ζ j).re| * x j := mul_le_mul_of_nonneg_right (le_abs_self _) hxj.1
    _ ≤ ‖ζ j‖ * π := mul_le_mul (Complex.abs_re_le_norm _) hxj.2 hxj.1 (norm_nonneg _)
    _ = π * ‖ζ j‖ := mul_comm _ _

lemma norm_iteratedFDeriv_cexp_mul (c : ℂ) (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n (fun w : ℂ => c * Complex.exp w) z‖ ≤ ‖c‖ * Real.exp z.re := by
  have hcd : ContDiff ℂ ⊤ (fun w : ℂ => c * Complex.exp w) :=
    contDiff_const.mul Complex.contDiff_exp
  have hn : ContDiffAt ℂ n (fun w : ℂ => c * Complex.exp w) z :=
    (hcd.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [← hn.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_const_mul c (Complex.contDiff_exp.contDiffAt (n := n))]
  have he : iteratedDeriv n Complex.exp z = Complex.exp z := by
    have := congrFun (iteratedDeriv_cexp_const_mul n 1) z
    simpa using this
  rw [he, norm_mul, Complex.norm_exp]

lemma norm_iteratedFDeriv_gE_le (c : ℂ) (ζ : Fin 3 → ℂ) (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ n (gE c ζ) x‖ ≤ ‖c‖ * Real.exp (Lz ζ x).re * ‖Lz ζ‖ ^ n := by
  set h : ℂ → ℂ := fun w => c * Complex.exp w
  have hh : ContDiff ℝ ⊤ h := contDiff_const.mul Complex.contDiff_exp
  have e : gE c ζ = Complex.reCLM ∘ (h ∘ Lz ζ) := rfl
  have hcomp : ContDiff ℝ ⊤ (h ∘ Lz ζ) := hh.comp (Lz ζ).contDiff
  rw [e, Complex.reCLM.iteratedFDeriv_comp_left (hcomp.contDiffAt (x := x))
    (by exact_mod_cast le_top)]
  refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [Complex.reCLM_norm, one_mul, (Lz ζ).iteratedFDeriv_comp_right hh x
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  exact norm_iteratedFDeriv_cexp_mul c n _

/-- `C³` size of `Re(c e^{ζ·x})` on `Q̄`. -/
def sizeE (c : ℂ) (ζ : Fin 3 → ℂ) : ℝ := ‖c‖ * Real.exp (π * zN ζ) * (1 + zN ζ) ^ 3

lemma c3Le_gE (c : ℂ) (ζ : Fin 3 → ℂ) : C3Le (gE c ζ) (sizeE c ζ) := by
  intro x hx n hn
  refine (norm_iteratedFDeriv_gE_le c ζ n x).trans ?_
  have hZ := zN_nonneg ζ
  have h1 : ‖Lz ζ‖ ^ n ≤ (1 + zN ζ) ^ 3 :=
    calc ‖Lz ζ‖ ^ n ≤ (1 + zN ζ) ^ n := by
          gcongr; exact (norm_Lz_le ζ).trans (by linarith)
      _ ≤ (1 + zN ζ) ^ 3 := pow_le_pow_right₀ (by linarith) hn
  unfold sizeE
  gcongr
  exact re_Lz_le ζ hx

lemma abs_gE_le (c : ℂ) (ζ : Fin 3 → ℂ) {x : R3} (hx : x ∈ cubeQc) :
    |gE c ζ x| ≤ ‖c‖ * Real.exp (π * zN ζ) := by
  rw [gE]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, eZ, Complex.norm_exp]
  gcongr
  exact re_Lz_le ζ hx

open MeasureTheory in
lemma faceL2Sq_le_of_abs_le {g : R3 → ℝ} {B : ℝ} (hB : ∀ x ∈ cubeQc, |g x| ≤ B) :
    faceL2Sq g ≤ 6 * π ^ 2 * B ^ 2 := by
  have hvol : volume (Icc (0 : Fin 2 → ℝ) (fun _ => π)) < ⊤ := by
    rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hvr : volume.real (Icc (0 : Fin 2 → ℝ) (fun _ => π)) = π ^ 2 := by
    rw [measureReal_def, Real.volume_Icc_pi]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  have hface : ∀ (i : Fin 3) (c : ℝ), c ∈ Icc 0 π →
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (g (Fin.insertNth i c y)) ^ 2 ≤ π ^ 2 * B ^ 2 := by
    intro i c hc
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := B ^ 2) hvol
      (f := fun y => (g (Fin.insertNth i c y)) ^ 2) fun y hy => by
        rw [Real.norm_eq_abs, abs_pow]
        have := hB _ (insertNth_mem_cubeQc i hc hy)
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [hvr] at this
    linarith [le_abs_self (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (g (Fin.insertNth i c y)) ^ 2),
      Real.norm_eq_abs (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (g (Fin.insertNth i c y)) ^ 2)]
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  unfold faceL2Sq
  calc _ ≤ ∑ _i : Fin 3, (π ^ 2 * B ^ 2 + π ^ 2 * B ^ 2) :=
        Finset.sum_le_sum fun i _ => add_le_add (hface i 0 h0) (hface i π hπ)
    _ = 6 * π ^ 2 * B ^ 2 := by simp; ring

lemma sqrt_faceL2Sq_gE_le (c : ℂ) (ζ : Fin 3 → ℂ) :
    √(faceL2Sq (gE c ζ)) ≤ 3 * π * (‖c‖ * Real.exp (π * zN ζ)) := by
  have hB : 0 ≤ ‖c‖ * Real.exp (π * zN ζ) := by positivity
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (faceL2Sq_le_of_abs_le fun x hx => abs_gE_le c ζ hx).trans ?_
  nlinarith [Real.pi_pos, sq_nonneg (π * (‖c‖ * Real.exp (π * zN ζ)))]

/-! ### Sizes of the design triples -/

/-- `ℓ¹` size of frame coordinates. -/
def l1 (z : Fin 3 → ℂ) : ℝ := ∑ a, ‖z a‖

lemma zN_toStd_le {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (z : Fin 3 → ℂ) :
    zN (toStd e z) ≤ 3 * l1 z := by
  have h : ∀ i, ‖toStd e z i‖ ≤ l1 z := fun i => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z a‖ * |e a i| ≤ ‖z a‖ * 1 := by gcongr; exact he.abs_le_one a i
      _ = ‖z a‖ := mul_one _
  calc zN (toStd e z) ≤ ∑ _i : Fin 3, l1 z := Finset.sum_le_sum fun i _ => h i
    _ = 3 * l1 z := by simp

lemma norm_betaK_le {ρ K : ℝ} (hρ : 0 < ρ) : ‖betaK ρ K‖ ≤ (ρ + 2) / 2 := by
  have hne := two_add_I_ne ρ K hρ
  have hlow : ρ ≤ ‖(K : ℂ) + Complex.I * ρ‖ := by
    have := Complex.abs_im_le_norm ((K : ℂ) + Complex.I * ρ)
    simpa [abs_of_pos hρ] using this
  have hup : ‖(ρ : ℂ) - 2 * Complex.I‖ ≤ ρ + 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat]
  rw [betaK, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  calc ρ * ‖(ρ : ℂ) - 2 * Complex.I‖ ≤ ρ * (ρ + 2) := by gcongr
    _ ≤ (ρ + 2) / 2 * (2 * ‖(K : ℂ) + Complex.I * ρ‖) := by nlinarith

lemma l1_wA (k : Fin 7) : l1 (wA k) ≤ 2 := by
  fin_cases k <;> simp [l1, wA, Fin.sum_univ_three] <;> norm_num

lemma l1_wB (k : Fin 7) : l1 (wB k) ≤ 2 := by
  fin_cases k <;> simp [l1, wB, Fin.sum_univ_three] <;> norm_num

lemma l1_z2 {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7) : l1 (z2 ρ k) ≤ ρ + 2 := by
  by_cases hk : k = 0
  · subst hk
    simp [l1, z2, Fin.sum_univ_three, abs_of_pos hρ]
  · simp only [z2, hk, ↓reduceIte, l1, Pi.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
    calc ‖betaK ρ (Kk k)‖ * ∑ a, ‖wB k a‖ ≤ (ρ + 2) / 2 * 2 :=
          mul_le_mul (norm_betaK_le hρ) (l1_wB k) (by positivity) (by positivity)
      _ = ρ + 2 := by ring

lemma l1_sub (z z' : Fin 3 → ℂ) : l1 (z - z') ≤ l1 z + l1 z' := by
  rw [l1, l1, l1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_sub_le _ _

lemma l1_z0 {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7) : l1 (z0 ρ k) ≤ 2 * ρ + 4 := by
  have hb : l1 ![-Complex.I * ρ, 0, 0] = ρ := by
    simp [l1, Fin.sum_univ_three, abs_of_pos hρ]
  have h3 := l1_sub (![-Complex.I * ρ, 0, 0] - wA k) (z2 ρ k)
  have h4 := l1_sub (![-Complex.I * ρ, 0, 0]) (wA k)
  have h1 := l1_wA k
  have h2 := l1_z2 hρ k
  rw [hb] at h4
  rw [z0, z1]
  linarith

/-- Every vector of the seven triples has `Z = Σ|ζᵢ| ≤ 6ρ + 12`. -/
theorem zN_Zt_le {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7)
    (t : Fin 3) : zN (Zt e ρ k t) ≤ 6 * ρ + 12 := by
  fin_cases t
  · exact (zN_toStd_le he _).trans (by linarith [l1_z0 hρ k])
  · exact (zN_toStd_le he _).trans (by linarith [l1_wA k, show l1 (z1 k) = l1 (wA k) from rfl])
  · exact (zN_toStd_le he _).trans (by linarith [l1_z2 hρ k])

lemma sizeE_mono {c : ℂ} {ζ : Fin 3 → ℂ} {Z : ℝ} (h : zN ζ ≤ Z) :
    sizeE c ζ ≤ ‖c‖ * Real.exp (π * Z) * (1 + Z) ^ 3 := by
  have := zN_nonneg ζ
  unfold sizeE
  gcongr

end MathlibExt.Analysis.Scattering.QuadGradForward3D
