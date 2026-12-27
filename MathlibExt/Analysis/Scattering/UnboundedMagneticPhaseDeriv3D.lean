/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D

/-!
# MS3d-P3: Bernstein bounds for the Haberman phase

`Qf σ g = ∫|g|³ + slobD σ g` (the cube of the `W^{σ,3}` size used by the slice bound).
`QB σ ρ F` says a family of sources `F N U A` (`N ≥ 1`, frame `U`, potential `A`) is continuous,
vanishes off the ball of radius `ρ`, and has `Qf σ (F N U A) ≤ C · Σⱼ Qf σ (Aⱼ)` with one `C`.

* `QB.add`, `QB.congr`, `qb_term` (cutoff × low-pass piece);
* `enorm_cauchyPhase_le_of_qb`: the phase of a `QB` family is bounded by `C (Σ Qf Aⱼ)^{1/3}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set
open scoped ENNReal LineDeriv SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-- `∫|g|³ + slobD σ g`. -/
def Qf (σ : ℝ) (g : R3 → ℂ) : ℝ≥0∞ := (∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + slobD σ g

theorem rpow_three_add_le (x y : ℝ≥0∞) :
    (x + y) ^ (3 : ℝ) ≤ 4 * (x ^ (3 : ℝ) + y ^ (3 : ℝ)) := by
  have h4 : (2 : ℝ≥0∞) ^ ((3 : ℝ) - 1) = 4 := by
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
  rw [← h4]; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)

theorem enorm_add_rpow_le (u v : ℂ) :
    ‖u + v‖ₑ ^ (3 : ℝ) ≤ 4 * (‖u‖ₑ ^ (3 : ℝ) + ‖v‖ₑ ^ (3 : ℝ)) :=
  (ENNReal.rpow_le_rpow (eNorm_add_le u v) (by norm_num)).trans (rpow_three_add_le _ _)

theorem Qf_add_le (σ : ℝ) {g h : R3 → ℂ} (hg : Measurable g) (hh : Measurable h) :
    Qf σ (fun a => g a + h a) ≤ 4 * (Qf σ g + Qf σ h) := by
  have hL : ∫⁻ a, ‖g a + h a‖ₑ ^ (3 : ℝ) ≤
      4 * ((∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + ∫⁻ a, ‖h a‖ₑ ^ (3 : ℝ)) := by
    rw [← lintegral_add_left (hg.eNorm.pow_const _), ← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono fun a => enorm_add_rpow_le _ _
  have hS : slobD σ (fun a => g a + h a) ≤ 4 * (slobD σ g + slobD σ h) := by
    simp only [slobD]
    have hmg : ∀ a, Measurable fun b => ‖g a - g b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) :=
      fun a => measurable_slobIntegrand hg _ measurable_const measurable_id
    have hmg2 : Measurable fun a => ∫⁻ b, ‖g a - g b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) :=
      (measurable_slobIntegrand hg _ measurable_fst measurable_snd).lintegral_prod_right'
    rw [← lintegral_add_left hmg2, ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun a => ?_
    rw [← lintegral_add_left (hmg a), ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun b => ?_
    rw [← ENNReal.add_div, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    have e : g a + h a - (g b + h b) = (g a - g b) + (h a - h b) := by ring
    rw [e]; exact enorm_add_rpow_le _ _
  calc Qf σ (fun a => g a + h a)
      ≤ 4 * ((∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + ∫⁻ a, ‖h a‖ₑ ^ (3 : ℝ)) +
        4 * (slobD σ g + slobD σ h) := add_le_add hL hS
    _ = _ := by unfold Qf; ring

theorem Qf_const_mul (σ : ℝ) (c : ℂ) (g : R3 → ℂ) :
    Qf σ (fun a => c * g a) = ‖c‖ₑ ^ (3 : ℝ) * Qf σ g := by
  have hc : ‖c‖ₑ ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
  unfold Qf
  rw [slobD_const_mul, mul_add]
  congr 1
  simp only [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  exact lintegral_const_mul' _ _ hc

/-- The cutoff constant `5M³ + 4∫ cutKer`. -/
def cutC (M L σ : ℝ) : ℝ≥0∞ := 5 * ENNReal.ofReal (M ^ 3) + 4 * ∫⁻ h, cutKer M L σ h

theorem cutC_ne_top {M L σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : cutC M L σ ≠ ⊤ := by
  unfold cutC
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (by norm_num) (lintegral_cutKer_ne_top hσ0 hσ1)⟩

theorem Qf_mul_le {χ f : R3 → ℂ} (hχ : Measurable χ) (hf : Measurable f) {M L σ : ℝ}
    (hσ0 : 0 < σ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hχM : ∀ a, ‖χ a‖ ≤ M)
    (hχL : ∀ a b, ‖χ a - χ b‖ ≤ L * ‖a - b‖) :
    Qf σ (fun a => χ a * f a) ≤ cutC M L σ * Qf σ f := by
  have h1 := lintegral_mul_rpow_le (f := f) hχM
  have h2 := slobD_mul_le hχ hf hσ0 hM hL hχM hχL
  set m := ENNReal.ofReal (M ^ 3)
  set I := ∫⁻ h, cutKer M L σ h
  set Lf := ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)
  calc Qf σ (fun a => χ a * f a) ≤ m * Lf + 4 * (m * slobD σ f + I * Lf) := add_le_add h1 h2
    _ ≤ (m * Lf + 4 * (m * slobD σ f + I * Lf)) +
          (4 * m * Lf + m * slobD σ f + 4 * I * slobD σ f) := le_self_add
    _ = cutC M L σ * Qf σ f := by unfold cutC Qf; ring

theorem Qf_convK_le {K f : R3 → ℂ} (hK : Measurable K) (hf : Measurable f) (σ : ℝ)
    (hint : ∀ a, Integrable (fun z => K z * f (a - z))) :
    Qf σ (convK K f) ≤ (∫⁻ z, ‖K z‖ₑ) ^ (3 : ℝ) * Qf σ f := by
  unfold Qf; rw [mul_add]
  exact add_le_add (lintegral_convK_rpow_le hK hf) (slobD_convK_le hK hf σ hint)

theorem continuous_convK_dil (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) : Continuous (convK (dil N κ) f) :=
  (differentiable_convK_dil κ hN hf).continuous

/-- A cutoff times a low-pass piece. -/
theorem Qf_term_le {χ : R3 → ℂ} (hχ : Measurable χ) {M L σ : ℝ} (hσ0 : 0 < σ) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hχM : ∀ a, ‖χ a‖ ≤ M) (hχL : ∀ a b, ‖χ a - χ b‖ ≤ L * ‖a - b‖)
    (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    Qf σ (fun a => χ a * convK (dil N κ) f a) ≤
      cutC M L σ * (ENNReal.ofReal (∫ z, ‖κ z‖) ^ (3 : ℝ) * Qf σ f) := by
  refine (Qf_mul_le hχ (continuous_convK_dil κ hN hf).measurable hσ0 hM hL hχM hχL).trans ?_
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_enorm_dil κ hN]
  exact Qf_convK_le (measurable_dil κ N) hfm σ (integrable_dil_mul κ hN hf)

/-! ## Families of sources -/

/-- Data: `N`, frame `U`, potential `A`. -/
abbrev SrcFam := ℝ → (R3 ≃ₗᵢ[ℝ] R3) → (Fin 3 → R3 → ℂ) → R3 → ℂ

/-- Admissible potentials. -/
def AdmA (A : Fin 3 → R3 → ℂ) : Prop := (∀ j, Integrable (A j)) ∧ ∀ j, Measurable (A j)

/-- `F` is continuous, vanishes off `ball 0 ρ`, and `Qf σ (F N U A) ≤ C Σⱼ Qf σ Aⱼ`. -/
def QB (σ ρ : ℝ) (F : SrcFam) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℝ, 1 ≤ N → ∀ U A, AdmA A →
    Continuous (F N U A) ∧ (∀ z, ρ < ‖z‖ → F N U A z = 0) ∧
      Qf σ (F N U A) ≤ C * ∑ j, Qf σ (A j)

theorem QB.add {σ ρ : ℝ} {F G : SrcFam} (hF : QB σ ρ F) (hG : QB σ ρ G) :
    QB σ ρ (fun N U A a => F N U A a + G N U A a) := by
  obtain ⟨C1, h1, hF⟩ := hF
  obtain ⟨C2, h2, hG⟩ := hG
  refine ⟨4 * (C1 + C2), ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨h1, h2⟩),
    fun N hN U A hA => ?_⟩
  obtain ⟨c1, s1, q1⟩ := hF N hN U A hA
  obtain ⟨c2, s2, q2⟩ := hG N hN U A hA
  refine ⟨c1.add c2, fun z hz => by simp only [s1 z hz, s2 z hz, add_zero], ?_⟩
  refine (Qf_add_le σ c1.measurable c2.measurable).trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul' le_rfl (add_le_add q1 q2)

theorem QB.congr {σ ρ : ℝ} {F G : SrcFam} (hF : QB σ ρ F)
    (h : ∀ N : ℝ, 1 ≤ N → ∀ U A, AdmA A → G N U A = F N U A) : QB σ ρ G := by
  obtain ⟨C, hC, hF⟩ := hF
  exact ⟨C, hC, fun N hN U A hA => by rw [h N hN U A hA]; exact hF N hN U A hA⟩

/-- A cutoff family with uniform sup and Lipschitz bounds. -/
structure CutFam (ρ M L : ℝ) (χ : ℝ → (R3 ≃ₗᵢ[ℝ] R3) → R3 → ℂ) : Prop where
  cont : ∀ N U, Continuous (χ N U)
  supp : ∀ N U z, ρ < ‖z‖ → χ N U z = 0
  sup : ∀ N : ℝ, 1 ≤ N → ∀ U a, ‖χ N U a‖ ≤ M
  lip : ∀ N : ℝ, 1 ≤ N → ∀ U a b, ‖χ N U a - χ N U b‖ ≤ L * ‖a - b‖

theorem qb_term {σ ρ M L : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {χ : ℝ → (R3 ≃ₗᵢ[ℝ] R3) → R3 → ℂ} (hχ : CutFam ρ M L χ) (κ : 𝓢(R3, ℂ)) (j : Fin 3) :
    QB σ ρ (fun N U A a => χ N U a * convK (dil N κ) (A j) a) := by
  refine ⟨cutC M L σ * ENNReal.ofReal (∫ z, ‖κ z‖) ^ (3 : ℝ),
    ENNReal.mul_ne_top (cutC_ne_top hσ0 hσ1)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
    fun N hN U A hA => ⟨(hχ.cont N U).mul (continuous_convK_dil κ (by linarith) (hA.1 j)),
      fun z hz => by simp only [hχ.supp N U z hz, zero_mul], ?_⟩⟩
  refine (Qf_term_le (hχ.cont N U).measurable hσ0 hM hL (hχ.sup N hN U) (hχ.lip N hN U) κ
    (by linarith) (hA.1 j) (hA.2 j)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  exact Finset.single_le_sum (f := fun j => Qf σ (A j)) (fun _ _ => zero_le) (Finset.mem_univ j)

/-- **The phase of a `QB` family.** -/
theorem enorm_cauchyPhase_le_of_qb {σ ρ : ℝ} (hσ : 1 / 3 < σ) {F : SrcFam} (hF : QB σ ρ F) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℝ, 1 ≤ N → ∀ U A, AdmA A → ∀ ζ0 : Fin 3 → ℂ, IsUnitCR ζ0 →
      ∀ x, ‖cauchyPhase ζ0 (F N U A) x‖ₑ ≤ C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) := by
  obtain ⟨CF, hCF, hF⟩ := hF
  obtain ⟨C, hC, hb⟩ := enorm_cauchy_plane_le hσ ρ
  refine ⟨C * CF ^ (1 / (3 : ℝ)), ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCF), fun N hN U A hA ζ0 hζ x => ?_⟩
  obtain ⟨hc, hs, hq⟩ := hF N hN U A hA
  rw [cauchyPhase_eq, eNorm_mul]
  have h2 : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  calc _ ≤ 1 * ‖∫ w : ℂ, w⁻¹ * F N U A (x - planeMap ζ0 w)‖ₑ := mul_le_mul' h2 le_rfl
    _ = ‖∫ w : ℂ, w⁻¹ * F N U A (x - planeIso hζ w)‖ₑ := by rw [one_mul]; rfl
    _ ≤ C * Qf σ (F N U A) ^ (1 / (3 : ℝ)) := hb _ hc hs (planeIso hζ) x
    _ ≤ C * (CF * ∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hq (by norm_num))
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]

theorem QB.sum3 {σ ρ : ℝ} {F : Fin 3 → SrcFam} (hF : ∀ j, QB σ ρ (F j)) :
    QB σ ρ (fun N U A a => ∑ j, F j N U A a) := by
  refine ((hF 0).add (hF 1) |>.add (hF 2)).congr fun N _ U A _ => ?_
  funext a; rw [Fin.sum_univ_three]

/-! ## Cutoff families from a smooth compactly supported function -/

theorem exists_sup_lip {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ a, ‖φ a‖ ≤ M) ∧ ∀ a b, ‖φ a - φ b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨L, hL⟩ := (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  refine ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _,
    fun a => (hM a).trans (le_max_left _ _), fun a b => ?_⟩
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (fun x _ => hd x)
    (fun x _ => (hL x).trans (le_max_left _ _)) convex_univ (mem_univ b) (mem_univ a)

theorem cutFam_of {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ}
    (hφs : ∀ z, ρ < ‖z‖ → φ z = 0) (s : ℝ → ℂ) (hs : ∀ N : ℝ, 1 ≤ N → ‖s N‖ ≤ 1) (j : Fin 3) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ CutFam ρ M L (fun N U a => s N * (frameZ U j * φ a)) := by
  obtain ⟨M, L, hM, hL, hsup, hlip⟩ := exists_sup_lip hφ hφc
  have hc : ∀ U, ‖frameZ U j‖ ≤ 2 := fun U => norm_le_two_of_isUnitCR (isUnitCR_frameZ U) j
  refine ⟨2 * M, 2 * L, by positivity, by positivity, ⟨fun N U => ?_, fun N U z hz => ?_,
    fun N hN U a => ?_, fun N hN U a b => ?_⟩⟩
  · exact continuous_const.mul (continuous_const.mul hφ.continuous)
  · simp only [hφs z hz, mul_zero]
  · rw [norm_mul, norm_mul]
    calc ‖s N‖ * (‖frameZ U j‖ * ‖φ a‖) ≤ 1 * (2 * M) :=
          mul_le_mul (hs N hN) (mul_le_mul (hc U) (hsup a) (norm_nonneg _) (by norm_num))
            (by positivity) (by norm_num)
      _ = 2 * M := one_mul _
  · rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]
    calc ‖s N‖ * (‖frameZ U j‖ * ‖φ a - φ b‖) ≤ 1 * (2 * (L * ‖a - b‖)) :=
          mul_le_mul (hs N hN) (mul_le_mul (hc U) (hlip a b) (norm_nonneg _) (by norm_num))
            (by positivity) (by norm_num)
      _ = 2 * L * ‖a - b‖ := by ring

/-! ## Derivatives of the sources -/

/-- `ψ · (dil N κ ∗ f)`. -/
def trm (ψ : R3 → ℂ) (κ : 𝓢(R3, ℂ)) (N : ℝ) (f : R3 → ℂ) (a : R3) : ℂ :=
  ψ a * convK (dil N κ) f a

/-- The unit vector `eᵢ`. -/
abbrev ev (i : Fin 3) : R3 := EuclideanSpace.single i 1

theorem differentiable_trm {ψ : R3 → ℂ} (hψ : Differentiable ℝ ψ) (κ : 𝓢(R3, ℂ)) {N : ℝ}
    (hN : 0 < N) {f : R3 → ℂ} (hf : Integrable f) : Differentiable ℝ (trm ψ κ N f) :=
  hψ.mul (differentiable_convK_dil κ hN hf)

theorem pd_trm {ψ : R3 → ℂ} (hψ : Differentiable ℝ ψ) (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) (i : Fin 3) (a : R3) :
    (N : ℂ)⁻¹ * pd i (trm ψ κ N f) a =
      trm (fun a => (N : ℂ)⁻¹ * pd i ψ a) κ N f a + trm ψ (∂_{ev i} κ) N f a := by
  have hc := differentiable_convK_dil κ hN hf
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold trm pd
  rw [fderiv_fun_mul (hψ a) (hc a)]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_convK_dil_apply κ hN hf]
  field_simp
  ring

theorem pd_const_mul' {ψ : R3 → ℂ} (hψ : Differentiable ℝ ψ) (c : ℂ) (i : Fin 3) (a : R3) :
    pd i (fun a => c * ψ a) a = c * pd i ψ a := by
  unfold pd; rw [fderiv_const_mul (hψ a)]; rfl

theorem pd_sum {g : Fin 3 → R3 → ℂ} (hg : ∀ j, Differentiable ℝ (g j)) (i : Fin 3) (a : R3) :
    pd i (fun a => ∑ j, g j a) a = ∑ j, pd i (g j) a := by
  have h : HasFDerivAt (fun a => ∑ j, g j a) (∑ j, fderiv ℝ (g j) a) a :=
    HasFDerivAt.fun_sum fun j _ => (hg j a).hasFDerivAt
  unfold pd; rw [h.fderiv]; simp

theorem pd_add' {g h : R3 → ℂ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (i : Fin 3)
    (a : R3) : pd i (fun a => g a + h a) a = pd i g a + pd i h a := by
  unfold pd; rw [((hg a).hasFDerivAt.fun_add (hh a).hasFDerivAt).fderiv]; rfl

theorem habSrc_eq (κ : 𝓢(R3, ℂ)) (χ : R3 → ℂ) (N : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3)
    (A : Fin 3 → R3 → ℂ) :
    habSrc κ χ N U A = fun a => ∑ j, trm (fun a => frameZ U j * χ a) κ N (A j) a := by
  funext a; simp only [habSrc, trm, Finset.mul_sum]; congr 1; funext j; ring

/-- One scaled derivative of the source: two `trm` terms per component. -/
theorem pd_habSrc (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : Differentiable ℝ χ) {N : ℝ} (hN : 0 < N)
    (U : R3 ≃ₗᵢ[ℝ] R3) {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) (i : Fin 3) (a : R3) :
    (N : ℂ)⁻¹ * pd i (habSrc κ χ N U A) a =
      ∑ j, (trm (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd i χ a)) κ N (A j) a +
        trm (fun a => 1 * (frameZ U j * χ a)) (∂_{ev i} κ) N (A j) a) := by
  have hψ : ∀ j, Differentiable ℝ (fun a => frameZ U j * χ a) := fun j =>
    (differentiable_const _).mul hχ
  rw [habSrc_eq, pd_sum (fun j => differentiable_trm (hψ j) κ hN (hA j)), Finset.mul_sum]
  congr 1; funext j
  rw [pd_trm (hψ j) κ hN (hA j)]
  simp only [trm, pd_const_mul' hχ, one_mul]

/-- Two scaled derivatives of the source: four `trm` terms per component. -/
theorem pd_pd_habSrc (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {N : ℝ}
    (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3) {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j))
    (i k : Fin 3) (a : R3) :
    (N : ℂ)⁻¹ * pd k (fun a => (N : ℂ)⁻¹ * pd i (habSrc κ χ N U A) a) a =
      ∑ j, ((trm (fun a => ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * (frameZ U j * pd k (pd i χ) a)) κ N
          (A j) a +
        trm (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd i χ a)) (∂_{ev k} κ) N (A j) a) +
        (trm (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd k χ a)) (∂_{ev i} κ) N (A j) a +
        trm (fun a => 1 * (frameZ U j * χ a)) (∂_{ev k} (∂_{ev i} κ)) N (A j) a)) := by
  have hχ1 : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hpi : Differentiable ℝ (pd i χ) :=
    (contDiff_dir hχ (ev i)).differentiable (by simp)
  have e : (fun a => (N : ℂ)⁻¹ * pd i (habSrc κ χ N U A) a) = fun a =>
      ∑ j, (trm (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd i χ a)) κ N (A j) a +
        trm (fun a => 1 * (frameZ U j * χ a)) (∂_{ev i} κ) N (A j) a) :=
    funext (pd_habSrc κ hχ1 hN U hA i)
  have hψ1 : ∀ j, Differentiable ℝ (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd i χ a)) := fun j =>
    (differentiable_const _).mul ((differentiable_const _).mul hpi)
  have hψ2 : ∀ j, Differentiable ℝ (fun a => (1 : ℂ) * (frameZ U j * χ a)) := fun j =>
    (differentiable_const _).mul ((differentiable_const _).mul hχ1)
  rw [e, pd_sum (g := fun j a => trm (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd i χ a)) κ N (A j) a +
      trm (fun a => 1 * (frameZ U j * χ a)) (∂_{ev i} κ) N (A j) a)
    (fun j => (differentiable_trm (hψ1 j) κ hN (hA j)).add
    (differentiable_trm (hψ2 j) _ hN (hA j))), Finset.mul_sum]
  congr 1; funext j
  rw [pd_add' (differentiable_trm (hψ1 j) κ hN (hA j)) (differentiable_trm (hψ2 j) _ hN (hA j)),
    mul_add, pd_trm (hψ1 j) κ hN (hA j), pd_trm (hψ2 j) _ hN (hA j)]
  have h1 : pd k (fun a => (N : ℂ)⁻¹ * (frameZ U j * pd i χ a)) a =
      (N : ℂ)⁻¹ * (frameZ U j * pd k (pd i χ) a) := by
    have d1 : Differentiable ℝ (fun a => frameZ U j * pd i χ a) := (differentiable_const _).mul hpi
    rw [pd_const_mul' d1, pd_const_mul' hpi]
  have h2 : pd k (fun a => (1 : ℂ) * (frameZ U j * χ a)) a = 1 * (frameZ U j * pd k χ a) := by
    have d2 : Differentiable ℝ (fun a => frameZ U j * χ a) := (differentiable_const _).mul hχ1
    rw [pd_const_mul' d2, pd_const_mul' hχ1]
  simp only [trm, h1, h2]
  ring

/-! ## The phase -/

theorem const_mul_cauchyPhase (ζ0 : Fin 3 → ℂ) (c : ℂ) (g : R3 → ℂ) (x : R3) :
    c * cauchyPhase ζ0 g x = cauchyPhase ζ0 (fun z => c * g z) x := by
  simp only [cauchyPhase, mul_div_assoc, integral_const_mul]; ring

theorem vanish_of_tsupport {φ : R3 → ℂ} {ρ : ℝ} (h : tsupport φ ⊆ Metric.closedBall 0 ρ) :
    ∀ z, ρ < ‖z‖ → φ z = 0 := fun z hz =>
  image_eq_zero_of_notMem_tsupport fun hm => by
    have := h hm; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith

theorem qb_of {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {ρ : ℝ}
    (hφs : tsupport φ ⊆ Metric.closedBall 0 ρ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (s : ℝ → ℂ) (hs : ∀ N : ℝ, 1 ≤ N → ‖s N‖ ≤ 1) (κ : 𝓢(R3, ℂ)) (j : Fin 3) :
    QB σ ρ (fun N U A a => s N * (frameZ U j * φ a) * convK (dil N κ) (A j) a) := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.intro' (isCompact_closedBall 0 ρ) Metric.isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hφs hm)
  obtain ⟨M, L, hM, hL, hcut⟩ :=
    cutFam_of (hφ.of_le (by simp)) hc (vanish_of_tsupport hφs) s hs j
  exact qb_term hσ0 hσ1 hM hL hcut κ j

theorem tsupport_pd_sub {φ : R3 → ℂ} {ρ : ℝ} (h : tsupport φ ⊆ Metric.closedBall 0 ρ)
    (i : Fin 3) : tsupport (pd i φ) ⊆ Metric.closedBall 0 ρ :=
  (tsupport_pd_subset φ i).trans h

theorem contDiff_pd' {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i φ) := contDiff_dir hφ (ev i)

theorem norm_inv_le_one {N : ℝ} (hN : 1 ≤ N) : ‖(N : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact inv_le_one_of_one_le₀ hN

/-- **Bernstein bounds for the Haberman phase** (Lemma U1(ii), the `φ` part of `Z0^∞`):
`‖φ‖_∞`, `N⁻¹‖∂ᵢφ‖_∞`, `N⁻²‖∂ₖ∂ᵢφ‖_∞ ≤ C (Σⱼ ∫|Aⱼ|³ + slobD σ Aⱼ)^{1/3}`, with `C` independent
of `N ≥ 1`, of the frame `U` and of `A`. -/
theorem habPhase_bernstein (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {ρ : ℝ}
    (hχs : tsupport χ ⊆ Metric.closedBall 0 ρ) {σ : ℝ} (hσ : 1 / 3 < σ) (hσ1 : σ < 1)
    (i k : Fin 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℝ, 1 ≤ N → ∀ U A, AdmA A → ∀ x : R3,
      ‖habPhase κ χ N U A x‖ₑ ≤ C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) ∧
      ‖(N : ℂ)⁻¹ * pd i (habPhase κ χ N U A) x‖ₑ ≤ C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) ∧
      ‖(N : ℂ)⁻¹ * (N : ℂ)⁻¹ * pd k (pd i (habPhase κ χ N U A)) x‖ₑ ≤
        C * (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ)) := by
  have hσ0 : 0 < σ := by linarith
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro' (isCompact_closedBall 0 ρ) Metric.isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hχs hm)
  have h1 : ∀ N : ℝ, 1 ≤ N → ‖(1 : ℂ)‖ ≤ 1 := fun _ _ => by simp
  have hinv : ∀ N : ℝ, 1 ≤ N → ‖(N : ℂ)⁻¹‖ ≤ 1 := fun _ hN => norm_inv_le_one hN
  have hinv2 : ∀ N : ℝ, 1 ≤ N → ‖(N : ℂ)⁻¹ * (N : ℂ)⁻¹‖ ≤ 1 := fun _ hN => by
    rw [norm_mul]; exact mul_le_one₀ (norm_inv_le_one hN) (norm_nonneg _) (norm_inv_le_one hN)
  have hpi := contDiff_pd' hχ i
  have hpk := contDiff_pd' hχ k
  have hpki := contDiff_pd' hpi k
  have si := tsupport_pd_sub hχs i
  have sk := tsupport_pd_sub hχs k
  have ski := tsupport_pd_sub si k
  -- the three source families
  have Q0 : QB σ ρ (fun N U A => habSrc κ χ N U A) :=
    (QB.sum3 fun j => qb_of hχ hχs hσ0 hσ1 (fun _ => 1) h1 κ j).congr
      fun N _ U A _ => by
        rw [habSrc_eq]; funext a; congr 1; funext j; simp only [trm, one_mul]
  have Q1 : QB σ ρ (fun N U A a => (N : ℂ)⁻¹ * pd i (habSrc κ χ N U A) a) :=
    (QB.sum3 fun j => (qb_of hpi si hσ0 hσ1 (fun N => (N : ℂ)⁻¹) hinv κ j).add
      (qb_of hχ hχs hσ0 hσ1 (fun _ => 1) h1 (∂_{ev i} κ) j)).congr
      fun N hN U A hA => by
        funext a
        rw [pd_habSrc κ (hχ.differentiable (by simp)) (by linarith) U hA.1 i a]
        rfl
  have Q2 : QB σ ρ (fun N U A a =>
      (N : ℂ)⁻¹ * pd k (fun a => (N : ℂ)⁻¹ * pd i (habSrc κ χ N U A) a) a) :=
    (QB.sum3 fun j =>
      ((qb_of hpki ski hσ0 hσ1 (fun N => (N : ℂ)⁻¹ * (N : ℂ)⁻¹) hinv2 κ j).add
        (qb_of hpi si hσ0 hσ1 (fun N => (N : ℂ)⁻¹) hinv (∂_{ev k} κ) j)).add
      ((qb_of hpk sk hσ0 hσ1 (fun N => (N : ℂ)⁻¹) hinv (∂_{ev i} κ) j).add
        (qb_of hχ hχs hσ0 hσ1 (fun _ => 1) h1 (∂_{ev k} (∂_{ev i} κ)) j))).congr
      fun N hN U A hA => by
        funext a
        rw [pd_pd_habSrc κ hχ (by linarith) U hA.1 i k a]
        rfl
  obtain ⟨C0, hC0, b0⟩ := enorm_cauchyPhase_le_of_qb hσ Q0
  obtain ⟨C1, hC1, b1⟩ := enorm_cauchyPhase_le_of_qb hσ Q1
  obtain ⟨C2, hC2, b2⟩ := enorm_cauchyPhase_le_of_qb hσ Q2
  refine ⟨C0 + C1 + C2, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hC0, hC1⟩, hC2⟩,
    fun N hN U A hA x => ?_⟩
  have hN0 : 0 < N := by linarith
  have hζ := isUnitCR_frameZ U
  have hsrc := contDiff_habSrc κ hχ hN0 U hA.1
  have hsrcc := hasCompactSupport_habSrc κ hχc N U A
  set S := (∑ j, Qf σ (A j)) ^ (1 / (3 : ℝ))
  have le0 : C0 * S ≤ (C0 + C1 + C2) * S := mul_le_mul' (le_self_add.trans le_self_add) le_rfl
  have le1 : C1 * S ≤ (C0 + C1 + C2) * S :=
    mul_le_mul' ((le_add_self).trans le_self_add) le_rfl
  have le2 : C2 * S ≤ (C0 + C1 + C2) * S := mul_le_mul' le_add_self le_rfl
  have e1 : pd i (habPhase κ χ N U A) = cauchyPhase (frameZ U) (pd i (habSrc κ χ N U A)) :=
    pd_cauchyPhase hζ hsrc hsrcc i
  have hsrci : ContDiff ℝ (⊤ : ℕ∞) (pd i (habSrc κ χ N U A)) := contDiff_pd' hsrc i
  have hsrcic : HasCompactSupport (pd i (habSrc κ χ N U A)) := hsrcc.fderiv_apply (𝕜 := ℝ) _
  refine ⟨(b0 N hN U A hA _ hζ x).trans le0, ?_, ?_⟩
  · rw [e1, const_mul_cauchyPhase]
    exact (b1 N hN U A hA _ hζ x).trans le1
  · have e2 : pd k (pd i (habPhase κ χ N U A)) =
        cauchyPhase (frameZ U) (pd k (pd i (habSrc κ χ N U A))) := by
      rw [e1]; exact pd_cauchyPhase hζ hsrci hsrcic k
    have e3 : (fun a => (N : ℂ)⁻¹ * pd k (fun a => (N : ℂ)⁻¹ * pd i (habSrc κ χ N U A) a) a) =
        fun a => (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ * pd k (pd i (habSrc κ χ N U A)) a) := by
      funext a; rw [pd_const_mul' (hsrci.differentiable (by simp))]
    rw [e2, mul_assoc, const_mul_cauchyPhase, const_mul_cauchyPhase, ← e3]
    exact (b2 N hN U A hA _ hζ x).trans le2

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
