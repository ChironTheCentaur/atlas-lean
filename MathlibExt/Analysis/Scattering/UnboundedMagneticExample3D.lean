/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D

/-!
# Theorem A is not vacuous (step D3)

`habMag_thmA_example`: for every `ε₀, M > 0`, `s, t ∈ (0, 1)` and `δ > 0` there are potentials
`P₁ = 0` and `P₂ = exPot λ` (`A = (0, 0, λφ)`, `q = λφ`, `λ > 0` small) in Haberman's class
`HabMagClass ε₀ s t M` with data error `MagDataErrLe P₁ P₂ δ`, whose curls differ
(`curlHm1Sq (A₁ − A₂) ≠ 0`) and whose `q` differ (`qHm1Sq (q₁ − q₂) ≠ 0`). So the hypotheses of
`UnboundedMagStabThmA` hold for pairs that its conclusion separates.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Fourier transforms near `0` -/

theorem continuous_innerl3 : Continuous (fun p : R3 × R3 => (innerₗ R3) p.1 p.2) :=
  (continuous_inner (𝕜 := ℝ) (E := R3) : _)

theorem continuous_fourier_of_integrable {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_innerl3 hf

theorem fourier_at_zero (f : R3 → ℂ) : 𝓕 f 0 = ∫ x, f x := by simp [Real.fourier_eq]

theorem fourier_zero_fun (k : R3) : 𝓕 (fun _ : R3 => (0 : ℂ)) k = 0 := by simp [Real.fourier_eq]

/-- If `∫ f ≠ 0`, then `|𝓕 f| ≥ c > 0` on a ball around `0`. -/
theorem exists_ball_fourier_ge {f : R3 → ℂ} (hf : Integrable f) (h0 : ∫ x, f x ≠ 0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ k ∈ ball (0 : R3) r, c ≤ ‖𝓕 f k‖ := by
  have hF0 : 0 < ‖𝓕 f 0‖ := by rw [fourier_at_zero]; exact norm_pos_iff.2 h0
  have hlt : ‖𝓕 f 0‖ / 2 < ‖𝓕 f 0‖ := by linarith
  have hev : ∀ᶠ k in 𝓝 (0 : R3), ‖𝓕 f 0‖ / 2 < ‖𝓕 f k‖ :=
    continuousAt_const.eventually_lt (continuous_fourier_of_integrable hf).norm.continuousAt hlt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨r, ‖𝓕 f 0‖ / 2, hr, by positivity, fun k hk => (hball k hk).le⟩

theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem enorm_sq_eq' (k : R3) : ‖k‖ₑ ^ 2 = ENNReal.ofReal (‖k‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### The curl is not zero -/

/-- **A field `(0, 0, h)` with `∫ h ≠ 0` has nonzero `Ḣ⁻¹` curl norm.** -/
theorem curlHm1Sq_ne_zero {H : Fin 3 → R3 → ℝ} (h0 : ∀ x, H 0 x = 0) (h1 : ∀ x, H 1 x = 0)
    (hi : Integrable (fun x => (H 2 x : ℂ))) (hne : ∫ x, (H 2 x : ℂ) ≠ 0) : curlHm1Sq H ≠ 0 := by
  obtain ⟨r, c, hr, hc, hb⟩ := exists_ball_fourier_ge hi hne
  set S : Set R3 := ball 0 r ∩ {k | r / 2 < |k 1|}
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.abs))
  have hSne : S.Nonempty := by
    refine ⟨EuclideanSpace.single 1 (3 * r / 4), ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]; linarith
    · change r / 2 < |(EuclideanSpace.single (1 : Fin 3) (3 * r / 4)) 1|
      simp only [EuclideanSpace.single, PiLp.single_apply, if_pos]
      rw [abs_of_pos (by positivity)]; linarith
  have hz0 : ∀ k, 𝓕 (fun x => (H 0 x : ℂ)) k = 0 := fun k => by
    simp only [h0, Complex.ofReal_zero]; exact fourier_zero_fun k
  have hz1 : ∀ k, 𝓕 (fun x => (H 1 x : ℂ)) k = 0 := fun k => by
    simp only [h1, Complex.ofReal_zero]; exact fourier_zero_fun k
  have hpt : ∀ k, S.indicator (fun _ => ENNReal.ofReal (c ^ 2 / 4)) k ≤
      (‖(k 1 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k - (k 2 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k‖ₑ ^ 2 +
        ‖(k 2 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k - (k 0 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k‖ₑ ^ 2 +
        ‖(k 0 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k - (k 1 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k‖ₑ ^ 2) /
      ‖k‖ₑ ^ 2 := fun k => by
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk]
      obtain ⟨hkb, hk1⟩ := hk
      have hkr : ‖k‖ < r := mem_ball_zero_iff.1 hkb
      have hF := hb k hkb
      have hk1' : r / 2 < |k 1| := hk1
      have hkpos : 0 < ‖k‖ := by
        have : |k 1| ≤ ‖k‖ := by
          have := PiLp.norm_apply_le k 1
          rwa [Real.norm_eq_abs] at this
        linarith [abs_nonneg (k 1), show 0 < r / 2 by positivity]
      rw [hz0 k, hz1 k]
      simp only [mul_zero, sub_zero, zero_sub, sub_self, enorm_neg]
      set Fk := 𝓕 (fun x => (H 2 x : ℂ)) k
      have hk0 : ‖k‖ₑ ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using hkpos.ne')
      have hkt : ‖k‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top eNorm_ne_top
      refine le_trans ?_ (ENNReal.div_le_div_right (le_self_add.trans le_self_add) _)
      rw [ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt), enorm_sq_eq', enorm_sq_eq,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have e1 : c ^ 2 / 4 * ‖k‖ ^ 2 ≤ c ^ 2 * (r / 2) ^ 2 := by
        have : ‖k‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hkr.le 2
        nlinarith [sq_nonneg c]
      have e2 : (r / 2) ^ 2 ≤ (k 1) ^ 2 := by
        rw [← sq_abs (k 1)]; exact pow_le_pow_left₀ (by positivity) hk1'.le 2
      have e3 : c ^ 2 ≤ ‖Fk‖ ^ 2 := pow_le_pow_left₀ hc.le hF 2
      nlinarith [sq_nonneg (k 1), sq_nonneg c, mul_le_mul e3 e2 (by positivity) (by positivity)]
    · rw [indicator_of_notMem hk]; exact bot_le
  intro hzero
  have hle := lintegral_mono (μ := volume) hpt
  rw [lintegral_indicator_const hSo.measurableSet] at hle
  unfold curlHm1Sq at hzero
  rw [hzero] at hle
  have hpos : 0 < ENNReal.ofReal (c ^ 2 / 4) * volume S :=
    ENNReal.mul_pos (by simp; positivity) (hSo.measure_ne_zero volume hSne)
  exact absurd (le_zero_iff.1 hle) hpos.ne'

/-! ### `q` is not zero -/

/-- **A `q = g₀` with `∫ g₀ ≠ 0` has nonzero `H⁻¹` norm.** -/
theorem qHm1Sq_ne_zero {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : ∀ j x, g j x = 0)
    (hi : Integrable g0) (hne : ∫ x, g0 x ≠ 0) : qHm1Sq g0 g ≠ 0 := by
  obtain ⟨r, c, hr, hc, hb⟩ := exists_ball_fourier_ge hi hne
  set D : ℝ := 1 + 4 * Real.pi ^ 2 * r ^ 2
  have hD : 0 < D := by positivity
  have hgz : ∀ j k, 𝓕 (g j) k = 0 := fun j k => by
    rw [show g j = fun _ => 0 from funext (hg j)]; exact fourier_zero_fun k
  have hpt : ∀ k, (ball (0 : R3) r).indicator (fun _ => ENNReal.ofReal (c ^ 2 / D)) k ≤
      ‖𝓕 g0 k + ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k‖ₑ ^ 2 /
        ENNReal.ofReal (1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2) := fun k => by
    by_cases hk : k ∈ ball (0 : R3) r
    · rw [indicator_of_mem hk]
      simp only [hgz, mul_zero, Finset.sum_const_zero, add_zero]
      have hF := hb k hk
      have hkr : ‖k‖ < r := mem_ball_zero_iff.1 hk
      have hE : 0 < 1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2 := by positivity
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hE)) (Or.inl ENNReal.ofReal_ne_top),
        enorm_sq_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : 1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2 ≤ D := by
        have : ‖k‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hkr.le 2
        have : 0 ≤ Real.pi ^ 2 := by positivity
        simp only [D]; nlinarith
      have e3 : c ^ 2 ≤ ‖𝓕 g0 k‖ ^ 2 := pow_le_pow_left₀ hc.le hF 2
      calc c ^ 2 / D * (1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2) ≤ c ^ 2 / D * D :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = c ^ 2 := by field_simp
        _ ≤ _ := e3
    · rw [indicator_of_notMem hk]; exact bot_le
  intro hzero
  have hle := lintegral_mono (μ := volume) hpt
  rw [lintegral_indicator_const measurableSet_ball] at hle
  unfold qHm1Sq at hzero
  rw [hzero] at hle
  have hpos : 0 < ENNReal.ofReal (c ^ 2 / D) * volume (ball (0 : R3) r) :=
    ENNReal.mul_pos (by simp; positivity) (measure_ball_pos volume _ hr).ne'
  exact absurd (le_zero_iff.1 hle) hpos.ne'

/-! ### The example -/

theorem integrable_exBump : Integrable (fun x : R3 => exBump x) :=
  exBump.continuous.integrable_of_hasCompactSupport exBump.hasCompactSupport

theorem integral_exBump_pos : 0 < ∫ x : R3, exBump x := exBump.integral_pos

/-- **Theorem A is not vacuous.** For all `ε₀, M > 0`, `s, t ∈ (0, 1)` and `δ > 0` there are two
potentials in Haberman's class with data error `δ` whose curls and whose `q` differ. -/
theorem habMag_thmA_example {ε₀ s t M δ : ℝ} (hε : 0 < ε₀) (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ ∧ HabMagClass ε₀ s t M P₂ ∧
      MagDataErrLe P₁ P₂ δ ∧ curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ≠ 0 ∧
      qHm1Sq (fun x => P₁.g0 x - P₂.g0 x) (fun j x => P₁.g j x - P₂.g j x) ≠ 0 := by
  obtain ⟨lam₀, hl0, hcl⟩ := exists_habMagClass_exPot hε hs0 hs1 ht0 ht1 hM
  obtain ⟨KP, hKP, hPo⟩ := exists_poincare_sq
  have hK : 0 < errK KP := by unfold errK; positivity
  set lam := min lam₀ (min 1 (min (1 / (4 * (1 + 7 * KP))) (δ / errK KP)))
  have hlam : 0 < lam := lt_min hl0 (lt_min one_pos (lt_min (by positivity) (by positivity)))
  have hle1 : lam ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hle2 : lam ≤ 1 / (4 * (1 + 7 * KP)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle3 : lam ≤ δ / errK KP :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsm : lam * (1 + 7 * KP) ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hle2; linarith
  have hδ' : lam * errK KP ≤ δ := by rwa [le_div_iff₀ hK] at hle3
  refine ⟨magPotZero, exPot lam, habMagClass_zero ε₀ s t M, hcl lam hlam.le (min_le_left _ _),
    magDataErrLe_zero_of_small hlam.le hle1 (isSmallPot_exPot hlam.le) hKP hPo hsm hδ', ?_, ?_⟩
  · have hb := integral_exBump_pos
    refine curlHm1Sq_ne_zero (fun x => ?_) (fun x => ?_) ?_ ?_
    · simp [magPotZero, exPot_A_ne (show (0 : Fin 3) ≠ 2 by decide)]
    · simp [magPotZero, exPot_A_ne (show (1 : Fin 3) ≠ 2 by decide)]
    · simp only [magPotZero, exPot_A_two, zero_sub, Complex.ofReal_neg, Complex.ofReal_mul]
      exact ((integrable_exBump.ofReal (𝕜 := ℂ)).const_mul (lam : ℂ)).neg
    · simp only [magPotZero, exPot_A_two, zero_sub]
      rw [integral_complex_ofReal, integral_neg, integral_const_mul]
      exact_mod_cast (neg_ne_zero.2 (mul_pos hlam hb).ne')
  · have hb := integral_exBump_pos
    refine qHm1Sq_ne_zero (fun j x => by simp [magPotZero, exPot]) ?_ ?_
    · simp only [magPotZero, exPot, exPhi, zero_sub]
      exact ((integrable_exBump.ofReal (𝕜 := ℂ)).const_mul (lam : ℂ)).neg
    · simp only [magPotZero, exPot, exPhi, zero_sub]
      rw [integral_neg, integral_const_mul, integral_complex_ofReal]
      exact neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast hlam.ne') (by exact_mod_cast hb.ne'))

end MathlibExt.Analysis.Scattering.UnboundedMagneticExample3D
