/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-!
# Unbounded magnetic stability, MS4-uniform Q1: the `A_j A_k` term on every frame

Route (b) of `ms4/uniform/Q1_A2_ROUTE.md`: no Sobolev embedding. Dyadic pieces of `A` are in `L⁴`
by interpolating `L³` (with decay `λ^{-s}`) against `L^∞` (Hölder, cost `λ`), summable for `s > 1/3`;
then `G = A_j A_k ∈ L²`, and the pieces of `G` are paired on every frame by the `L³` band bound
(low pieces) and the divergence form (high pieces).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open Real Filter Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Pointwise Hölder for a convolution: `|∫ k(y) A(x - y) dy| ≤ ‖k‖_p ‖A‖_q`. -/
theorem enorm_conv_le_holder {p q : ℝ} (hpq : p.HolderConjugate q) {k A : R3 → ℂ}
    (hk : AEStronglyMeasurable k volume) (hA : AEStronglyMeasurable A volume) (x : R3) :
    ‖∫ y, k y * A (x - y)‖ₑ ≤
      eLpNorm k (ENNReal.ofReal p) volume * eLpNorm A (ENNReal.ofReal q) volume := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hAx : AEStronglyMeasurable (fun y => A (x - y)) volume :=
    hA.comp_measurePreserving ((volume : Measure R3).measurePreserving_sub_left x)
  have hshift : ∫⁻ y, ‖A (x - y)‖ₑ ^ q = ∫⁻ y, ‖A y‖ₑ ^ q :=
    lintegral_sub_left_eq_self (fun y => ‖A y‖ₑ ^ q) x
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hk,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hA,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le, ← hshift]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [eNorm_mul]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hk.eNorm hAx.eNorm

/-- The `L^p` norm of the dilate `k_λ = λ³ k(λ ·)` is `λ^{3 - 3/p} ‖k‖_p`. -/
theorem eLpNorm_kerDil {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {k : R3 → ℂ}
    (hk : Continuous k) :
    eLpNorm (kerDil lam k) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (lam ^ (3 - 3 / p)) * eLpNorm k (ENNReal.ofReal p) volume := by
  have hkd : Continuous (kerDil lam k) :=
    continuous_const.mul (hk.comp (continuous_const_smul _))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
      hkd.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
      hk.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have h1 : ∀ y, ‖kerDil lam k y‖ₑ ^ p = ENNReal.ofReal (lam ^ (3 * p)) * ‖k (lam • y)‖ₑ ^ p := by
    intro y
    simp only [kerDil, eNorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hlam.le]
    norm_num
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_smul_pos hlam (fun z => ‖k z‖ₑ ^ p), ← mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / p)]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul hlam.le,
    ← Real.rpow_add hlam, ← Real.rpow_mul hlam.le]
  congr 2
  field_simp
  ring

/-- Interpolation: if `‖f‖ ≤ M` everywhere and `0 < p ≤ r`, then
`‖f‖_r ≤ ‖f‖_p^{p/r} M^{1 - p/r}`. -/
theorem eLpNorm_le_interp {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) {M : ℝ≥0∞} (hM : ∀ x, ‖f x‖ₑ ≤ M) :
    eLpNorm f (ENNReal.ofReal r) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume ^ (p / r) * M ^ (1 - p / r) := by
  have hr : 0 < r := hp.trans_le hpr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hr.le]
  have hpt : ∀ x, ‖f x‖ₑ ^ r ≤ M ^ (r - p) * ‖f x‖ₑ ^ p := by
    intro x
    rw [show r = (r - p) + p by ring, ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp.le]
    rw [show r - p + p - p = r - p by ring]
    gcongr
    exact hM x
  calc (∫⁻ x, ‖f x‖ₑ ^ r) ^ (1 / r) ≤ (M ^ (r - p) * ∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / r) := by
        gcongr
        exact (lintegral_mono hpt).trans_eq
          (lintegral_const_mul'' _ (hf.eNorm.pow_const _))
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_comm,
          ← ENNReal.rpow_mul]
        congr 2
        · field_simp
        · field_simp

theorem ofReal_three_halves : ENNReal.ofReal (3 / 2) = 3 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

/-- `L^∞` Bernstein by Hölder: `|mcut m N A (x)| ≤ N ‖𝓕⁻ m‖_{3/2} ‖A‖₃`. -/
theorem enorm_mcut_le {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A)
    (x : R3) :
    ‖mcut m N A x‖ₑ ≤ ENNReal.ofReal N * eLpNorm (𝓕⁻ (m : R3 → ℂ)) (3 / 2) volume *
      eLpNorm A 3 volume := by
  have hk : Continuous (𝓕⁻ (m : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ m : 𝓢(R3, ℂ)).continuous
  rw [mcut, fourierInv_mul_fourier_eq_conv hN m.integrable hA]
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := enorm_conv_le_holder hpq (k := kerDil N (𝓕⁻ (m : R3 → ℂ)))
    (continuous_const.mul (hk.comp (continuous_const_smul N))).aestronglyMeasurable
    hA.aestronglyMeasurable x
  rw [eLpNorm_kerDil (by norm_num) hN hk, ofReal_three_halves,
    show ENNReal.ofReal 3 = 3 by simp] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- `L⁴` by interpolation: `‖mcut m N A‖₄ ≤ ‖mcut m N A‖₃^{3/4} (N ‖𝓕⁻m‖_{3/2} ‖A‖₃)^{1/4}`. -/
theorem eLpNorm_mcut_four_le {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ}
    (hA : Integrable A) :
    eLpNorm (mcut m N A) 4 volume ≤ eLpNorm (mcut m N A) 3 volume ^ (3 / 4 : ℝ) *
      (ENNReal.ofReal N * eLpNorm (𝓕⁻ (m : R3 → ℂ)) (3 / 2) volume *
        eLpNorm A 3 volume) ^ (1 / 4 : ℝ) := by
  have h := eLpNorm_le_interp (p := 3) (r := 4) (by norm_num) (by norm_num)
    (integrable_mcut hN m hA).aestronglyMeasurable (enorm_mcut_le hN m hA)
  rw [show ENNReal.ofReal 3 = 3 by simp, show ENNReal.ofReal 4 = 4 by simp] at h
  refine h.trans (le_of_eq ?_)
  norm_num

theorem mcut_dBump (N : ℝ) (A : R3 → ℂ) : mcut dBump N A = lpPiece N A := rfl

theorem mcut_lpBump (N : ℝ) (A : R3 → ℂ) : mcut lpBump N A = lpLow N A := rfl

theorem pieceH_eq (A : R3 → ℂ) (k : ℕ) : 𝓕⁻ (pieceH A k) = lpPiece ((2 : ℝ) ^ (k + 1)) A := rfl

theorem lowH_eq (A : R3 → ℂ) : 𝓕⁻ (lowH A) = lpLow 1 A := rfl

/-- `x^{3/4} y^{1/4} ≤ x + y`. -/
theorem rpow_mul_rpow_le_add (x y : ℝ≥0∞) :
    x ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) ≤ x + y := by
  calc x ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) ≤ (x + y) ^ (3 / 4 : ℝ) * (x + y) ^ (1 / 4 : ℝ) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = x + y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num

/-- **Piece in `L⁴`**: `‖P_N A‖₄ ≤ K N^{1/4 - 3s/4} (‖A‖₃ + D_s(A)^{1/3})`. -/
theorem eLpNorm_lpPiece_four_le {s : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {N : ℝ}, 0 < N → ∀ {A : R3 → ℂ}, Integrable A →
      eLpNorm (lpPiece N A) 4 volume ≤
        K * ENNReal.ofReal (N ^ (1 / 4 - 3 * s / 4)) *
          (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) := by
  set W := kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  set L := eLpNorm (𝓕⁻ (dBump : R3 → ℂ)) (3 / 2) volume
  have hW : W ≠ ⊤ := by
    have : kerW s (𝓕⁻ (dBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  have hL : L ≠ ⊤ := by
    simp only [L]; rw [← SchwartzMap.fourierInv_coe]
    exact ((𝓕⁻ dBump : 𝓢(R3, ℂ)).memLp (3 / 2)).eLpNorm_ne_top
  refine ⟨W ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hL), ?_⟩
  intro N hN A hA
  set S3 := eLpNorm A 3 volume
  set D := slobD s A ^ (1 / 3 : ℝ)
  have h4 := eLpNorm_mcut_four_le hN dBump hA
  rw [mcut_dBump] at h4
  have h3 := eLpNorm_lpPiece_le hs0 hs1 hN hA
  calc eLpNorm (lpPiece N A) 4 volume
      ≤ (W * ENNReal.ofReal (N ^ (-s)) * D) ^ (3 / 4 : ℝ) *
          (ENNReal.ofReal N * L * S3) ^ (1 / 4 : ℝ) := by
        refine h4.trans ?_; gcongr
    _ = W ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) *
          (ENNReal.ofReal (N ^ (-s)) ^ (3 / 4 : ℝ) * ENNReal.ofReal N ^ (1 / 4 : ℝ)) *
          (D ^ (3 / 4 : ℝ) * S3 ^ (1 / 4 : ℝ)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3 / 4),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 4)]
        ring
    _ ≤ W ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * ENNReal.ofReal (N ^ (1 / 4 - 3 * s / 4)) *
          (S3 + D) := by
        gcongr
        · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hN.le (by norm_num), ← ENNReal.ofReal_mul
              (by positivity), ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
          exact le_of_eq (by congr 2; ring)
        · rw [add_comm]; exact rpow_mul_rpow_le_add D S3

/-- The low part in `L⁴`: `‖A_{≤1}‖₄ ≤ K ‖A‖₃`. -/
theorem eLpNorm_lpLow_one_four_le :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {A : R3 → ℂ}, Integrable A →
      eLpNorm (lpLow 1 A) 4 volume ≤ K * eLpNorm A 3 volume := by
  set c := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ
  set L := eLpNorm (𝓕⁻ (lpBump : R3 → ℂ)) (3 / 2) volume
  have hc : c ≠ ⊤ := lintegral_fourierInv_lpBump_lt_top.ne
  have hL : L ≠ ⊤ := by
    simp only [L]; rw [← SchwartzMap.fourierInv_coe]
    exact ((𝓕⁻ lpBump : 𝓢(R3, ℂ)).memLp (3 / 2)).eLpNorm_ne_top
  refine ⟨c ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hL), ?_⟩
  intro A hA
  have h4 := eLpNorm_mcut_four_le one_pos lpBump hA
  rw [mcut_lpBump, ENNReal.ofReal_one, one_mul] at h4
  calc _ ≤ (c * eLpNorm A 3 volume) ^ (3 / 4 : ℝ) * (L * eLpNorm A 3 volume) ^ (1 / 4 : ℝ) :=
        h4.trans (by gcongr; exact eLpNorm_lpLow_le one_pos hA)
    _ = c ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) *
          (eLpNorm A 3 volume ^ (3 / 4 : ℝ) * eLpNorm A 3 volume ^ (1 / 4 : ℝ)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3 / 4),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 4)]
        ring
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num

/-- **Step 1 of route (b)**: for `1/3 < s ≤ 1`, `‖A‖₄ ≤ C (‖A‖₃ + D_s(A)^{1/3})`. No Sobolev
embedding: dyadic pieces, `L³`–`L^∞` interpolation, and Fatou along an a.e. subsequence. -/
theorem eLpNorm_four_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {A : R3 → ℂ}, Integrable A → slobD s A ≠ ⊤ →
      eLpNorm A 4 volume ≤ C * (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) := by
  obtain ⟨K0, hK0, h0⟩ := eLpNorm_lpLow_one_four_le
  obtain ⟨K, hK, hP⟩ := eLpNorm_lpPiece_four_le (s := s) (by linarith) hs1
  set β : ℝ := 1 / 4 - 3 * s / 4
  have hβ : β < 0 := by simp only [β]; linarith
  set ρ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ β)
  have hρ : ρ < 1 := by
    simp only [ρ]; rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  have hG : ρ * (1 - ρ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (hρ.trans ENNReal.one_lt_top).ne
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne')
  refine ⟨K0 + K * (ρ * (1 - ρ)⁻¹), ENNReal.add_ne_top.2 ⟨hK0, ENNReal.mul_ne_top hK hG⟩, ?_⟩
  intro A hA hD
  set S := eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)
  have hterm : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ β) = ρ ^ (k + 1) := by
    intro k
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ β),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
      mul_comm]
  have hbound : ∀ n : ℕ, eLpNorm (lpLow ((2 : ℝ) ^ n) A) 4 volume ≤
      (K0 + K * (ρ * (1 - ρ)⁻¹)) * S := by
    intro n
    rw [lpLow_eq_pieces A hA n, lowH_eq]
    have hm : ∀ k ∈ Finset.range n, AEStronglyMeasurable (𝓕⁻ (pieceH A k)) volume :=
      fun k _ => by rw [pieceH_eq]; exact (integrable_lpPiece (by positivity) hA).1
    calc eLpNorm (lpLow 1 A + ∑ k ∈ Finset.range n, 𝓕⁻ (pieceH A k)) 4 volume
        ≤ eLpNorm (lpLow 1 A) 4 volume +
            ∑ k ∈ Finset.range n, eLpNorm (𝓕⁻ (pieceH A k)) 4 volume :=
          (eLpNorm_add_le (by norm_num)).trans
            (add_le_add le_rfl (eLpNorm_sum_le (by norm_num)))
      _ ≤ K0 * S + ∑ k ∈ Finset.range n, K * ρ ^ (k + 1) * S := by
          refine add_le_add ((h0 hA).trans (by gcongr; exact le_self_add))
            (Finset.sum_le_sum fun k _ => ?_)
          rw [pieceH_eq, ← hterm k]; exact hP (by positivity) hA
      _ ≤ K0 * S + K * (ρ * (1 - ρ)⁻¹) * S := by
          gcongr
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          gcongr
          rw [← ENNReal.tsum_geometric_add_one]
          exact Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable
      _ = _ := by ring
  -- `A_{≤2^n} → A` in `L³`, hence a.e. along a subsequence
  set Wb := kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWb : Wb ≠ ⊤ := by
    have : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  have hlim : Tendsto (fun n : ℕ => eLpNorm (lpLow ((2 : ℝ) ^ n) A - A) 3 volume) atTop (𝓝 0) := by
    have hup : ∀ n : ℕ, eLpNorm (lpLow ((2 : ℝ) ^ n) A - A) 3 volume ≤
        Wb * slobD s A ^ (1 / 3 : ℝ) * ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ n) := by
      intro n
      rw [eLpNorm_sub_comm]
      refine (eLpNorm_sub_lpLow_le (by linarith) hs1 (by positivity) hA).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ)]
      ring
    have h0' : Tendsto (fun n : ℕ => Wb * slobD s A ^ (1 / 3 : ℝ) *
        ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
      simpa using ENNReal.Tendsto.const_mul this (Or.inr (ENNReal.mul_ne_top hWb
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0'
      (fun n => zero_le) hup
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall fun i => hbound (ns i))
    (fun i => (continuous_lpLow (by positivity) hA).aestronglyMeasurable) hA.1 hns

/-- Young, `‖k ∗ A‖₂ ≤ ‖k‖₁ ‖A‖₂` (the `p = 2` copy of `eLpNorm_conv_le_young`). -/
theorem eLpNorm_conv_le_young_two {k A : R3 → ℂ} (hk : Integrable k)
    (hA : AEStronglyMeasurable A volume) :
    eLpNorm (fun x => ∫ y, k y * A (x - y)) 2 volume ≤
      (∫⁻ y, ‖k y‖ₑ) * eLpNorm A 2 volume := by
  set N := ∫⁻ y, ‖k y‖ₑ
  have hN : N ≠ ⊤ := hk.2.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (aestronglyMeasurable_conv hk.aestronglyMeasurable hA),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hA]
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hAx : ∀ x, AEMeasurable (fun y => A (x - y)) volume := fun x =>
    (hA.comp_measurePreserving ((volume : Measure R3).measurePreserving_sub_left x)).aemeasurable
  have hpt : ∀ x, ‖∫ y, k y * A (x - y)‖ₑ ^ (2 : ℝ) ≤
      N ^ (1 : ℝ) * ∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (2 : ℝ) := by
    intro x
    have h1 : ‖∫ y, k y * A (x - y)‖ₑ ≤ ∫⁻ y, ‖k y‖ₑ ^ (1 / 2 : ℝ) *
        (‖k y‖ₑ ^ (1 / 2 : ℝ) * ‖A (x - y)‖ₑ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      congr 1; funext y
      rw [eNorm_mul, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
      (⟨by norm_num, by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
      (f := fun y => ‖k y‖ₑ ^ (1 / 2 : ℝ))
      (g := fun y => ‖k y‖ₑ ^ (1 / 2 : ℝ) * ‖A (x - y)‖ₑ)
      (hk.aestronglyMeasurable.eNorm.pow_const _)
      ((hk.aestronglyMeasurable.eNorm.pow_const _).mul (hAx x).eNorm)
    have e1 : ∫⁻ y, (‖k y‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = N := by
      congr 1; funext y; rw [← ENNReal.rpow_mul]; norm_num
    have e2 : ∫⁻ y, (‖k y‖ₑ ^ (1 / 2 : ℝ) * ‖A (x - y)‖ₑ) ^ (2 : ℝ) =
        ∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (2 : ℝ) := by
      congr 1; funext y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    rw [e1, e2] at h2
    calc ‖∫ y, k y * A (x - y)‖ₑ ^ (2 : ℝ)
        ≤ (N ^ (1 / 2 : ℝ) * (∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
          (2 : ℝ) := ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hT : ∫⁻ x, ∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (2 : ℝ) =
      N * ∫⁻ z, ‖A z‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_lintegral_swap]
    · have hy : ∀ y, ∫⁻ x, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (2 : ℝ) =
          ‖k y‖ₑ * ∫⁻ z, ‖A z‖ₑ ^ (2 : ℝ) := fun y => by
        rw [lintegral_const_mul' _ _ eNorm_ne_top,
          lintegral_sub_right_eq_self (fun z => ‖A z‖ₑ ^ (2 : ℝ)) y]
      simp_rw [hy]
      exact lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm
    · exact (hk.aestronglyMeasurable.comp_snd.eNorm).mul
        ((hA.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub volume volume)).eNorm.pow_const _)
  calc (∫⁻ x, ‖∫ y, k y * A (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (N ^ (1 : ℝ) * (N * ∫⁻ z, ‖A z‖ₑ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
        rw [← hT, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hN)]
        gcongr with x; exact hpt x
    _ = _ := by
        rw [← mul_assoc]
        nth_rewrite 2 [← ENNReal.rpow_one N]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num


/-- **Step 3, `L²` to `L³` Bernstein**: `‖mcut m N G‖₃ ≤ N^{1/2} ‖𝓕⁻m‖₁^{2/3} ‖𝓕⁻m‖₂^{1/3} ‖G‖₂`. -/
theorem eLpNorm_mcut_three_le_two {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {G : R3 → ℂ}
    (hG : Integrable G) :
    eLpNorm (mcut m N G) 3 volume ≤ ENNReal.ofReal (N ^ (1 / 2 : ℝ)) *
      (eLpNorm (𝓕⁻ (m : R3 → ℂ)) 1 volume ^ (2 / 3 : ℝ) *
        eLpNorm (𝓕⁻ (m : R3 → ℂ)) 2 volume ^ (1 / 3 : ℝ)) * eLpNorm G 2 volume := by
  set k := 𝓕⁻ (m : R3 → ℂ)
  have hk : Continuous k := by
    simp only [k]; rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ m : 𝓢(R3, ℂ)).continuous
  have hki : Integrable k := by
    simp only [k]; rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ m : 𝓢(R3, ℂ)).integrable
  have hkN : Continuous (kerDil N k) := continuous_const.mul (hk.comp (continuous_const_smul N))
  have hconv : mcut m N G = fun x => ∫ y, kerDil N k y * G (x - y) :=
    funext (fourierInv_mul_fourier_eq_conv hN m.integrable hG)
  set L1 := eLpNorm k 1 volume
  set L2 := eLpNorm k 2 volume
  set G2 := eLpNorm G 2 volume
  -- sup bound
  have hsup : ∀ x, ‖mcut m N G x‖ₑ ≤ ENNReal.ofReal (N ^ (3 / 2 : ℝ)) * L2 * G2 := by
    intro x
    rw [hconv]
    have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have h := enorm_conv_le_holder hpq (k := kerDil N k) hkN.aestronglyMeasurable
      hG.aestronglyMeasurable x
    rw [eLpNorm_kerDil (by norm_num) hN hk, show ENNReal.ofReal 2 = 2 by simp] at h
    refine h.trans (le_of_eq ?_); norm_num; rfl
  -- L² bound
  have hL2 : eLpNorm (mcut m N G) 2 volume ≤ L1 * G2 := by
    rw [hconv]
    refine (eLpNorm_conv_le_young_two (integrable_kerDil_schwartz hN m) hG.1).trans
      (le_of_eq ?_)
    congr 1
    have h1 := eLpNorm_kerDil (p := 1) one_pos hN hk
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm, eLpNorm_one_eq_lintegral_eNorm] at h1
    rw [h1, show (3 : ℝ) - 3 / 1 = 0 by norm_num, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    all_goals first
      | exact (eLpNorm_one_eq_lintegral_eNorm (hf := hk.aestronglyMeasurable)).symm
      | exact hk.aestronglyMeasurable | exact hkN.aestronglyMeasurable
  have hi := eLpNorm_le_interp (p := 2) (r := 3) (by norm_num) (by norm_num)
    (integrable_mcut hN m hG).aestronglyMeasurable hsup
  rw [show ENNReal.ofReal 2 = 2 by simp, show ENNReal.ofReal 3 = 3 by simp] at hi
  calc eLpNorm (mcut m N G) 3 volume
      ≤ (L1 * G2) ^ (2 / 3 : ℝ) * (ENNReal.ofReal (N ^ (3 / 2 : ℝ)) * L2 * G2) ^ (1 / 3 : ℝ) := by
        refine hi.trans ?_
        rw [show (2 : ℝ) / 3 = 2 / 3 by norm_num, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
        gcongr
    _ = ENNReal.ofReal (N ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) * (L1 ^ (2 / 3 : ℝ) * L2 ^ (1 / 3 : ℝ)) *
          (G2 ^ (2 / 3 : ℝ) * G2 ^ (1 / 3 : ℝ)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2 / 3),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 3)]
        ring
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hN.le]
        norm_num

/-! ### Divergence form of a dyadic piece -/

theorem dBumpF_eq_zero_small {ξ : R3} (h : ‖ξ‖ ≤ 1 / 2) : dBumpF ξ = 0 := by
  have h2 : ‖(2 : ℝ) • ξ‖ ≤ 1 := by rw [norm_smul, Real.norm_two]; linarith
  rw [dBumpF, bumpF_eq_one (by linarith), bumpF_eq_one h2, sub_self]

/-- The symbol `η ↦ (2πi)⁻¹ ⟨η, e⟩ |η|^{-2} d(η)` (smooth: `d` vanishes near `0`). -/
def divHat (e : R3) (η : R3) : ℂ :=
  (2 * π * Complex.I)⁻¹ * (inner ℝ η e : ℝ) * (((‖η‖ ^ 2)⁻¹ : ℝ) : ℂ) * dBumpF η

theorem contDiff_divHat (e : R3) : ContDiff ℝ ∞ (divHat e) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 2
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    have : Metric.ball (0 : R3) (1 / 2) ∈ nhds x :=
      Metric.isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [this] with y hy
    have : ‖y‖ ≤ 1 / 2 := by simpa using (Metric.mem_ball.1 hy).le
    simp [divHat, dBumpF_eq_zero_small this]
  · have hx0 : ‖x‖ ^ 2 ≠ 0 := by
      have : 0 < ‖x‖ := by linarith
      positivity
    unfold divHat
    refine ((contDiffAt_const.mul ?_).mul ?_).mul contDiff_dBumpF.contDiffAt
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffAt
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((contDiff_norm_sq ℝ).contDiffAt.inv hx0)

theorem hasCompactSupport_divHat (e : R3) : HasCompactSupport (divHat e) := by
  change HasCompactSupport (fun η => ((2 * π * Complex.I)⁻¹ * (inner ℝ η e : ℝ) *
    (((‖η‖ ^ 2)⁻¹ : ℝ) : ℂ)) * dBumpF η)
  exact hasCompactSupport_dBumpF.mul_left

def divS (e : R3) : 𝓢(R3, ℂ) := (hasCompactSupport_divHat e).toSchwartzMap (contDiff_divHat e)

theorem divS_apply (e η : R3) : divS e η = divHat e η := rfl

/-- Its derivative symbol `(2πi)⟨η, e⟩ · divHat e η = ⟨η,e⟩² |η|^{-2} d(η)`. -/
def divDHat (e : R3) (η : R3) : ℂ := (2 * π * Complex.I) * (inner ℝ η e : ℝ) * divHat e η

theorem contDiff_divDHat (e : R3) : ContDiff ℝ ∞ (divDHat e) := by
  unfold divDHat
  refine (contDiff_const.mul ?_).mul (contDiff_divHat e)
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.inner ℝ contDiff_const))

theorem hasCompactSupport_divDHat (e : R3) : HasCompactSupport (divDHat e) := by
  change HasCompactSupport (fun η => ((2 * π * Complex.I) * (inner ℝ η e : ℝ)) * divHat e η)
  exact (hasCompactSupport_divHat e).mul_left

def divDS (e : R3) : 𝓢(R3, ℂ) :=
  (hasCompactSupport_divDHat e).toSchwartzMap (contDiff_divDHat e)

theorem divDS_apply (e η : R3) : divDS e η = divDHat e η := rfl

theorem sum_divDHat (η : R3) : ∑ j : Fin 3, divDHat (habE j) η = dBumpF η := by
  by_cases h0 : η = 0
  · subst h0; simp only [divDHat, divHat, dBumpF_eq_zero_small (by simp : ‖(0 : R3)‖ ≤ 1 / 2)]
    simp
  have hn : ‖η‖ ^ 2 ≠ 0 := by positivity
  have hsq : ∑ j : Fin 3, (inner ℝ η (habE j)) ^ 2 = ‖η‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [habE, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
  have hI : (2 * π * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [divDHat, divHat]
  have : ∑ j : Fin 3, (2 * π * Complex.I) * ((inner ℝ η (habE j) : ℝ) : ℂ) *
      ((2 * π * Complex.I)⁻¹ * ((inner ℝ η (habE j) : ℝ) : ℂ) * (((‖η‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        dBumpF η) = ((∑ j : Fin 3, (inner ℝ η (habE j)) ^ 2 : ℝ) : ℂ) *
          (((‖η‖ ^ 2)⁻¹ : ℝ) : ℂ) * dBumpF η := by
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [this, hsq, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_mul]

/-- The divergence potential of a piece: `h_e = N⁻¹ mcut (divS e) N G`. -/
def hDiv (e : R3) (N : ℝ) (G : R3 → ℂ) : R3 → ℂ := fun x => (N⁻¹ : ℂ) * mcut (divS e) N G x

theorem integrable_hDiv (e : R3) {N : ℝ} (hN : 0 < N) {G : R3 → ℂ} (hG : Integrable G) :
    Integrable (hDiv e N G) := (integrable_mcut hN (divS e) hG).const_mul _

theorem fourier_hDiv (e : R3) {N : ℝ} (hN : 0 < N) {G : R3 → ℂ} (hG : Integrable G) (w : R3) :
    𝓕 (mcut (divDS e) N G) w = (2 * π * Complex.I) * (inner ℝ w e : ℝ) * 𝓕 (hDiv e N G) w := by
  have h1 : 𝓕 (hDiv e N G) w = (N⁻¹ : ℂ) * 𝓕 (mcut (divS e) N G) w := by
    rw [fourier_eq_phase, fourier_eq_phase, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hDiv]; ring
  rw [h1, fourier_mcut hN _ hG, fourier_mcut hN _ hG]
  simp only [divDS_apply, divS_apply, divDHat, inner_smul_left, RCLike.conj_to_real]
  push_cast
  ring

/-- `P_N G = Σ_j mcut (divDS e_j) N G`. -/
theorem sum_mcut_divDS {N : ℝ} (hN : 0 < N) {G : R3 → ℂ} (hG : Integrable G) (x : R3) :
    ∑ j : Fin 3, mcut (divDS (habE j)) N G x = lpPiece N G x := by
  simp only [mcut, lpPiece, Real.fourierInv_eq_fourier_neg, fourier_eq_phase]
  rw [← integral_finsetSum _ fun j _ => ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [divDS_apply, sum_divDHat]
  · exact (integrable_piece hN (divDS (habE j)) hG).bdd_mul
      (c := 1) (continuous_phase.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by simp [norm_phase])

theorem fourier_hDiv' (e : R3) {N : ℝ} (hN : 0 < N) {G : R3 → ℂ} (hG : Integrable G) (w : R3) :
    𝓕 (hDiv e N G) w = (N⁻¹ : ℂ) * (divHat e (N⁻¹ • w) * 𝓕 G w) := by
  have h1 : 𝓕 (hDiv e N G) w = (N⁻¹ : ℂ) * 𝓕 (mcut (divS e) N G) w := by
    rw [fourier_eq_phase, fourier_eq_phase, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hDiv]; ring
  rw [h1, fourier_mcut hN _ hG]; rfl

/-- The divergence potential has no frequencies below `N/2`: `lpLow (N/4) h = 0`. -/
theorem lpLow_hDiv_eq_zero (e : R3) {N : ℝ} (hN : 0 < N) {G : R3 → ℂ} (hG : Integrable G) :
    lpLow (N / 4) (hDiv e N G) = 0 := by
  have h0 : (fun ξ => bumpF ((N / 4)⁻¹ • ξ) * 𝓕 (hDiv e N G) ξ) = fun _ => 0 := by
    funext ξ
    rw [fourier_hDiv' e hN hG]
    by_cases hs : ‖N⁻¹ • ξ‖ ≤ 1 / 2
    · simp [divHat, dBumpF_eq_zero_small hs]
    · have : 2 ≤ ‖(N / 4)⁻¹ • ξ‖ := by
        push Not at hs
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hs ⊢
        rw [inv_div]
        have : ‖ξ‖ > N / 2 := by
          rw [inv_mul_eq_div, lt_div_iff₀ hN] at hs; linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hN]; linarith
      rw [bumpF_eq_zero this, zero_mul]
  funext x
  rw [lpLow, h0]
  simp [Real.fourierInv_eq_fourier_neg, fourier_eq_phase]

/-- **High piece, divergence form**: for `N ≥ 4τ`,
`|∫ P_N G · u · v̄| ≤ C N^{-1/2} ‖G‖₂ X(u)^½ X(v)^½`. -/
theorem pair_piece_high_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 4 * τ ≤ N →
      ∀ {G : R3 → ℂ}, Integrable G → eLpNorm G 2 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖∫ x, lpPiece N G x * u x * conj (v x)‖ₑ ≤ C * ENNReal.ofReal (N ^ (-(1 / 2) : ℝ)) *
        eLpNorm G 2 volume *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  choose Cj hCj hj using fun j : Fin 3 => dPair_high_le (habE j)
  set Lj : Fin 3 → ℝ≥0∞ := fun j => eLpNorm (𝓕⁻ (divS (habE j) : R3 → ℂ)) 1 volume ^ (2 / 3 : ℝ) *
    eLpNorm (𝓕⁻ (divS (habE j) : R3 → ℂ)) 2 volume ^ (1 / 3 : ℝ)
  have hLj : ∀ j, Lj j ≠ ⊤ := fun j => by
    have hk := (𝓕⁻ (divS (habE j)) : 𝓢(R3, ℂ))
    simp only [Lj, ← SchwartzMap.fourierInv_coe]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (((𝓕⁻ (divS (habE j))) : 𝓢(R3, ℂ)).memLp 1).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (((𝓕⁻ (divS (habE j))) : 𝓢(R3, ℂ)).memLp 2).eLpNorm_ne_top)
  refine ⟨∑ j, Cj j * Lj j, ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hCj j) (hLj j),
    ?_⟩
  intro τ hτ8 F N hN G hG hG2 u v
  have hτ : 0 < τ := by linarith
  have hN0 : 0 < N := by linarith
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set G2 := eLpNorm G 2 volume
  -- the derivative potentials and their bounds
  have hD3 : ∀ j, eLpNorm (mcut (divDS (habE j)) N G) 3 volume ≠ ⊤ := fun j =>
    ((eLpNorm_mcut_three_le_two hN0 _ hG).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
          rw [← SchwartzMap.fourierInv_coe]
          exact (((𝓕⁻ (divDS (habE j))) : 𝓢(R3, ℂ)).memLp 1).eLpNorm_ne_top))
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
          rw [← SchwartzMap.fourierInv_coe]
          exact (((𝓕⁻ (divDS (habE j))) : 𝓢(R3, ℂ)).memLp 2).eLpNorm_ne_top))))
      hG2.lt_top)).ne
  have hh3 : ∀ j, eLpNorm (hDiv (habE j) N G) 3 volume ≤
      ENNReal.ofReal (N ^ (-(1 / 2) : ℝ)) * Lj j * G2 := by
    intro j
    have e1 : hDiv (habE j) N G = (N⁻¹ : ℂ) • mcut (divS (habE j)) N G := rfl
    rw [e1, eLpNorm_const_smul]
    refine (mul_le_mul' le_rfl (eLpNorm_mcut_three_le_two hN0 _ hG)).trans (le_of_eq ?_)
    have : ‖(N⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (N⁻¹) := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    have hr : N⁻¹ * N ^ (1 / 2 : ℝ) = N ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN0]; norm_num
    rw [this, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hr]
  have hhm : ∀ j, MemLp (hDiv (habE j) N G) 3 := fun j =>
    memLp_iff.2 ((hh3 j).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (hLj j).lt_top) hG2.lt_top))
  -- split the piece
  have hsplit : ∫ x, lpPiece N G x * u x * conj (v x) =
      ∑ j : Fin 3, ∫ x, mcut (divDS (habE j)) N G x * u x * conj (v x) := by
    rw [← integral_finsetSum _ fun j _ => integrable_mul_conj_of
      (integrable_mcut hN0 _ hG).1 (hD3 j) u.continuous.aestronglyMeasurable
      (u.memLp 6).eLpNorm_ne_top v.continuous.aestronglyMeasurable (v.memLp 2).eLpNorm_ne_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Finset.sum_mul, sum_mcut_divDS hN0 hG]
  have hterm : ∀ j : Fin 3, ‖∫ x, mcut (divDS (habE j)) N G x * u x * conj (v x)‖ₑ ≤
      Cj j * Lj j * ENNReal.ofReal (N ^ (-(1 / 2) : ℝ)) * G2 * X := by
    intro j
    have hibp := integral_deriv_pair (habE j) (integrable_hDiv _ hN0 hG)
      (integrable_mcut hN0 _ hG) (fourier_hDiv _ hN0 hG) u v
    have heq : ∫ x, mcut (divDS (habE j)) N G x * u x * conj (v x) =
        -dPair (habE j) (hDiv (habE j) N G - lpLow (N / 4) (hDiv (habE j) N G)) u v := by
      rw [lpLow_hDiv_eq_zero _ hN0 hG, sub_zero, dPair, hibp, neg_neg]
    rw [heq, eNorm_neg]
    refine (hj j hτ8 F (by linarith) (integrable_hDiv _ hN0 hG) (hhm j) u v).trans ?_
    rw [lpLow_hDiv_eq_zero _ hN0 hG, sub_zero]
    calc Cj j * eLpNorm (hDiv (habE j) N G) 3 volume * X
        ≤ Cj j * (ENNReal.ofReal (N ^ (-(1 / 2) : ℝ)) * Lj j * G2) * X := by gcongr; exact hh3 j
      _ = _ := by ring
  rw [hsplit]
  calc ‖∑ j : Fin 3, ∫ x, mcut (divDS (habE j)) N G x * u x * conj (v x)‖ₑ
      ≤ ∑ j : Fin 3, ‖∫ x, mcut (divDS (habE j)) N G x * u x * conj (v x)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ j : Fin 3, Cj j * Lj j * ENNReal.ofReal (N ^ (-(1 / 2) : ℝ)) * G2 * X :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

/-- **The tail tends to `0`**: `∫ A_{≤2^n} u v̄ → ∫ G u v̄` (Fourier side, dominated convergence). -/
theorem tendsto_pair_lpLow {G : R3 → ℂ} (hG : Integrable G) (u v : 𝓢(R3, ℂ)) :
    Tendsto (fun n : ℕ => ∫ x, lpLow ((2 : ℝ) ^ n) G x * u x * conj (v x)) atTop
      (𝓝 (∫ x, G x * u x * conj (v x))) := by
  set U : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  set V : R3 → ℂ := ⇑(𝓕 v : 𝓢(R3, ℂ))
  have hU : Integrable U := (𝓕 u : 𝓢(R3, ℂ)).integrable
  have hV : Integrable V := (𝓕 v : 𝓢(R3, ℂ)).integrable
  have hrw : ∀ {A : R3 → ℂ}, Integrable A → ∫ x, A x * u x * conj (v x) =
      ∫ p : R3 × R3, U p.1 * conj (V p.2) * 𝓕 A (p.2 - p.1) := fun {A} hA => by
    rw [← integral_mul_fourierInv_conj hA hU hV, ← coe_eq_fourierInv_fourier,
      ← coe_eq_fourierInv_fourier]
  have hlow : ∀ n : ℕ, Integrable (lpLow ((2 : ℝ) ^ n) G) := fun n =>
    integrable_lpLow (by positivity) hG
  simp_rw [hrw (hlow _), hrw hG, fourier_lpLow (by positivity : (0 : ℝ) < 2 ^ _) hG]
  refine tendsto_integral_of_dominated_convergence
    (fun p => ‖U p.1 * conj (V p.2) * 𝓕 G (p.2 - p.1)‖) (fun n => ?_)
    (integrable_pair hG hU hV).norm (fun n => Filter.Eventually.of_forall fun p => ?_)
    (Filter.Eventually.of_forall fun p => ?_)
  · have h := integrable_pair (hlow n) hU hV
    rw [fourier_lpLow (by positivity) hG] at h
    exact h.aestronglyMeasurable
  · rw [mul_comm (bumpF _), ← mul_assoc, norm_mul _ (bumpF _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_bumpF_le _)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt ‖p.2 - p.1‖ (by norm_num : (1 : ℝ) < 2)
    filter_upwards [Filter.eventually_ge_atTop n0] with n hn
    have h2 : ‖p.2 - p.1‖ ≤ 2 ^ n :=
      hn0.le.trans (pow_le_pow_right₀ (by norm_num) hn)
    rw [bumpF_eq_one]
    · ring
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith

theorem eLpNorm_mcut_three_ne_top {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {G : R3 → ℂ}
    (hG : Integrable G) (hG2 : eLpNorm G 2 volume ≠ ⊤) :
    eLpNorm (mcut m N G) 3 volume ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (eLpNorm_mcut_three_le_two hN m hG)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_))) hG2
  · rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ m : 𝓢(R3, ℂ)).memLp 1).eLpNorm_ne_top
  · rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ m : 𝓢(R3, ℂ)).memLp 2).eLpNorm_ne_top

/-- **Low piece of an `L²` potential**:
`τ |∫ mcut m N G · u v̄| ≤ C N^{1/2}(1 + N^{1-2a} + N^{1/3}) ‖G‖₂ XX` for `m` cut at `‖η‖ < 2`. -/
theorem pair_band_two_le {a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (m : 𝓢(R3, ℂ))
    (hm : ∀ η, 2 ≤ ‖η‖ → m η = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 0 < N →
      ∀ {G : R3 → ℂ}, Integrable G → eLpNorm G 2 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, mcut m N G x * u x * conj (v x)‖ₑ ≤
        C * ENNReal.ofReal (N ^ (1 - 1 / 2 : ℝ) * (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ))) *
          eLpNorm G 2 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cb, hCb, hb⟩ := habZero_band ha14 ha3
  set L := eLpNorm (𝓕⁻ (m : R3 → ℂ)) 1 volume ^ (2 / 3 : ℝ) *
    eLpNorm (𝓕⁻ (m : R3 → ℂ)) 2 volume ^ (1 / 3 : ℝ)
  have hL : L ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
    · rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ m : 𝓢(R3, ℂ)).memLp 1).eLpNorm_ne_top
    · rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ m : 𝓢(R3, ℂ)).memLp 2).eLpNorm_ne_top
  refine ⟨Cb * L, ENNReal.mul_ne_top hCb hL, ?_⟩
  intro τ hτ8 F N hN G hG hG2 u v
  refine (hb hτ8 F hN m hm hG (eLpNorm_mcut_three_ne_top hN m hG hG2) u v).trans ?_
  calc Cb * ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
        eLpNorm (mcut m N G) 3 volume *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))
      ≤ Cb * ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
        (ENNReal.ofReal (N ^ (1 / 2 : ℝ)) * L * eLpNorm G 2 volume) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        gcongr; exact eLpNorm_mcut_three_le_two hN m hG
    _ = _ := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_mul (by positivity)]
        ring

theorem integrable_cut_pair {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {G : R3 → ℂ}
    (hG : Integrable G) (hG2 : eLpNorm G 2 volume ≠ ⊤) (u v : 𝓢(R3, ℂ)) :
    Integrable (fun x => mcut m N G x * u x * conj (v x)) :=
  integrable_mul_conj_of (integrable_mcut hN m hG).1 (eLpNorm_mcut_three_ne_top hN m hG hG2)
    u.continuous.aestronglyMeasurable (u.memLp 6).eLpNorm_ne_top
    v.continuous.aestronglyMeasurable (v.memLp 2).eLpNorm_ne_top

/-- The low pairing as low part plus pieces. -/
theorem pair_lpLow_eq_pieces {G : R3 → ℂ} (hG : Integrable G) (hG2 : eLpNorm G 2 volume ≠ ⊤)
    (u v : 𝓢(R3, ℂ)) (M : ℕ) :
    ∫ x, lpLow ((2 : ℝ) ^ M) G x * u x * conj (v x) =
      (∫ x, lpLow 1 G x * u x * conj (v x)) +
        ∑ k ∈ Finset.range M, ∫ x, lpPiece ((2 : ℝ) ^ (k + 1)) G x * u x * conj (v x) := by
  rw [lpLow_eq_pieces G hG M, lowH_eq]
  simp_rw [pieceH_eq]
  have h1 : Integrable (fun x => lpLow 1 G x * u x * conj (v x)) :=
    integrable_cut_pair one_pos lpBump hG hG2 u v
  have h2 : ∀ k ∈ Finset.range M,
      Integrable (fun x => lpPiece ((2 : ℝ) ^ (k + 1)) G x * u x * conj (v x)) :=
    fun k _ => integrable_cut_pair (by positivity) dBump hG hG2 u v
  rw [← integral_finsetSum _ h2, ← integral_add h1 (integrable_finsetSum _ h2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul]

/-- **The high tail**: for `2^K ≥ 2τ`,
`|∫ G u v̄ − ∫ G_{≤2^K} u v̄| ≤ C ρ^{K+1} (1-ρ)⁻¹ ‖G‖₂ XX`, `ρ = 2^{-1/2}`. -/
theorem pair_tail_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {K : ℕ}, 2 * τ ≤ (2 : ℝ) ^ K →
      ∀ {G : R3 → ℂ}, Integrable G → eLpNorm G 2 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖(∫ x, G x * u x * conj (v x)) - ∫ x, lpLow ((2 : ℝ) ^ K) G x * u x * conj (v x)‖ₑ ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ (K + 1) * eLpNorm G 2 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨Ch, hCh, hh⟩ := pair_piece_high_le
  set ρ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2) : ℝ))
  have hρ : ρ < 1 := by
    simp only [ρ]; rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hI : (1 - ρ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'
  refine ⟨Ch * (1 - ρ)⁻¹, ENNReal.mul_ne_top hCh hI, ?_⟩
  intro τ hτ8 F K hK G hG hG2 u v
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set G2 := eLpNorm G 2 volume
  set f : ℕ → ℂ := fun M => ∫ x, lpLow ((2 : ℝ) ^ M) G x * u x * conj (v x)
  set p : ℕ → ℂ := fun k => ∫ x, lpPiece ((2 : ℝ) ^ (k + 1)) G x * u x * conj (v x)
  have hpk : ∀ k, K ≤ k → ‖p k‖ₑ ≤ Ch * ρ ^ (k + 1) * G2 * X := by
    intro k hk
    have hN : 4 * τ ≤ (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      have : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      nlinarith
    refine (hh hτ8 F hN hG hG2 u v).trans (le_of_eq ?_)
    congr 3
    simp only [ρ]
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2) : ℝ)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
      mul_comm]
  have hdiff : ∀ M, K ≤ M → ‖f M - f K‖ₑ ≤ Ch * (1 - ρ)⁻¹ * ρ ^ (K + 1) * G2 * X := by
    intro M hM
    have e : f M - f K = ∑ k ∈ Finset.Ico K M, p k := by
      simp only [f, p, pair_lpLow_eq_pieces hG hG2 u v]
      rw [Finset.sum_Ico_eq_sub _ hM]; ring
    rw [e]
    calc ‖∑ k ∈ Finset.Ico K M, p k‖ₑ ≤ ∑ k ∈ Finset.Ico K M, ‖p k‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico K M, Ch * ρ ^ (k + 1) * G2 * X :=
          Finset.sum_le_sum fun k hk => hpk k (Finset.mem_Ico.1 hk).1
      _ = Ch * (∑ k ∈ Finset.Ico K M, ρ ^ (k + 1)) * G2 * X := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ ≤ Ch * (ρ ^ (K + 1) * (1 - ρ)⁻¹) * G2 * X := by
          gcongr
          rw [Finset.sum_Ico_eq_sum_range, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
          refine (Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable).trans'
            (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [← pow_add]; congr 1; ring
      _ = _ := by ring
  have hlim := tendsto_pair_lpLow hG u v
  have hcont : Tendsto (fun M => ‖f M - f K‖ₑ) atTop
      (𝓝 ‖(∫ x, G x * u x * conj (v x)) - f K‖ₑ) :=
    (continuous_eNorm.tendsto _).comp (hlim.sub_const (f K))
  refine (le_of_tendsto hcont ((Filter.eventually_ge_atTop K).mono fun M hM => hdiff M hM)).trans
    (le_of_eq ?_)
  ring

theorem lpBump_eq_zero {η : R3} (h : 2 ≤ ‖η‖) : lpBump η = 0 := by
  rw [lpBump_apply, bumpF_eq_zero h]

theorem dBump_eq_zero {η : R3} (h : 2 ≤ ‖η‖) : dBump η = 0 := by
  rw [dBump_apply, dBumpF_eq_zero h]

/-- **Zero-order pairing of an `L¹ ∩ L²` potential on every frame**:
`|∫ G u v̄| ≤ C τ^{-(2a - 1/2)} ‖G‖₂ X(u)^½ X(v)^½`, `1/4 < a < 1/3`. -/
theorem habZero_two_decay {a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {G : R3 → ℂ}, Integrable G →
      eLpNorm G 2 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖∫ x, G x * u x * conj (v x)‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-(2 * a - 1 / 2))) *
        eLpNorm G 2 volume *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C1, hC1, h1⟩ := pair_band_two_le ha14 ha3 lpBump (fun η h => lpBump_eq_zero h)
  obtain ⟨Cp, hCp, hp⟩ := pair_band_two_le ha14 ha3 dBump (fun η h => dBump_eq_zero h)
  obtain ⟨Ct, hCt, ht⟩ := pair_tail_le
  set β : ℝ := 2 - 2 * a - 1 / 2
  have hβ : 0 < β := by simp only [β]; linarith
  set CS : ℝ := 3 * 4 ^ β / (2 ^ β - 1)
  have hCS : 0 ≤ CS := by
    have : 1 < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ
    have : 0 < (4 : ℝ) ^ β := by positivity
    simp only [CS]; positivity
  set CL := C1 * 3 + Cp * ENNReal.ofReal (CS * 2 ^ β)
  refine ⟨CL + Ct, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC1
    (by norm_num), ENNReal.mul_ne_top hCp ENNReal.ofReal_ne_top⟩, hCt⟩, ?_⟩
  intro τ hτ8 F G hG hG2 u v
  have hτ : 0 < τ := by linarith
  obtain ⟨K, hK1, hK2⟩ := exists_dyadic_between (by linarith : (1 : ℝ) ≤ 2 * τ)
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set G2 := eLpNorm G 2 volume
  set c := 2 * a - 1 / 2
  -- low part
  set wt : ℕ → ℝ := fun k => ((2 : ℝ) ^ (k + 1)) ^ (1 - 1 / 2 : ℝ) *
    (1 + ((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ))
  have hwt0 : ∀ k, 0 ≤ wt k := fun k => by simp only [wt]; positivity
  have hsum := sum_piece_weights_le (t := 1 / 2) ha3 hβ (by linarith : (0 : ℝ) < 2 * τ) hK2
  have hτβ : 1 ≤ τ ^ β := Real.one_le_rpow (by linarith) hβ.le
  have h2τ : (2 * τ) ^ β = 2 ^ β * τ ^ β := Real.mul_rpow (by norm_num) hτ.le
  have hLow : ENNReal.ofReal τ * ‖∫ x, lpLow ((2 : ℝ) ^ K) G x * u x * conj (v x)‖ₑ ≤
      CL * G2 * X * ENNReal.ofReal (τ ^ β) := by
    rw [pair_lpLow_eq_pieces hG hG2 u v K]
    have h1' := h1 hτ8 F one_pos hG hG2 u v
    rw [mcut_lpBump] at h1'
    simp only [Real.one_rpow] at h1'
    calc ENNReal.ofReal τ * ‖(∫ x, lpLow 1 G x * u x * conj (v x)) +
          ∑ k ∈ Finset.range K, ∫ x, lpPiece ((2 : ℝ) ^ (k + 1)) G x * u x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * ‖∫ x, lpLow 1 G x * u x * conj (v x)‖ₑ +
          ∑ k ∈ Finset.range K, ENNReal.ofReal τ *
            ‖∫ x, lpPiece ((2 : ℝ) ^ (k + 1)) G x * u x * conj (v x)‖ₑ := by
          rw [← Finset.mul_sum, ← mul_add]; gcongr
          exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ ≤ C1 * 3 * G2 * X + ∑ k ∈ Finset.range K, Cp * ENNReal.ofReal (wt k) * G2 * X := by
          refine add_le_add (h1'.trans (le_of_eq ?_)) (Finset.sum_le_sum fun k _ => ?_)
          · norm_num; rfl
          · have := hp hτ8 F (by positivity : (0 : ℝ) < 2 ^ (k + 1)) hG hG2 u v
            rw [mcut_dBump] at this
            exact this
      _ = C1 * 3 * G2 * X + Cp * ENNReal.ofReal (∑ k ∈ Finset.range K, wt k) * G2 * X := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hwt0 k, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_mul]
      _ ≤ C1 * 3 * G2 * X * ENNReal.ofReal (τ ^ β) +
          Cp * ENNReal.ofReal (CS * 2 ^ β * τ ^ β) * G2 * X := by
          refine add_le_add (le_mul_of_one_le_right' (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτβ)) ?_
          gcongr
          refine hsum.trans (le_of_eq ?_)
          rw [h2τ]; ring
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ CS * 2 ^ β)]; simp only [CL]; ring
  have hLow' := ofReal_div_tau hτ hLow
  rw [show β - 1 = -c by simp only [β, c]; ring] at hLow'
  -- high part
  have hHigh := ht hτ8 F hK1 hG hG2 u v
  have hρ : ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ (K + 1) ≤ ENNReal.ofReal (τ ^ (-c)) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hτK : τ ≤ (2 : ℝ) ^ (K + 1) := by rw [pow_succ]; nlinarith
    calc ((2 : ℝ) ^ (K + 1)) ^ (-(1 / 2) : ℝ) ≤ τ ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hτ hτK (by norm_num)
      _ ≤ τ ^ (-c) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [c]; linarith)
  have hsplit : ∫ x, G x * u x * conj (v x) =
      (∫ x, lpLow ((2 : ℝ) ^ K) G x * u x * conj (v x)) +
      ((∫ x, G x * u x * conj (v x)) - ∫ x, lpLow ((2 : ℝ) ^ K) G x * u x * conj (v x)) := by
    ring
  rw [hsplit]
  calc _ ≤ ‖∫ x, lpLow ((2 : ℝ) ^ K) G x * u x * conj (v x)‖ₑ +
        ‖(∫ x, G x * u x * conj (v x)) - ∫ x, lpLow ((2 : ℝ) ^ K) G x * u x * conj (v x)‖ₑ :=
        eNorm_add_le _ _
    _ ≤ CL * G2 * X * ENNReal.ofReal (τ ^ (-c)) + Ct * ENNReal.ofReal (τ ^ (-c)) * G2 * X :=
        add_le_add hLow' (hHigh.trans (by gcongr))
    _ = _ := by ring

theorem sq_le_add_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ x + x ^ 3 := by
  rcases le_total x 1 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hx]
  · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

/-- `A, B ∈ L¹ ∩ L³` gives `A B ∈ L¹`. -/
theorem integrable_mul_of_L1_L3 {A B : R3 → ℂ} (hA : Integrable A) (hB : Integrable B)
    (hA3 : MemLp A 3) (hB3 : MemLp B 3) : Integrable (fun x => A x * B x) := by
  have iA := hA3.integrable_norm_rpow (by norm_num) (by norm_num)
  have iB := hB3.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [show (3 : ℝ≥0∞).toReal = 3 by norm_num] at iA iB
  refine ((hA.norm.add iA).add (hB.norm.add iB)).mono' (hA.1.mul hB.1)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Pi.add_apply]
  have a0 := norm_nonneg (A x)
  have b0 := norm_nonneg (B x)
  have ha := sq_le_add_cube a0
  have hb := sq_le_add_cube b0
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  nlinarith [sq_nonneg (‖A x‖ - ‖B x‖)]

instance holder_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

/-- **Q1, the `A_j A_k` term on every frame** (`1/3 < s ≤ 1`, no Sobolev embedding):
`|∫ A B u v̄| ≤ C τ^{-1/12} (‖A‖₃ + D_s(A)^{1/3})(‖B‖₃ + D_s(B)^{1/3}) X(u)^½ X(v)^½`. -/
theorem habAA_decay {s : ℝ} (hs : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A B : R3 → ℂ},
      Integrable A → Integrable B → MemLp A 3 → MemLp B 3 → slobD s A ≠ ⊤ → slobD s B ≠ ⊤ →
      ∀ (u v : 𝓢(R3, ℂ)),
      ‖∫ x, A x * B x * u x * conj (v x)‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-(1 / 12 : ℝ))) *
        (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) *
        (eLpNorm B 3 volume + slobD s B ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C4, hC4, h4⟩ := eLpNorm_four_le hs hs1
  obtain ⟨C0, hC0, h0⟩ := habZero_two_decay (a := 7 / 24) (by norm_num) (by norm_num)
  refine ⟨C0 * (C4 * C4), ENNReal.mul_ne_top hC0 (ENNReal.mul_ne_top hC4 hC4), ?_⟩
  intro τ hτ8 F A B hA hB hA3 hB3 hDA hDB u v
  set SA := eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)
  set SB := eLpNorm B 3 volume + slobD s B ^ (1 / 3 : ℝ)
  have hA4 := h4 hA hDA
  have hB4 := h4 hB hDB
  have hSA : SA ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA3.eLpNorm_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDA⟩
  have hSB : SB ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hB3.eLpNorm_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDB⟩
  have hG2 : eLpNorm (fun x => A x * B x) 2 volume ≤ (C4 * SA) * (C4 * SB) := by
    have : (fun x => A x * B x) = A • B := rfl
    rw [this]
    exact (eLpNorm_smul_le_mul_eLpNorm hA.1 hB.1).trans (mul_le_mul' hA4 hB4)
  have hG2f : eLpNorm (fun x => A x * B x) 2 volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC4 hSA)
      (ENNReal.mul_ne_top hC4 hSB)) hG2
  have h := h0 hτ8 F (integrable_mul_of_L1_L3 hA hB hA3 hB3) hG2f u v
  rw [show -(2 * (7 / 24 : ℝ) - 1 / 2) = -(1 / 12) by norm_num] at h
  calc _ ≤ _ := h
    _ ≤ C0 * ENNReal.ofReal (τ ^ (-(1 / 12 : ℝ))) * ((C4 * SA) * (C4 * SB)) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **Q1, the `τ A_{>100τ}` term on every frame**:
`τ |∫ (A − A_{≤100τ}) u v̄| ≤ C τ^{-s} D_s(A)^{1/3} X(u)^½ X(v)^½`. -/
theorem habTauHigh_decay {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, (A - lpLow (100 * τ) A) x * u x * conj (v x)‖ₑ ≤
        C * ENNReal.ofReal (τ ^ (-s)) * slobD s A ^ (1 / 3 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨CH, hCH, hH⟩ := habZero_of_lowLow
  set Wb := kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWb : Wb ≠ ⊤ := by
    have : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  refine ⟨CH * Wb, ENNReal.mul_ne_top hCH hWb, ?_⟩
  intro τ hτ8 F A hA hA3 u v
  have hτ : 0 < τ := by linarith
  have hN : 0 < 100 * τ := by linarith
  have hB3 : eLpNorm (lpLow (100 * τ) A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le hN hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hGm : AEStronglyMeasurable (A - lpLow (100 * τ) A) volume :=
    hA.1.sub (continuous_lpLow hN hA).aestronglyMeasurable
  have hG3 : eLpNorm (A - lpLow (100 * τ) A) 3 volume ≠ ⊤ :=
    ((eLpNorm_sub_le (by norm_num)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hA3.eLpNorm_lt_top, hB3.lt_top⟩)).ne
  refine (hH hτ8 F hGm hG3 u v (lowLow_sub_lpLow_eq_zero hτ (by linarith) F hA hA3 u v)).trans ?_
  calc CH * eLpNorm (A - lpLow (100 * τ) A) 3 volume *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))
      ≤ CH * (Wb * ENNReal.ofReal ((100 * τ) ^ (-s)) * slobD s A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        gcongr; exact eLpNorm_sub_lpLow_le (by linarith : (-1 : ℝ) < s) hs1 hN hA
    _ ≤ CH * (Wb * ENNReal.ofReal (τ ^ (-s)) * slobD s A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        have : ENNReal.ofReal ((100 * τ) ^ (-s)) ≤ ENNReal.ofReal (τ ^ (-s)) :=
          ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hτ (by linarith : τ ≤ 100 * τ) (by linarith : -s ≤ 0))
        gcongr
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
