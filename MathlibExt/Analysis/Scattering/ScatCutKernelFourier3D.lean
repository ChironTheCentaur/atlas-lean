/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatSymbolPolyCoercive3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# ψ-Cut Frozen Scattering Kernel & Exact Fourier Symbol (`P3-A2a`)

Defines the smooth even launch cutoff `psiCut ε`, the `F`-scaled moment parameters
`chiScaleRadius F = 1 / √F` and `chiScale F ≡ F^{1/4}`, and the weighted physical kernel
`cutNormalKernel`, and proves its exact Fourier transform `fourier_cutNormalKernel` together
with the difference identity `scatNormalMatSym_sub_cut`.

No mathematical novelty is claimed; this implements the ψ-cut frozen Fourier calculus for
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D

open Real MeasureTheory Set Filter FourierTransform
open scoped Topology ENNReal ContDiff
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.ScatSymbolPolyCoercive3D

/-! ## Section 1: Smooth Even Cutoff `psiCut ε` & Uniform `F`-Scaled Moment `chiScale F` -/

/-- Smooth even bump on `ℝ` with `rIn = ε / 4` and `rOut = ε / 2`. -/
def psiBump {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 4, ε / 2, by positivity, by linarith⟩

/-- Smooth even cutoff in `μ`: `1` on `[-ε/4, ε/4]`, `0` on `|μ| ≥ ε/2`. -/
def psiCut (ε : ℝ) (μ : ℝ) : ℝ :=
  if h : 0 < ε then psiBump h μ else 0

lemma psiCut_eq_bump {ε : ℝ} (hε : 0 < ε) (μ : ℝ) : psiCut ε μ = psiBump hε μ := by
  simp [psiCut, hε]

lemma psiCut_even (ε μ : ℝ) : psiCut ε (-μ) = psiCut ε μ := by
  by_cases hε : 0 < ε
  · simp only [psiCut, hε, ↓reduceDIte]
    simpa using (psiBump hε).neg μ
  · simp [psiCut, hε]

lemma psiCut_nonneg (ε μ : ℝ) : 0 ≤ psiCut ε μ := by
  by_cases hε : 0 < ε
  · simp only [psiCut, hε, ↓reduceDIte]; exact (psiBump hε).nonneg' μ
  · simp [psiCut, hε]

lemma psiCut_le_one (ε μ : ℝ) : psiCut ε μ ≤ 1 := by
  by_cases hε : 0 < ε
  · simp only [psiCut, hε, ↓reduceDIte]; exact (psiBump hε).le_one
  · simp [psiCut, hε]

lemma psiCut_sq_nonneg (ε μ : ℝ) : 0 ≤ psiCut ε μ ^ 2 := sq_nonneg _

lemma psiCut_sq_le_one (ε μ : ℝ) : psiCut ε μ ^ 2 ≤ 1 := by
  have h0 := psiCut_nonneg ε μ
  have h1 := psiCut_le_one ε μ
  nlinarith

lemma psiCut_eq_one {ε μ : ℝ} (hε : 0 < ε) (hμ : |μ| ≤ ε / 4) : psiCut ε μ = 1 := by
  rw [psiCut_eq_bump hε]
  exact (psiBump hε).one_of_mem_closedBall (by simpa [psiBump, Real.dist_eq] using hμ)

lemma psiCut_eq_zero {ε μ : ℝ} (hε : 0 < ε) (hμ : ε / 2 ≤ |μ|) : psiCut ε μ = 0 := by
  rw [psiCut_eq_bump hε]
  exact (psiBump hε).zero_of_le_dist (by simpa [psiBump, Real.dist_eq] using hμ)

lemma contDiff_psiCut {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (psiCut ε) := by
  have h : psiCut ε = psiBump hε := funext (psiCut_eq_bump hε)
  rw [h]
  exact (psiBump hε).contDiff

lemma hasCompactSupport_psiCut {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (psiCut ε) := by
  have h : psiCut ε = psiBump hε := funext (psiCut_eq_bump hε)
  rw [h]
  exact (psiBump hε).hasCompactSupport

/-- Canonical launch cutoff width `cutEps = 1 / 2`: `psiCut cutEps` equals `1` on `|μ| ≤ 1/8`
and vanishes on `|μ| ≥ 1/4` (strictly inside `support χ₁ = (-1/2, 1/2)`). -/
def cutEps : ℝ := 1 / 2

lemma cutEps_pos : 0 < cutEps := by unfold cutEps; norm_num

/-- Complementary smooth even weight `1 - psiCut ε μ ^ 2` (vanishes on `[-ε/4, ε/4]`). -/
def psiDiff (ε : ℝ) (μ : ℝ) : ℝ := 1 - psiCut ε μ ^ 2

lemma psiDiff_even (ε μ : ℝ) : psiDiff ε (-μ) = psiDiff ε μ := by
  simp [psiDiff, psiCut_even]

lemma psiDiff_nonneg (ε μ : ℝ) : 0 ≤ psiDiff ε μ := by
  unfold psiDiff; linarith [psiCut_sq_le_one ε μ]

lemma psiDiff_le_one (ε μ : ℝ) : psiDiff ε μ ≤ 1 := by
  unfold psiDiff; linarith [psiCut_sq_nonneg ε μ]

lemma psiDiff_eq_zero {ε μ : ℝ} (hε : 0 < ε) (hμ : |μ| ≤ ε / 4) : psiDiff ε μ = 0 := by
  simp [psiDiff, psiCut_eq_one hε hμ]

lemma contDiff_psiDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (psiDiff ε) :=
  contDiff_const.sub ((contDiff_psiCut hε).pow 2)

lemma deriv_psiDiff_eq_zero_of_le {ε μ : ℝ} (hε : 0 < ε) (hμ : |μ| ≤ ε / 4) :
    deriv (psiDiff ε) μ = 0 := by
  have hcont : Continuous (deriv (psiDiff ε)) :=
    (contDiff_psiDiff hε).continuous_deriv (by simp)
  have hopen : ∀ x : ℝ, |x| < ε / 4 → deriv (psiDiff ε) x = 0 := by
    intro x hx
    have hev : psiDiff ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hU : IsOpen (Ioo (-(ε / 4)) (ε / 4)) := isOpen_Ioo
      filter_upwards [hU.mem_nhds (abs_lt.1 hx)] with y hy
      exact psiDiff_eq_zero hε (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
    rw [hev.deriv_eq, deriv_const]
  rcases hμ.lt_or_eq with hlt | heq
  · exact hopen μ hlt
  · have hlim : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) * μ) atTop (𝓝 μ) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [sub_zero] at h1
      have h2 : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
        intro n; field_simp; ring
      simp_rw [h2]
      simpa using h1.mul_const μ
    have hzero : ∀ n : ℕ, deriv (psiDiff ε) (((n : ℝ) / ((n : ℝ) + 1)) * μ) = 0 := by
      intro n
      refine hopen _ ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1)), heq]
      have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    have hconv : Tendsto (fun n : ℕ => deriv (psiDiff ε) (((n : ℝ) / ((n : ℝ) + 1)) * μ))
        atTop (𝓝 (deriv (psiDiff ε) μ)) := (hcont.tendsto μ).comp hlim
    simp_rw [hzero] at hconv
    exact tendsto_nhds_unique hconv tendsto_const_nhds

lemma exists_deriv_psiDiff_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : ℝ, |deriv (psiDiff ε) μ| ≤ M := by
  have hcont : Continuous (deriv (psiDiff ε)) :=
    (contDiff_psiDiff hε).continuous_deriv (by simp)
  have hcs : HasCompactSupport (deriv (psiDiff ε)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) ?_
    intro μ hμ
    by_contra hnot
    have hgt : ε / 2 < |μ| := by
      have : ¬ (-ε ≤ μ ∧ μ ≤ ε) := hnot
      rcases le_or_gt μ (-ε) with h1 | h1
      · rw [abs_of_neg (by linarith)]; linarith
      · have : ε < μ := by
          by_contra hle; exact this ⟨h1.le, not_lt.1 hle⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hev : psiDiff ε =ᶠ[𝓝 μ] fun _ => (1 : ℝ) := by
      have hU : IsOpen {y : ℝ | ε / 2 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hU.mem_nhds hgt] with y hy
      simp [psiDiff, psiCut_eq_zero hε hy.le]
    exact hμ (by rw [hev.deriv_eq, deriv_const])
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max M 0, le_max_right _ _, fun μ => (hM μ).trans (le_max_left _ _)⟩

lemma exists_deriv_psiCut_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : ℝ, |deriv (psiCut ε) μ| ≤ M := by
  have hcont : Continuous (deriv (psiCut ε)) :=
    (contDiff_psiCut hε).continuous_deriv (by simp)
  have hcs : HasCompactSupport (deriv (psiCut ε)) :=
    (hasCompactSupport_psiCut hε).deriv
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max M 0, le_max_right _ _, fun μ => (hM μ).trans (le_max_left _ _)⟩

/-- `F`-scaled support radius `S_F = 1 / √F` keeping `chiMoment` uniformly `Θ(1)` in `F`. -/
def chiScaleRadius (F : ℝ) : ℝ := 1 / Real.sqrt F

/-- `F`-scaled constant amplitude `χ_F ≡ F^{1/4}` on `[-1/√F, 1/√F]`. -/
def chiScale (F : ℝ) : ℝ → ℝ := fun _ => F ^ (1 / 4 : ℝ)

lemma chiScaleRadius_pos {F : ℝ} (hF : 0 < F) : 0 < chiScaleRadius F := by
  unfold chiScaleRadius; positivity

lemma continuous_chiScale (F : ℝ) : Continuous (chiScale F) := continuous_const

lemma chiScale_sq {F : ℝ} (hF : 0 < F) (lam : ℝ) : (chiScale F lam) ^ 2 = Real.sqrt F := by
  unfold chiScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]
  norm_num

lemma integral_chiScale_sq {F : ℝ} (hF : 0 < F) :
    ∫ lam in (-chiScaleRadius F)..(chiScaleRadius F), (chiScale F lam) ^ 2 = 2 := by
  simp_rw [chiScale_sq hF, intervalIntegral.integral_const, smul_eq_mul]
  unfold chiScaleRadius
  have hs : Real.sqrt F ≠ 0 := (Real.sqrt_pos.2 hF).ne'
  field_simp [hs]
  ring

/-- Uniform `F`-independent two-sided bounds on `chiMoment` for `(chiScaleRadius F, chiScale F)`. -/
theorem chiMoment_chiScale_bounds {F κ_min κ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκ : κ_min ≤ κ) :
    2 ≤ chiMoment F (chiScaleRadius F) (chiScale F) κ ∧
      chiMoment F (chiScaleRadius F) (chiScale F) κ ≤ 2 * Real.exp (1 / (2 * κ_min)) := by
  have hS := chiScaleRadius_pos hF
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ
  have hint_c : IntervalIntegrable (fun lam => (chiScale F lam) ^ 2 *
      Real.exp (F * lam ^ 2 / (2 * κ))) volume (-chiScaleRadius F) (chiScaleRadius F) :=
    (((continuous_chiScale F).pow 2).mul
      (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable
      _ _
  have hlow : ∫ lam in (-chiScaleRadius F)..(chiScaleRadius F), (chiScale F lam) ^ 2 ≤
      chiMoment F (chiScaleRadius F) (chiScale F) κ := by
    unfold chiMoment
    refine intervalIntegral.integral_mono_on (by linarith)
      (((continuous_chiScale F).pow 2).intervalIntegrable _ _) hint_c fun lam _ => ?_
    have he : 1 ≤ Real.exp (F * lam ^ 2 / (2 * κ)) :=
      Real.one_le_exp (by positivity)
    nlinarith [sq_nonneg (chiScale F lam)]
  have hhi : chiMoment F (chiScaleRadius F) (chiScale F) κ ≤
      ∫ lam in (-chiScaleRadius F)..(chiScaleRadius F),
        (chiScale F lam) ^ 2 * Real.exp (1 / (2 * κ_min)) := by
    unfold chiMoment
    refine intervalIntegral.integral_mono_on (by linarith) hint_c
      ((((continuous_chiScale F).pow 2).mul continuous_const).intervalIntegrable _ _)
      fun lam hlam => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have hlam2 : lam ^ 2 ≤ chiScaleRadius F ^ 2 := by
      have habs : |lam| ≤ chiScaleRadius F := abs_le.2 ⟨hlam.1, hlam.2⟩
      rw [← sq_abs lam]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hFl : F * lam ^ 2 ≤ 1 := by
      have hr : chiScaleRadius F ^ 2 = 1 / F := by
        unfold chiScaleRadius; rw [div_pow, one_pow, Real.sq_sqrt hF.le]
      calc F * lam ^ 2 ≤ F * chiScaleRadius F ^ 2 := mul_le_mul_of_nonneg_left hlam2 hF.le
        _ = F * (1 / F) := by rw [hr]
        _ = 1 := by field_simp [hF.ne']
    exact div_le_div₀ zero_le_one hFl (by positivity) (by linarith)
  rw [integral_chiScale_sq hF] at hlow
  rw [intervalIntegral.integral_mul_const, integral_chiScale_sq hF] at hhi
  exact ⟨hlow, hhi⟩

/-- Uniform `F`-independent two-sided bounds on `scatChiWeight` for `chiScale F`. -/
theorem scatChiWeight_chiScale_bounds {F κ_min κ_max κ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκ1 : κ_min ≤ κ) (hκ2 : κ ≤ κ_max) :
    2 * Real.pi / κ_max ≤ scatChiWeight F (chiScaleRadius F) (chiScale F) κ ∧
      scatChiWeight F (chiScaleRadius F) (chiScale F) κ ≤
        (2 * Real.pi / κ_min) * Real.exp (1 / (2 * κ_min)) := by
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ1
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκp hκ2
  rw [scatChiWeight_eq_chiMoment]
  obtain ⟨hlo, hhi⟩ := chiMoment_chiScale_bounds hF hκmin hκ1
  constructor
  · calc 2 * Real.pi / κ_max = (Real.pi / κ_max) * 2 := by ring
      _ ≤ (Real.pi / κ) * chiMoment F (chiScaleRadius F) (chiScale F) κ :=
          mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le hκp hκ2) hlo (by norm_num)
            (by positivity)
  · calc (Real.pi / κ) * chiMoment F (chiScaleRadius F) (chiScale F) κ
        ≤ (Real.pi / κ_min) * (2 * Real.exp (1 / (2 * κ_min))) :=
          mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le hκmin hκ1) hhi
            (by linarith) (by positivity)
      _ = (2 * Real.pi / κ_min) * Real.exp (1 / (2 * κ_min)) := by ring

/-! ## Section 2: Elementary Helpers & Weighted Cut Kernel `cutNormalKernel` -/

lemma pow_le_exp_mul_local (n : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ n ≤ ((n : ℝ) / a) ^ n * Real.exp (a * x) := by
  rcases n with _ | m
  · simp [Real.one_le_exp (mul_nonneg ha.le hx)]
  · set N : ℕ := m + 1
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos m)
    have h1 : a * x / N ≤ Real.exp (a * x / N) := by
      linarith [Real.add_one_le_exp (a * x / N)]
    have h2 : (a * x / N) ^ N ≤ (Real.exp (a * x / N)) ^ N :=
      pow_le_pow_left₀ (by positivity) h1 N
    rw [← Real.exp_nat_mul] at h2
    have hcancel : (N : ℝ) * (a * x / N) = a * x := by field_simp [hN.ne']
    rw [hcancel, div_pow, mul_pow] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (N : ℝ) ^ N / a ^ N by positivity)
    have hlhs : (N : ℝ) ^ N / a ^ N * (a ^ N * x ^ N / (N : ℝ) ^ N) = x ^ N := by
      field_simp [hN.ne', ha.ne']
    rw [hlhs, ← div_pow] at h3
    exact h3

lemma abs_kernelTensorVec_le_local {v w₁ w₂ : ℝ} (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    (i : Fin 6) : |kernelTensorVec v w₁ w₂ i| ≤ 2 * (1 + v ^ 2) := by
  have hs2 : Real.sqrt 2 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hv1 : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
  fin_cases i <;> unfold kernelTensorVec <;> dsimp only
  · rw [abs_of_nonneg (sq_nonneg v)]; nlinarith [sq_nonneg v]
  · rw [abs_of_nonneg (sq_nonneg w₁)]
    have : w₁ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w₁]
    nlinarith [sq_nonneg v]
  · rw [abs_of_nonneg (sq_nonneg w₂)]
    have : w₂ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w₂]
    nlinarith [sq_nonneg v]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hvw : |v| * |w₁| ≤ |v| := mul_le_of_le_one_right (abs_nonneg v) hw1
    calc Real.sqrt 2 * (|v| * |w₁|) ≤ 2 * |v| :=
          mul_le_mul hs2 hvw (by positivity) (by norm_num)
      _ ≤ 2 * (1 + v ^ 2) := by linarith
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hvw : |v| * |w₂| ≤ |v| := mul_le_of_le_one_right (abs_nonneg v) hw2
    calc Real.sqrt 2 * (|v| * |w₂|) ≤ 2 * |v| :=
          mul_le_mul hs2 hvw (by positivity) (by norm_num)
      _ ≤ 2 * (1 + v ^ 2) := by linarith
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hww : |w₁| * |w₂| ≤ 1 := by nlinarith [abs_nonneg w₁, abs_nonneg w₂]
    calc Real.sqrt 2 * (|w₁| * |w₂|) ≤ 2 * 1 :=
          mul_le_mul hs2 hww (by positivity) (by norm_num)
      _ ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_nonneg v]

/-- Weighted frozen physical-space kernel `K^w_{ij}(Δ) = K^{froz}_{ij}(Δ) * w(u - κ r)`. -/
def cutNormalKernel (F a₁ a₂ b S : ℝ) (χ w : ℝ → ℝ) (i j : Fin 6) (Δ : E3) : ℝ :=
  if Δ 1 ^ 2 + Δ 2 ^ 2 = 0 then 0
  else
    let r := Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)
    let w₁ := Δ 1 / r
    let w₂ := Δ 2 / r
    let κ := bendForm a₁ a₂ b w₁ w₂
    let u := Δ 0 / r
    frozenNormalKernel F a₁ a₂ b S χ i j Δ * w (u - κ * r)

lemma cutNormalKernel_one (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (Δ : E3) :
    cutNormalKernel F a₁ a₂ b S χ (fun _ => 1) i j Δ =
      frozenNormalKernel F a₁ a₂ b S χ i j Δ := by
  unfold cutNormalKernel
  split_ifs with h
  · simp [frozenNormalKernel, h]
  · simp

lemma cutNormalKernel_zero (F a₁ a₂ b S : ℝ) (χ w : ℝ → ℝ) (i j : Fin 6) :
    cutNormalKernel F a₁ a₂ b S χ w i j 0 = 0 := by
  simp [cutNormalKernel]

lemma abs_cutNormalKernel_le {F a₁ a₂ b S : ℝ} {χ w : ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw)
    (hw : ∀ t, |w t| ≤ Mw) (i j : Fin 6) (Δ : E3) :
    |cutNormalKernel F a₁ a₂ b S χ w i j Δ| ≤
      Mw * |frozenNormalKernel F a₁ a₂ b S χ i j Δ| := by
  let _ := hMw
  unfold cutNormalKernel
  split_ifs with h
  · simp [frozenNormalKernel, h]
  · dsimp only
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)

lemma aestronglyMeasurable_cutNormalKernel {F κ_min a₁ a₂ b S : ℝ} (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {χ w : ℝ → ℝ} (hχ : Continuous χ) (hw : Continuous w) (i j : Fin 6) :
    AEStronglyMeasurable (cutNormalKernel F a₁ a₂ b S χ w i j) volume := by
  have hopen : IsOpen {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop : Continuous fun Δ : E3 => Δ 1 ^ 2 + Δ 2 ^ 2) continuous_const
  set U : Set E3 := {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0}
  have hr_c : ContinuousOn (fun Δ : E3 => Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) U := by fun_prop
  have hr_ne : ∀ Δ ∈ U, Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) ≠ 0 := fun Δ hΔ =>
    (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))).ne'
  have hw1_c : ContinuousOn (fun Δ : E3 => Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) U :=
    (by fun_prop : ContinuousOn (fun Δ : E3 => Δ 1) U).div hr_c hr_ne
  have hw2_c : ContinuousOn (fun Δ : E3 => Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) U :=
    (by fun_prop : ContinuousOn (fun Δ : E3 => Δ 2) U).div hr_c hr_ne
  have hu_c : ContinuousOn (fun Δ : E3 => Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) U :=
    (by fun_prop : ContinuousOn (fun Δ : E3 => Δ 0) U).div hr_c hr_ne
  have hκ_c : ContinuousOn (fun Δ : E3 => bendForm a₁ a₂ b
      (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))) U := by
    unfold bendForm
    exact ((continuousOn_const.mul (hw1_c.pow 2)).add
      ((continuousOn_const.mul hw1_c).mul hw2_c)).add (continuousOn_const.mul (hw2_c.pow 2))
  have hw_comp : ContinuousOn (fun Δ : E3 => w (Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) -
      bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
        (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))) U :=
    hw.comp_continuousOn (hu_c.sub (hκ_c.mul hr_c))
  have hchi_c : ContinuousOn (fun κ : ℝ => chiMoment F S χ κ) (Ioi 0) := by
    intro κ hκ
    have h2ne : ∀ p : Set.Ioi (0 : ℝ) × ℝ, 2 * (p.1 : ℝ) ≠ 0 := fun p =>
      mul_ne_zero two_ne_zero p.1.2.ne'
    have hjoint : Continuous (Function.uncurry fun (p : Set.Ioi (0 : ℝ)) (lam : ℝ) =>
        χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * (p : ℝ)))) :=
      ((hχ.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) h2ne))
    exact (continuousOn_iff_continuous_domRestrict.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := (volume : Measure ℝ)) hjoint (-S) S)) κ hκ
  have hκ_pos : ∀ x ∈ U, 0 < bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
      (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) := fun x hx => by
    have hrsq : 0 < x 1 ^ 2 + x 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx)
    set w₁ := x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    set w₂ := x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    have hw' : w₁ ^ 2 + w₂ ^ 2 = 1 := by
      dsimp only [w₁, w₂]; rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hrsq.le]; exact div_self hx
    set c : ℂ := ⟨w₁, w₂⟩
    have hcn : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]; simp [← sq, hw']
    have hc0 : c ≠ 0 := by intro h; simp [h] at hcn
    have hcos : Real.cos (Complex.arg c) = w₁ := by
      have := Complex.norm_mul_cos_arg c; rw [hcn, one_mul] at this; exact this
    have hsin : Real.sin (Complex.arg c) = w₂ := by
      have := Complex.norm_mul_sin_arg c; rw [hcn, one_mul] at this; exact this
    rw [← hcos, ← hsin]
    exact lt_of_lt_of_le hκmin (hbend (Complex.arg c))
  have hvec_c : ∀ (vfn : E3 → ℝ) (hv : ContinuousOn vfn U) (k : Fin 6),
      ContinuousOn (fun x : E3 => kernelTensorVec (vfn x)
        (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) k) U :=
    fun vfn hv k => by
      fin_cases k <;> unfold kernelTensorVec <;> dsimp only
      · exact hv.pow 2
      · exact hw1_c.pow 2
      · exact hw2_c.pow 2
      · exact continuousOn_const.mul (hv.mul hw1_c)
      · exact continuousOn_const.mul (hv.mul hw2_c)
      · exact continuousOn_const.mul (hw1_c.mul hw2_c)
  have hmain : ContinuousOn (fun x : E3 =>
      (chiMoment F S χ (bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
        (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))) /
        (bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
          (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) * (x 1 ^ 2 + x 2 ^ 2))) *
      Real.exp (-F * ((x 0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) ^ 2 /
        (2 * bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
          (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))) +
        bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
          (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) * (x 1 ^ 2 + x 2 ^ 2) / 2)) *
      kernelTensorVec (x 0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2) -
        bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
          (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) * Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
        (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) i *
      kernelTensorVec (x 0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2) +
        bendForm a₁ a₂ b (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
          (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) * Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
        (x 1 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) (x 2 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) j) U := by
    have hrsq_c : ContinuousOn (fun x : E3 => x 1 ^ 2 + x 2 ^ 2) U := by fun_prop
    refine ((((hchi_c.comp hκ_c fun x hx => hκ_pos x hx).div (hκ_c.mul hrsq_c) fun x hx =>
      mul_ne_zero (hκ_pos x hx).ne' hx).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (((hu_c.pow 2).div (continuousOn_const.mul hκ_c) fun x hx =>
          mul_ne_zero two_ne_zero (hκ_pos x hx).ne').add
          ((hκ_c.mul hrsq_c).div_const 2))))).mul
      (hvec_c _ (hu_c.sub (hκ_c.mul hr_c)) i)).mul (hvec_c _ (hu_c.add (hκ_c.mul hr_c)) j)
  have hK_c : ContinuousOn (frozenNormalKernel F a₁ a₂ b S χ i j) U :=
    hmain.congr fun x hx => by
      unfold frozenNormalKernel; exact ite_eq_right_iff.2 fun h0 => absurd h0 hx
  have hprod_c : ContinuousOn (cutNormalKernel F a₁ a₂ b S χ w i j) U :=
    (hK_c.mul hw_comp).congr fun x hx => by
      unfold cutNormalKernel
      simp only [ite_eq_right_iff.2 fun h0 => absurd h0 hx]
      rfl
  have hind : cutNormalKernel F a₁ a₂ b S χ w i j =
      U.indicator (cutNormalKernel F a₁ a₂ b S χ w i j) := by
    ext x; by_cases h : x ∈ U
    · exact (Set.indicator_of_mem h _).symm
    · have h0 : x 1 ^ 2 + x 2 ^ 2 = 0 := by simpa [U] using h
      simp [Set.indicator_of_notMem h, cutNormalKernel, h0]
  rw [hind]
  exact (aestronglyMeasurable_indicator_iff hopen.measurableSet).2
    (hprod_c.aestronglyMeasurable hopen.measurableSet)

theorem integrable_cutNormalKernel {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ w : ℝ → ℝ} (hχ : Continuous χ) (hw : Continuous w) {Mw : ℝ} (hMw : 0 ≤ Mw)
    (hwb : ∀ t, |w t| ≤ Mw) (i j : Fin 6) :
    Integrable (cutNormalKernel F a₁ a₂ b S χ w i j) := by
  have hK := integrable_frozenNormalKernel hF hκmin hS hbend hχ i j
  refine (hK.norm.const_mul Mw).mono'
    (aestronglyMeasurable_cutNormalKernel hκmin (fun θ => (hbend θ).1) hχ hw i j)
    (.of_forall fun Δ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_cutNormalKernel_le hMw hwb i j Δ

/-- Exact `μ`-integral factor inside the Fourier symbol of `cutNormalKernel`:
`∫_ℝ exp(-F μ² / (2κ)) w(μ) p_i(μ, θ) parabolicGaussFactor(F, κ, ξ, q, μ) dμ`. -/
def cutMuIntegral (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ) (i : Fin 6) (θ : ℝ) : ℂ :=
  let κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  let q := e₁ * Real.cos θ + e₂ * Real.sin θ
  ∫ μ : ℝ, ((Real.exp (-F * μ ^ 2 / (2 * κ)) * w μ *
      kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
    parabolicGaussFactor F κ ξ q μ

/-- Exact Fourier matrix symbol of `cutNormalKernel` for any bounded continuous even weight `w`. -/
def scatCutMatSym (F a₁ a₂ b S : ℝ) (χ w : ℝ → ℝ) (ξ e₁ e₂ : ℝ) (i j : Fin 6) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
      (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ *
      rayVec F a₁ a₂ b ξ e₁ e₂ θ j

/-- Exact Fourier operator symbol `u ↦ M_w(ζ) u` of `cutNormalKernel`. -/
def scatCutOpSym (F a₁ a₂ b S : ℝ) (χ w : ℝ → ℝ) (ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i => ∑ j : Fin 6, scatCutMatSym F a₁ a₂ b S χ w ξ e₁ e₂ i j * u j

lemma norm_exp_mul_parabolicGaussFactor {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ)
    (ξ q μ : ℝ) :
    ‖((Real.exp (-F * μ ^ 2 / (2 * κ)) : ℝ) : ℂ) * parabolicGaussFactor F κ ξ q μ‖ =
      Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
        Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
        Real.exp (-F * μ ^ 2 / (4 * κ)) := by
  have hz : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hsq : ‖parabolicGaussFactor F κ ξ q μ‖ =
      Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
        Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
        Real.exp (F * μ ^ 2 / (4 * κ)) := by
    have h := norm_sq_parabolicGaussFactor hF hκ ξ q μ
    have hrhs_nn : 0 ≤ Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
        Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
        Real.exp (F * μ ^ 2 / (4 * κ)) := by positivity
    have hsq' : ‖parabolicGaussFactor F κ ξ q μ‖ ^ 2 =
        (Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
          Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
          Real.exp (F * μ ^ 2 / (4 * κ))) ^ 2 := by
      rw [h, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      congr 1
      · congr 1; congr 1; ring
      · congr 1; ring
    have h1 := congrArg Real.sqrt hsq'
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hsq]
  have hexp : Real.exp (-F * μ ^ 2 / (2 * κ)) * Real.exp (F * μ ^ 2 / (4 * κ)) =
      Real.exp (-F * μ ^ 2 / (4 * κ)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hκ.ne']; ring
  calc Real.exp (-F * μ ^ 2 / (2 * κ)) *
        (Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
          Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
          Real.exp (F * μ ^ 2 / (4 * κ)))
      = Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
          Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
          (Real.exp (-F * μ ^ 2 / (2 * κ)) * Real.exp (F * μ ^ 2 / (4 * κ))) := by ring
    _ = _ := by rw [hexp]

private lemma integrable_cutMuIntegrand {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ} (hF : 0 < F)
    (hκmin : 0 < κ_min) {θ : ℝ} (hκ : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ} (hw : Continuous w) {Mw : ℝ} (hMw : 0 ≤ Mw) (hwb : ∀ t, |w t| ≤ Mw)
    (i : Fin 6) :
    Integrable (fun μ : ℝ =>
      ((Real.exp (-F * μ ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) * w μ *
          kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
        parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
          (e₁ * Real.cos θ + e₂ * Real.sin θ) μ) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ
  have hcont : Continuous (fun μ : ℝ =>
      ((Real.exp (-F * μ ^ 2 / (2 * κ)) * w μ *
          kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
        parabolicGaussFactor F κ ξ q μ) := by
    have hv : Continuous (fun μ : ℝ => kernelTensorVec μ (Real.cos θ) (Real.sin θ) i) := by
      fin_cases i <;> unfold kernelTensorVec <;> dsimp only <;> fun_prop
    have hg : Continuous (fun μ : ℝ => parabolicGaussFactor F κ ξ q μ) := by
      unfold parabolicGaussFactor; fun_prop
    exact (Complex.continuous_ofReal.comp
      (((Real.continuous_exp.comp (by fun_prop)).mul hw).mul hv)).mul hg
  set a : ℝ := F / (8 * κ)
  have ha : 0 < a := by positivity
  set C0 : ℝ := Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
      Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) * Mw * 2 * (1 + 1 / a)
  refine ((integrable_exp_neg_mul_sq ha).const_mul C0).mono' hcont.aestronglyMeasurable
    (.of_forall fun μ => ?_)
  have hrew : ((Real.exp (-F * μ ^ 2 / (2 * κ)) * w μ *
        kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
      parabolicGaussFactor F κ ξ q μ =
      ((w μ * kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
        (((Real.exp (-F * μ ^ 2 / (2 * κ)) : ℝ) : ℂ) * parabolicGaussFactor F κ ξ q μ) := by
    push_cast; ring
  rw [hrew, norm_mul, norm_exp_mul_parabolicGaussFactor hF hκp, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  have hv := abs_kernelTensorVec_le_local (v := μ) (Real.abs_cos_le_one θ)
    (Real.abs_sin_le_one θ) i
  have hexp : Real.exp (-F * μ ^ 2 / (4 * κ)) =
      Real.exp (-a * μ ^ 2) * Real.exp (-a * μ ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; field_simp [hκp.ne']; ring
  have hpoly : (1 + μ ^ 2) * Real.exp (-a * μ ^ 2) ≤ 1 + 1 / a := by
    have he1 : Real.exp (-a * μ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg μ])
    have hp := pow_le_exp_mul_local 1 ha (sq_nonneg μ)
    simp only [pow_one, Nat.cast_one] at hp
    have hinv : Real.exp (a * μ ^ 2) * Real.exp (-a * μ ^ 2) = 1 := by rw [← Real.exp_add]; simp
    have hu2 : μ ^ 2 * Real.exp (-a * μ ^ 2) ≤ 1 / a := by
      calc μ ^ 2 * Real.exp (-a * μ ^ 2)
          ≤ (1 / a * Real.exp (a * μ ^ 2)) * Real.exp (-a * μ ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = 1 / a := by rw [mul_assoc, hinv, mul_one]
    nlinarith
  have hprod : |w μ| * |kernelTensorVec μ (Real.cos θ) (Real.sin θ) i| ≤
      Mw * (2 * (1 + μ ^ 2)) := mul_le_mul (hwb μ) hv (abs_nonneg _) hMw
  rw [hexp]
  have hnn : 0 ≤ Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
      Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) := by positivity
  calc |w μ| * |kernelTensorVec μ (Real.cos θ) (Real.sin θ) i| *
        (Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
          Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
          (Real.exp (-a * μ ^ 2) * Real.exp (-a * μ ^ 2)))
      ≤ (Mw * (2 * (1 + μ ^ 2))) *
          (Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
            Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) *
            (Real.exp (-a * μ ^ 2) * Real.exp (-a * μ ^ 2))) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = Real.sqrt (Real.pi / (κ * ‖zParam F ξ‖)) *
          Real.exp (-(F * q ^ 2) / (4 * κ * ‖zParam F ξ‖ ^ 2)) * Mw * 2 *
          ((1 + μ ^ 2) * Real.exp (-a * μ ^ 2)) * Real.exp (-a * μ ^ 2) := by ring
    _ ≤ C0 * Real.exp (-a * μ ^ 2) := by
        dsimp only [C0]
        gcongr

private def polarGw (F a₁ a₂ b S ξ e₁ e₂ : ℝ) (χ w : ℝ → ℝ) (i j : Fin 6)
    (θ r u : ℝ) : ℂ :=
  let κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  let q := e₁ * Real.cos θ + e₂ * Real.sin θ
  ((chiMoment F S χ κ / κ *
    Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
    w (u - κ * r) *
    kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
    kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))

private lemma polarGw_shift_pi {F a₁ a₂ b S ξ e₁ e₂ : ℝ} {χ w : ℝ → ℝ}
    (hwe : ∀ t, w (-t) = w t) (i j : Fin 6) (θ r u : ℝ) :
    polarGw F a₁ a₂ b S ξ e₁ e₂ χ w i j (θ + Real.pi) (-r) (-u) =
      polarGw F a₁ a₂ b S ξ e₁ e₂ χ w i j θ r u := by
  unfold polarGw
  simp only [Real.cos_add_pi, Real.sin_add_pi]
  have hκ : bendForm a₁ a₂ b (-Real.cos θ) (-Real.sin θ) =
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
  have hq : e₁ * -Real.cos θ + e₂ * -Real.sin θ = -(e₁ * Real.cos θ + e₂ * Real.sin θ) := by ring
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  rw [hκ, hq]
  have h1 : -u - κ * -r = -(u - κ * r) := by ring
  have h2 : -u + κ * -r = -(u + κ * r) := by ring
  rw [h1, h2, hwe, kernelTensorVec_neg, kernelTensorVec_neg]
  congr 1
  · congr 1; simp only [neg_sq]
  · congr 1; push_cast; ring

private lemma polarGw_periodic (F a₁ a₂ b S ξ e₁ e₂ : ℝ) (χ w : ℝ → ℝ) (i j : Fin 6)
    (r u : ℝ) : Function.Periodic (fun θ => polarGw F a₁ a₂ b S ξ e₁ e₂ χ w i j θ r u)
      (2 * Real.pi) := by
  intro θ
  unfold polarGw
  simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma integral_parabolicTensorVec_mul_gauss_local {F a₁ a₂ b ξ e₁ e₂ μ θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (j : Fin 6) :
    ∫ s : ℝ, ((kernelTensorVec (μ + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s)
        (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
        parabolicGaussKernel F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
          (e₁ * Real.cos θ + e₂ * Real.sin θ) μ s =
      parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
        (e₁ * Real.cos θ + e₂ * Real.sin θ) μ *
        rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hrew : ∀ s : ℝ, ((kernelTensorVec (μ + 2 * κ * s) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) =
      parabolicTensorVec a₁ a₂ b μ θ s j := fun s =>
    (parabolicTensorVec_eq_kernelTensorVec a₁ a₂ b μ θ s j).symm
  simp_rw [hrew]
  fin_cases j
  · have h := integral_parabolicGauss_two hF hκ ξ q μ
    simp only [parabolicTensorVec, rayVec]; rw [h]; ring
  · have h := integral_parabolicGauss_zero hF hκ ξ q μ
    simp only [parabolicTensorVec, rayVec]; rw [integral_const_mul, h]; ring
  · have h := integral_parabolicGauss_zero hF hκ ξ q μ
    simp only [parabolicTensorVec, rayVec]; rw [integral_const_mul, h]; ring
  · have h := integral_parabolicGauss_one hF hκ ξ q μ
    simp only [parabolicTensorVec, rayVec]
    calc ∫ s : ℝ, ((Real.sqrt 2 : ℝ) : ℂ) * (((μ + 2 * κ * s) * Real.cos θ : ℝ) : ℂ) *
            parabolicGaussKernel F κ ξ q μ s
        = (((Real.sqrt 2 : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
            ∫ s : ℝ, (((μ + 2 * κ * s : ℝ) : ℂ) * parabolicGaussKernel F κ ξ q μ s) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun s => ?_); push_cast; ring
      _ = _ := by rw [h]; ring
  · have h := integral_parabolicGauss_one hF hκ ξ q μ
    simp only [parabolicTensorVec, rayVec]
    calc ∫ s : ℝ, ((Real.sqrt 2 : ℝ) : ℂ) * (((μ + 2 * κ * s) * Real.sin θ : ℝ) : ℂ) *
            parabolicGaussKernel F κ ξ q μ s
        = (((Real.sqrt 2 : ℝ) : ℂ) * (Real.sin θ : ℂ)) *
            ∫ s : ℝ, (((μ + 2 * κ * s : ℝ) : ℂ) * parabolicGaussKernel F κ ξ q μ s) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun s => ?_); push_cast; ring
      _ = _ := by rw [h]; ring
  · have h := integral_parabolicGauss_zero hF hκ ξ q μ
    simp only [parabolicTensorVec, rayVec]; rw [integral_const_mul, h]; ring

private lemma polarGw_unif_bound {F κ_min κ_max a₁ a₂ b S ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ w : ℝ → ℝ} (hχ : Continuous χ) (_hw : Continuous w) {Mw : ℝ} (hMw : 0 ≤ Mw)
    (hwb : ∀ t, |w t| ≤ Mw) (i j : Fin 6) :
    ∃ M_unif a_r a_u : ℝ, 0 ≤ M_unif ∧ 0 < a_r ∧ 0 < a_u ∧
      ∀ θ r u : ℝ, ‖polarGw F a₁ a₂ b S ξ e₁ e₂ χ w i j θ r u‖ ≤
        M_unif * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  set M_χ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  set a_r : ℝ := F * κ_min / 4
  set a_u : ℝ := F / (4 * κ_max)
  have har : 0 < a_r := by positivity
  have hau : 0 < a_u := by positivity
  set M_unif : ℝ := (M_χ / κ_min) * Mw * 48 * (1 + (2 / a_u) ^ 2 + (2 / a_r) ^ 2 * κ_max ^ 4)
  refine ⟨M_unif, a_r, a_u, by positivity, har, hau, fun θ r u => ?_⟩
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
  have hchi_bd := chiMoment_bounds hF hκmin hS (hbend θ).1 (hbend θ).2 hχ
  have hchi_le : |chiMoment F S χ κ| ≤ M_χ := by
    rw [abs_of_nonneg hchi_bd.1]; linarith [hchi_bd.2]
  unfold polarGw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hphase : ‖Complex.exp (Complex.I *
      ((ξ * (r * u) + (e₁ * Real.cos θ + e₂ * Real.sin θ) * r : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [hphase, mul_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hκp,
    abs_of_pos (Real.exp_pos _)]
  have hv1 := abs_kernelTensorVec_le_local (v := u - κ * r)
    (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) i
  have hv2 := abs_kernelTensorVec_le_local (v := u + κ * r)
    (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) j
  have hprod_v : (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) ≤
      48 * (1 + u ^ 4 + κ_max ^ 4 * r ^ 4) := by
    have h1 : (u - κ * r) ^ 2 ≤ 2 * (u ^ 2 + (κ * r) ^ 2) := by nlinarith [sq_nonneg (u + κ * r)]
    have h2 : (u + κ * r) ^ 2 ≤ 2 * (u ^ 2 + (κ * r) ^ 2) := by nlinarith [sq_nonneg (u - κ * r)]
    have h3 : (1 + 2 * (u ^ 2 + (κ * r) ^ 2)) ^ 2 ≤ 12 * (1 + u ^ 4 + (κ * r) ^ 4) := by
      have hid : 12 * (1 + u ^ 4 + (κ * r) ^ 4) - (1 + 2 * (u ^ 2 + (κ * r) ^ 2)) ^ 2 =
          4 * (u ^ 2 - (κ * r) ^ 2) ^ 2 + 4 * (u ^ 2 - 1 / 2) ^ 2 +
          4 * ((κ * r) ^ 2 - 1 / 2) ^ 2 + 9 := by ring
      have hp : 0 ≤ 4 * (u ^ 2 - (κ * r) ^ 2) ^ 2 + 4 * (u ^ 2 - 1 / 2) ^ 2 +
          4 * ((κ * r) ^ 2 - 1 / 2) ^ 2 + 9 := by positivity
      linarith
    have hκ4 : (κ * r) ^ 4 ≤ κ_max ^ 4 * r ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκp.le (hbend θ).2 4)
        (by positivity)
    nlinarith
  have hexp_le : Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ≤
      (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) *
        (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : u ^ 2 / (2 * κ_max) ≤ u ^ 2 / (2 * κ) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith [(hbend θ).2])
    have h2 : κ_min * r ^ 2 / 2 ≤ κ * r ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbend θ).1 (sq_nonneg r))
        (by norm_num)
    have heq1 : -a_r * r ^ 2 + -a_u * u ^ 2 + (-a_r * r ^ 2 + -a_u * u ^ 2) =
        -F * (u ^ 2 / (2 * κ_max) + κ_min * r ^ 2 / 2) := by
      dsimp only [a_r, a_u]; field_simp [hκmax.ne']; ring
    rw [heq1]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hF.le]
  have habs_poly : (1 + u ^ 4 + κ_max ^ 4 * r ^ 4) *
      (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤
      1 + (2 / a_u) ^ 2 + (2 / a_r) ^ 2 * κ_max ^ 4 := by
    have he1 : Real.exp (-a_r * r ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
    have he2 : Real.exp (-a_u * u ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
    have hu4 : u ^ 4 * Real.exp (-a_u * u ^ 2) ≤ (2 / a_u) ^ 2 := by
      have hp := pow_le_exp_mul_local 2 hau (sq_nonneg u)
      have hinv : Real.exp (a_u * u ^ 2) * Real.exp (-a_u * u ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc u ^ 4 * Real.exp (-a_u * u ^ 2) = (u ^ 2) ^ 2 * Real.exp (-a_u * u ^ 2) := by ring
        _ ≤ ((2 / a_u) ^ 2 * Real.exp (a_u * u ^ 2)) * Real.exp (-a_u * u ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (2 / a_u) ^ 2 := by rw [mul_assoc, hinv, mul_one]
    have hr4 : r ^ 4 * Real.exp (-a_r * r ^ 2) ≤ (2 / a_r) ^ 2 := by
      have hp := pow_le_exp_mul_local 2 har (sq_nonneg r)
      have hinv : Real.exp (a_r * r ^ 2) * Real.exp (-a_r * r ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc r ^ 4 * Real.exp (-a_r * r ^ 2) = (r ^ 2) ^ 2 * Real.exp (-a_r * r ^ 2) := by ring
        _ ≤ ((2 / a_r) ^ 2 * Real.exp (a_r * r ^ 2)) * Real.exp (-a_r * r ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (2 / a_r) ^ 2 := by rw [mul_assoc, hinv, mul_one]
    have t1 : Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2) ≤ 1 := by
      exact (mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)
    have t2 : u ^ 4 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤ (2 / a_u) ^ 2 := by
      calc _ = Real.exp (-a_r * r ^ 2) * (u ^ 4 * Real.exp (-a_u * u ^ 2)) := by ring
        _ ≤ 1 * (2 / a_u) ^ 2 := mul_le_mul he1 hu4 (by positivity) zero_le_one
        _ = (2 / a_u) ^ 2 := one_mul _
    have t3 : κ_max ^ 4 * r ^ 4 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤
        (2 / a_r) ^ 2 * κ_max ^ 4 := by
      calc _ = κ_max ^ 4 * (Real.exp (-a_u * u ^ 2) * (r ^ 4 * Real.exp (-a_r * r ^ 2))) := by ring
        _ ≤ κ_max ^ 4 * (1 * (2 / a_r) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul he2 hr4 (by positivity) zero_le_one) (by positivity)
        _ = (2 / a_r) ^ 2 * κ_max ^ 4 := by ring
    nlinarith
  have hdiv : |chiMoment F S χ κ| / κ ≤ M_χ / κ_min :=
    div_le_div₀ (by positivity) hchi_le hκmin (hbend θ).1
  have hv12 := (mul_le_mul hv1 hv2 (abs_nonneg _) (by positivity)).trans hprod_v
  have hstep1 : |chiMoment F S χ κ| / κ * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
      |w (u - κ * r)| * |kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i| *
      |kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j| ≤
      (M_χ / κ_min) *
        ((Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) *
          (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2))) *
        Mw * (48 * (1 + u ^ 4 + κ_max ^ 4 * r ^ 4)) := by
    have ha' := mul_le_mul hdiv hexp_le (Real.exp_pos _).le (by positivity)
    have hb' := mul_le_mul ha' (hwb (u - κ * r)) (abs_nonneg _) (by positivity)
    have hc' := mul_le_mul hb' hv12 (by positivity) (by positivity)
    linarith
  calc _ ≤ (M_χ / κ_min) * Mw * 48 *
        ((1 + u ^ 4 + κ_max ^ 4 * r ^ 4) *
          (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2))) *
        (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by linarith
    _ ≤ M_unif * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by
        dsimp only [M_unif]
        gcongr

private lemma polarGw_joint_cont {F κ_min κ_max a₁ a₂ b S ξ e₁ e₂ : ℝ} (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ w : ℝ → ℝ} (hχ : Continuous χ) (hw : Continuous w) (i j : Fin 6) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => polarGw F a₁ a₂ b S ξ e₁ e₂ χ w i j q.1.2 q.1.1 q.2) := by
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hchi_c : Continuous (fun θ : ℝ => chiMoment F S χ
      (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    have h2ne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
      fun p => mul_ne_zero two_ne_zero (lt_of_lt_of_le hκmin (hbend p.1).1).ne'
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        χ p.2 ^ 2 *
          Real.exp (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
      ((hχ.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (hbc.comp continuous_fst)) h2ne))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S
  have hκ_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2)) :=
    hbc.comp (continuous_snd.comp continuous_fst)
  have hκ_ne : ∀ q : (ℝ × ℝ) × ℝ, bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) ≠ 0 :=
    fun q => (lt_of_lt_of_le hκmin (hbend q.1.2).1).ne'
  have hvec_c : ∀ (s : ℝ) (k : Fin 6), Continuous (fun q : (ℝ × ℝ) × ℝ =>
      kernelTensorVec (q.2 + s * bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)
        (Real.cos q.1.2) (Real.sin q.1.2) k) := fun s k => by
    fin_cases k <;> (unfold kernelTensorVec bendForm; dsimp only; fun_prop)
  have hvec1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      kernelTensorVec (q.2 - bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)
        (Real.cos q.1.2) (Real.sin q.1.2) i) := by
    simpa [sub_eq_add_neg, neg_mul] using hvec_c (-1) i
  have hvec2 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      kernelTensorVec (q.2 + bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)
        (Real.cos q.1.2) (Real.sin q.1.2) j) := by
    simpa [one_mul] using hvec_c 1 j
  have hw_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      w (q.2 - bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)) :=
    hw.comp (continuous_snd.sub (hκ_c.mul (continuous_fst.comp continuous_fst)))
  have hexp_r : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Real.exp (-F * (q.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2)) +
        bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1 ^ 2 / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_snd.pow 2).div (continuous_const.mul hκ_c)
          fun q => mul_ne_zero two_ne_zero (hκ_ne q)).add
        ((hκ_c.mul ((continuous_fst.comp continuous_fst).pow 2)).div_const 2)))
  unfold polarGw
  exact (Complex.continuous_ofReal.comp
    (((((((hchi_c.comp (continuous_snd.comp continuous_fst)).div hκ_c hκ_ne).mul hexp_r).mul
      hw_c).mul hvec1).mul hvec2))).mul (Complex.continuous_exp.comp (by fun_prop))

/-- **Exact Fourier transform of `cutNormalKernel`**: for ANY bounded continuous even `w : ℝ → ℝ`,
`∫ Δ, cutNormalKernel ... w i j Δ * e^{2π i ⟨Δ, ν⟩} = scatCutMatSym ... w (2πν) i j`. -/
theorem fourier_cutNormalKernel {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ w : ℝ → ℝ} (hχ : Continuous χ) (hw : Continuous w) (hwe : ∀ t, w (-t) = w t)
    {Mw : ℝ} (hMw : 0 ≤ Mw) (hwb : ∀ t, |w t| ≤ Mw) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3,
      ((cutNormalKernel F a₁ a₂ b S χ w i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      scatCutMatSym F a₁ a₂ b S χ w (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        i j := by
  set ξ : ℝ := 2 * Real.pi * ν 0
  set e₁ : ℝ := 2 * Real.pi * ν 1
  set e₂ : ℝ := 2 * Real.pi * ν 2
  have hK_int := integrable_cutNormalKernel hF hκmin hS hbend hχ hw hMw hwb i j
  have hchar_cont : Continuous (fun Δ : E3 => (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hfull_int : Integrable (fun Δ : E3 =>
      ((cutNormalKernel F a₁ a₂ b S χ w i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) := by
    refine hK_int.norm.mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
        hchar_cont.aestronglyMeasurable) (.of_forall fun Δ => ?_)
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((cutNormalKernel F a₁ a₂ b S χ w i j (e3ToProd.symm q) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm q) ν) : ℂ)) :=
    volume_preserving_e3ToProd.symm.integrable_comp_of_integrable hfull_int
  have hstep1 : ∫ Δ : E3,
      ((cutNormalKernel F a₁ a₂ b S χ w i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      ∫ p : ℝ × ℝ, ∫ d₀ : ℝ,
        ((cutNormalKernel F a₁ a₂ b S χ w i j (e3ToProd.symm (d₀, p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, p)) ν) : ℂ) := by
    rw [← volume_preserving_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding]
    exact integral_prod_symm _ hprod_int
  rw [hstep1, ← integral_comp_polarCoord_symm]
  set G : ℝ → ℝ → ℝ → ℂ := polarGw F a₁ a₂ b S ξ e₁ e₂ χ w i j
  have hpolar_eq : ∀ p ∈ polarCoord.target,
      p.1 • ∫ d₀ : ℝ,
        ((cutNormalKernel F a₁ a₂ b S χ w i j (e3ToProd.symm (d₀, polarCoord.symm p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm p)) ν) : ℂ) =
      ∫ u : ℝ, G p.2 p.1 u := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp only at hr ⊢
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set q := e₁ * Real.cos θ + e₂ * Real.sin θ
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; linear_combination r ^ 2 * this
    have hmul := Measure.integral_comp_mul_left (fun d₀ : ℝ =>
      ((cutNormalKernel F a₁ a₂ b S χ w i j
          (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ)) r
    rw [abs_of_pos (inv_pos.2 hr)] at hmul
    have hr_cancel : r • ∫ d₀ : ℝ,
        ((cutNormalKernel F a₁ a₂ b S χ w i j
            (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ) =
        r ^ 2 • ∫ u : ℝ,
          ((cutNormalKernel F a₁ a₂ b S χ w i j
              (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) := by
      rw [hmul, smul_smul]; congr 1; field_simp [hr.ne']
    rw [hr_cancel, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have he := e3ToProd_symm_apply (r * u) (polarCoord.symm (r, θ))
    have he1 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 1 = r * Real.cos θ := by
      rw [he.2.1, polarCoord_symm_apply]
    have he2 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 2 = r * Real.sin θ := by
      rw [he.2.2, polarCoord_symm_apply]
    have hinner_val : inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν =
        (r * u) * ν 0 + (r * Real.cos θ) * ν 1 + (r * Real.sin θ) * ν 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, he.1, he1, he2]; ring
    have hchar_eq : (Real.fourierChar
        (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) =
        Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ)) := by
      rw [hinner_val, Real.fourierChar_apply]
      congr 1; dsimp only [ξ, e₁, e₂, q]; push_cast; ring
    have hK_val : cutNormalKernel F a₁ a₂ b S χ w i j
        (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) =
        (chiMoment F S χ κ / (κ * r ^ 2)) *
          Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j *
          w (u - κ * r) := by
      unfold cutNormalKernel frozenNormalKernel
      simp only [he.1, he1, he2, hsq, Real.sqrt_sq hr.le,
        (pow_pos hr 2).ne', ↓reduceIte, mul_div_cancel_left₀ _ hr.ne']
      rfl
    dsimp only
    rw [hK_val, hchar_eq, Complex.real_smul]
    dsimp only [G, polarGw]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 1; congr 1; dsimp only [κ]; field_simp [hr.ne']
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq, polarCoord_target]
  obtain ⟨M_unif, a_r, a_u, hMunif, har, hau, hG_bd⟩ :=
    polarGw_unif_bound (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hS hbend hχ hw hMw hwb i j
  have hG_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => G q.1.2 q.1.1 q.2) :=
    polarGw_joint_cont (F := F) (S := S) (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hκmin hbend hχ hw i j
  have hG_ru_int : ∀ θ : ℝ, Integrable (fun p : ℝ × ℝ => G θ p.1 p.2) := by
    intro θ
    have hcont : Continuous (fun p : ℝ × ℝ => G θ p.1 p.2) :=
      Continuous.comp (f := fun p : ℝ × ℝ => ((p.1, θ), p.2)) hG_cont
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    refine (((integrable_exp_neg_mul_sq har).mul_prod
      (integrable_exp_neg_mul_sq hau)).const_mul M_unif).mono' hcont.aestronglyMeasurable
      (.of_forall fun ⟨r, u⟩ => hG_bd θ r u)
  have hG_u_int : ∀ θ r : ℝ, Integrable (fun u : ℝ => G θ r u) := fun θ r => by
    have hcont : Continuous (fun u : ℝ => G θ r u) :=
      Continuous.comp (f := fun u : ℝ => ((r, θ), u)) hG_cont
        (continuous_const.prodMk continuous_id)
    refine (((integrable_exp_neg_mul_sq hau).const_mul (Real.exp (-a_r * r ^ 2))).const_mul
      M_unif).mono' hcont.aestronglyMeasurable (.of_forall fun u => by
        simpa [mul_assoc] using hG_bd θ r u)
  have hF_int_all : IntegrableOn (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u)
      (univ ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u) :=
      hG_cont.stronglyMeasurable.integral_prod_right
    have hr_int : IntegrableOn (fun r : ℝ =>
        (M_unif * ∫ u : ℝ, Real.exp (-a_u * u ^ 2)) * Real.exp (-a_r * r ^ 2)) univ volume :=
      ((integrable_exp_neg_mul_sq har).const_mul _).integrableOn
    have hθ_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        (M_unif * ∫ u : ℝ, Real.exp (-a_u * u ^ 2)) * Real.exp (-a_r * p.1 ^ 2))
        (univ ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using hr_int.mul_prod hθ_int
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ⟨r, θ⟩ => ?_)
    calc ‖∫ u : ℝ, G θ r u‖ ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) :=
          integral_mono (hG_u_int θ r).norm
            (((integrable_exp_neg_mul_sq hau).const_mul _).const_mul _) (hG_bd θ r)
      _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u * u ^ 2)) * Real.exp (-a_r * r ^ 2) := by
          rw [integral_const_mul, integral_const_mul]; ring
  have hF_pos_int : IntegrableOn (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    hF_int_all.mono_set (Set.prod_mono (subset_univ _) subset_rfl)
  have hF_neg_int : IntegrableOn (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u)
      (Iio (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    hF_int_all.mono_set (Set.prod_mono (subset_univ _) subset_rfl)
  -- Fold `r > 0` and `r < 0` using `(θ, r, u) ↦ (θ + π, -r, -u)`
  set H : ℝ → ℝ → ℂ := fun θ r => ∫ u : ℝ, G θ r u
  have hH_per : ∀ r : ℝ, Function.Periodic (fun θ => H θ r) (2 * Real.pi) := fun r θ => by
    dsimp only [H]
    exact integral_congr_ae (.of_forall fun u => polarGw_periodic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hH_symm : ∀ θ r : ℝ, H (θ + Real.pi) (-r) = H θ r := fun θ r => by
    dsimp only [H]
    rw [← MeasureTheory.integral_neg_eq_self (fun u => G (θ + Real.pi) (-r) u)]
    exact integral_congr_ae (.of_forall fun u => polarGw_shift_pi hwe i j θ r u)
  have hpos_eq : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, H p.2 p.1 =
      ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, H θ r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hneg_eq : ∫ p in Iio (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, H p.2 p.1 =
      ∫ r in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, H θ r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    have hneg_r : ∫ r in Iio (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, H θ r =
        ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, H θ (-r) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self
          (Set.indicator (Iio 0) (fun r => ∫ θ in Ioo (-Real.pi) Real.pi, H θ r))]
      refine integral_congr_ae (.of_forall fun r => ?_)
      by_cases hr : 0 < r
      · have hneg : -r < 0 := by linarith
        simp [Set.indicator_of_mem (Set.mem_Ioi.2 hr), Set.indicator_of_mem (Set.mem_Iio.2 hneg)]
      · have hnot : ¬ (-r < 0) := by linarith
        simp [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
          Set.indicator_of_notMem (show -r ∉ Iio (0 : ℝ) from hnot)]
    rw [hneg_r]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper := (hH_per (-r)).intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper
    rw [hper]
    have hsh := intervalIntegral.integral_comp_add_right (fun θ => H θ (-r)) Real.pi
      (a := -Real.pi) (b := Real.pi)
    rw [show -Real.pi + Real.pi = 0 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsh
    rw [← hsh]
    exact intervalIntegral.integral_congr fun θ _ => hH_symm θ r
  have hall_eq : ∫ p in (univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi, H p.2 p.1 =
      (2 : ℂ) * ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, H p.2 p.1 := by
    have hdisj : Disjoint (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
        (Iio (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
      Set.disjoint_left.2 fun ⟨x, _⟩ hx1 hx2 => lt_asymm hx1.1 hx2.1
    have hsum := setIntegral_union hdisj (measurableSet_Iio.prod measurableSet_Ioo)
      hF_pos_int hF_neg_int
    have hae_set : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∪
        (Iio (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) =ᵐ[volume]
        ((univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      have hnull : volume (({(0 : ℝ)} : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      refine MeasureTheory.ae_eq_set.2 ⟨?_, ?_⟩
      · have : ((Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∪
            (Iio (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) \
            ((univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi) = ∅ := by
          ext ⟨x, y⟩; simp; tauto
        rw [this, measure_empty]
      · refine measure_mono_null (fun ⟨x, y⟩ ⟨⟨_, hy⟩, hnot⟩ => ?_) hnull
        refine ⟨?_, hy⟩
        by_contra hx
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · exact hnot (Or.inr ⟨hlt, hy⟩)
        · exact hnot (Or.inl ⟨hgt, hy⟩)
    rw [← setIntegral_congr_set hae_set, hsum, hpos_eq, hneg_eq, two_mul]
  -- Evaluate the full `(θ, r, u)` integral via shear `(s, μ) ↦ (s, μ + κ s)`
  have hinner_eval : ∀ θ : ℝ,
      ∫ r : ℝ, H θ r =
        ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
          bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) : ℝ) : ℂ) *
        cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ *
        rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
    intro θ
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set q := e₁ * Real.cos θ + e₂ * Real.sin θ
    have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
    -- Shift inner `u = μ + κ r` then swap `(r, μ)`
    have hshift : ∀ r : ℝ, H θ r = ∫ μ : ℝ, G θ r (μ + κ * r) := fun r =>
      (integral_add_right_eq_self (fun u => G θ r u) (κ * r)).symm
    simp_rw [hshift]
    have hprod_shear : Integrable (fun p : ℝ × ℝ => G θ p.1 (p.2 + κ * p.1)) := by
      have hcont_s : Continuous (fun p : ℝ × ℝ => G θ p.1 (p.2 + κ * p.1)) :=
        Continuous.comp (f := fun p : ℝ × ℝ => ((p.1, θ), p.2 + κ * p.1)) hG_cont
          ((continuous_fst.prodMk continuous_const).prodMk
            (continuous_snd.add (continuous_const.mul continuous_fst)))
      rw [Measure.volume_eq_prod, integrable_prod_iff hcont_s.aestronglyMeasurable]
      refine ⟨.of_forall fun r => (hG_u_int θ r).comp_add_right (κ * r), ?_⟩
      have hbase := (integrable_prod_iff (hG_ru_int θ).aestronglyMeasurable).1
        (Measure.volume_eq_prod ℝ ℝ ▸ hG_ru_int θ)
      refine hbase.2.congr (.of_forall fun r => ?_)
      exact (integral_add_right_eq_self (fun u => ‖G θ r u‖) (κ * r)).symm
    rw [integral_integral_swap hprod_shear]
    have hμ_eq : ∀ μ : ℝ,
        ∫ s : ℝ, G θ s (μ + κ * s) =
          ((chiMoment F S χ κ / κ : ℝ) : ℂ) *
            (((Real.exp (-F * μ ^ 2 / (2 * κ)) * w μ *
                kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
              parabolicGaussFactor F κ ξ q μ) *
            rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
      intro μ
      have hpt : ∀ s : ℝ, G θ s (μ + κ * s) =
          (((chiMoment F S χ κ / κ : ℝ) : ℂ) *
            ((Real.exp (-F * μ ^ 2 / (2 * κ)) * w μ *
                kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ)) *
            (((kernelTensorVec (μ + 2 * κ * s) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
              parabolicGaussKernel F κ ξ q μ s) := by
        intro s
        dsimp only [G, polarGw]
        have h1 : μ + κ * s - κ * s = μ := by ring
        have h2 : μ + κ * s + κ * s = μ + 2 * κ * s := by ring
        rw [h1, h2]
        have hexp : ((Real.exp (-F * ((μ + κ * s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((ξ * (s * (μ + κ * s)) + q * s : ℝ) : ℂ)) =
            ((Real.exp (-F * μ ^ 2 / (2 * κ)) : ℝ) : ℂ) *
              parabolicGaussKernel F κ ξ q μ s := by
          unfold parabolicGaussKernel
          rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zParam]
            field_simp [hκp.ne']; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zParam]
            ring
        calc ((chiMoment F S χ κ / κ *
                Real.exp (-F * ((μ + κ * s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2)) *
                w μ * kernelTensorVec μ (Real.cos θ) (Real.sin θ) i *
                kernelTensorVec (μ + 2 * κ * s) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((ξ * (s * (μ + κ * s)) + q * s : ℝ) : ℂ))
            = (((chiMoment F S χ κ / κ : ℝ) : ℂ) *
                ((w μ * kernelTensorVec μ (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
                ((kernelTensorVec (μ + 2 * κ * s) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ)) *
              (((Real.exp (-F * ((μ + κ * s) ^ 2 / (2 * κ) + κ * s ^ 2 / 2)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((ξ * (s * (μ + κ * s)) + q * s : ℝ) : ℂ))) := by
              push_cast; ring
          _ = _ := by rw [hexp]; push_cast; ring
      rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
        integral_parabolicTensorVec_mul_gauss_local hF hκp j]
      ring
    simp_rw [hμ_eq, integral_mul_const, integral_const_mul]
    rfl
  -- Combine `hall_eq` and `hinner_eval`
  have hall_eval : ∫ p in (univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi, H p.2 p.1 =
      (2 : ℂ) * scatCutMatSym F a₁ a₂ b S χ w ξ e₁ e₂ i j := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    simp_rw [Measure.restrict_univ, hinner_eval]
    have h2 : (2 : ℂ) * scatCutMatSym F a₁ a₂ b S χ w ξ e₁ e₂ i j =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) : ℝ) : ℂ) *
            cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ *
            rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
      unfold scatCutMatSym
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hκne : bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≠ 0 :=
        (lt_of_lt_of_le hκmin (hbend θ).1).ne'
      have hc : (2 : ℂ) * ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) =
          ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
        congr 1; field_simp [hκne]
      calc (2 : ℂ) * (((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
            cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ * rayVec F a₁ a₂ b ξ e₁ e₂ θ j)
          = ((2 : ℂ) * ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ)) *
            cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ * rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by ring
        _ = _ := by rw [hc]
    rw [h2]
    have hper : Function.Periodic (fun θ : ℝ =>
        ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
          bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) : ℝ) : ℂ) *
          cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ *
          rayVec F a₁ a₂ b ξ e₁ e₂ θ j) (2 * Real.pi) := by
      intro θ
      have h1 : cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i (θ + 2 * Real.pi) =
          cutMuIntegral F a₁ a₂ b ξ e₁ e₂ w i θ := by
        unfold cutMuIntegral; simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have h2' : rayVec F a₁ a₂ b ξ e₁ e₂ (θ + 2 * Real.pi) j =
          rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
        fin_cases j <;> unfold rayVec <;> simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp only [Real.cos_add_two_pi, Real.sin_add_two_pi, h1, h2']
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hp := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
    exact hp
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  exact mul_left_cancel₀ h2ne (hall_eq.symm.trans hall_eval)

/-- At `w ≡ 1`, `scatCutMatSym` equals `scatNormalMatSym` identically on `ℝ³`. -/
theorem scatCutMatSym_one_eq {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (ξ e₁ e₂ : ℝ) (i j : Fin 6) :
    scatCutMatSym F a₁ a₂ b S χ (fun _ => 1) ξ e₁ e₂ i j =
      scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) i j := by
  set ν : E3 := WithLp.toLp 2 ![ξ / (2 * Real.pi), e₁ / (2 * Real.pi), e₂ / (2 * Real.pi)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h0 : 2 * Real.pi * ν 0 = ξ := by simp [ν]; field_simp [hpi]
  have h1 : 2 * Real.pi * ν 1 = e₁ := by simp [ν]; field_simp [hpi]
  have h2 : 2 * Real.pi * ν 2 = e₂ := by simp [ν]; field_simp [hpi]
  have hcut := fourier_cutNormalKernel (w := fun _ => 1) hF hκmin hS hbend hχ continuous_const
    (fun _ => rfl) zero_le_one (fun _ => by norm_num) i j ν
  have hfroz := fourier_frozenNormalKernel hF hκmin hS hbend hχ i j ν
  simp_rw [cutNormalKernel_one] at hcut
  rw [h0, h1, h2] at hcut hfroz
  exact hcut.symm.trans hfroz

/-- Linearity of `scatCutMatSym` in the weight: `M_froz - M_{ψ²} = M_{1 - ψ²}`. -/
theorem scatNormalMatSym_sub_cut {F κ_min κ_max a₁ a₂ b S ε : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (ξ e₁ e₂ : ℝ) (i j : Fin 6) :
    scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) i j -
        scatCutMatSym F a₁ a₂ b S χ (fun μ => psiCut ε μ ^ 2) ξ e₁ e₂ i j =
      scatCutMatSym F a₁ a₂ b S χ (psiDiff ε) ξ e₁ e₂ i j := by
  set ν : E3 := WithLp.toLp 2 ![ξ / (2 * Real.pi), e₁ / (2 * Real.pi), e₂ / (2 * Real.pi)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h0 : 2 * Real.pi * ν 0 = ξ := by simp [ν]; field_simp [hpi]
  have h1 : 2 * Real.pi * ν 1 = e₁ := by simp [ν]; field_simp [hpi]
  have h2 : 2 * Real.pi * ν 2 = e₂ := by simp [ν]; field_simp [hpi]
  have hψc : Continuous (fun μ => psiCut ε μ ^ 2) := (contDiff_psiCut hε).continuous.pow 2
  have hdc : Continuous (psiDiff ε) := (contDiff_psiDiff hε).continuous
  have hf1 := fourier_frozenNormalKernel hF hκmin hS hbend hχ i j ν
  have hf2 := fourier_cutNormalKernel hF hκmin hS hbend hχ hψc (fun t => by simp [psiCut_even])
    zero_le_one (fun t => by rw [abs_of_nonneg (psiCut_sq_nonneg _ _)]; exact psiCut_sq_le_one _ _)
    i j ν
  have hf3 := fourier_cutNormalKernel hF hκmin hS hbend hχ hdc (psiDiff_even ε)
    zero_le_one (fun t => by rw [abs_of_nonneg (psiDiff_nonneg _ _)]; exact psiDiff_le_one _ _)
    i j ν
  rw [h0, h1, h2] at hf1 hf2 hf3
  rw [← hf1, ← hf2, ← hf3]
  have hchar : Continuous (fun Δ : E3 => (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hint1 : Integrable (fun Δ : E3 =>
      ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) := by
    have hk := integrable_frozenNormalKernel hF hκmin hS hbend hχ i j
    refine hk.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hk.aestronglyMeasurable).mul hchar.aestronglyMeasurable) (.of_forall fun Δ => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one])
  have hint2 : Integrable (fun Δ : E3 =>
      ((cutNormalKernel F a₁ a₂ b S χ (fun μ => psiCut ε μ ^ 2) i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) := by
    have hk := integrable_cutNormalKernel hF hκmin hS hbend hχ hψc zero_le_one
      (fun t => by rw [abs_of_nonneg (psiCut_sq_nonneg _ _)]; exact psiCut_sq_le_one _ _) i j
    refine hk.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hk.aestronglyMeasurable).mul hchar.aestronglyMeasurable) (.of_forall fun Δ => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one])
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae (.of_forall fun Δ => ?_)
  dsimp only
  unfold cutNormalKernel psiDiff
  split_ifs with h
  · simp [frozenNormalKernel, h]
  · dsimp only; push_cast; ring


end MathlibExt.Analysis.Scattering.ScatCutKernelFourier3D
