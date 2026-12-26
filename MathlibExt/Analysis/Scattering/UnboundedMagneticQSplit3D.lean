/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

/-!
# Lemma U1(i) for the high frequencies of `A`, with decay (q step of Theorem A, rung Q6b)

`habU1_tail`: for `k₀ ≤ K`, `τ ≥ 8`, any frame and Schwartz `u, v`,

`τ |∫ (A_{≤2^K} − A_{≤2^{k₀}}) u conj v| ≤ C · tailW s a k₀ · (‖A‖₃ + D_s(A)^{1/3}) X(u)^½ X(v)^½`,

with `tailW s a k₀ = r₁^{k₀} + r₂^{k₀} + 2^{-s k₀} → 0` geometrically (`r₁ = 2^{1-2a-s}`, `r₂ = 2^{1/3-s}`).
Same split as `habU1_full` (H:l.927-937): the high-modulation terms only see
`‖A_{≤2^K} − A_{≤2^{k₀}}‖₃ ≤ 2 W 2^{-s k₀} D^{1/3}`; the low–low term is the sum of the dyadic
pieces `k ∈ [k₀, K)` of `habU1i_slob`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQSplit3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The geometric tail: `r₁^{k₀}(1−r₁)⁻¹ + r₂^{k₀}(1−r₂)⁻¹`. -/
def dyTail (s a : ℝ) (k₀ : ℕ) : ℝ :=
  ((2 : ℝ) ^ (1 - 2 * a - s)) ^ k₀ * (1 - (2 : ℝ) ^ (1 - 2 * a - s))⁻¹ +
    ((2 : ℝ) ^ (1 / 3 - s)) ^ k₀ * (1 - (2 : ℝ) ^ (1 / 3 - s))⁻¹

theorem geom_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k₀ K : ℕ) :
    ∑ k ∈ Finset.Ico k₀ K, r ^ (k + 1) ≤ r ^ k₀ * (1 - r)⁻¹ := by
  rcases le_or_gt k₀ K with h | h
  · rw [Finset.sum_Ico_eq_sum_range]
    have : ∑ k ∈ Finset.range (K - k₀), r ^ (k₀ + k + 1) =
        r ^ k₀ * ∑ k ∈ Finset.range (K - k₀), r ^ (k + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (geom_sum_succ_le hr0 hr1 _) (pow_nonneg hr0 _)
  · rw [Finset.Ico_eq_empty_of_le h.le, Finset.sum_empty]
    exact mul_nonneg (pow_nonneg hr0 _) (inv_nonneg.2 (by linarith))

theorem sum_dyadic_tail_le {s a : ℝ} (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (k₀ K : ℕ) :
    ∑ k ∈ Finset.Ico k₀ K, (((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) *
      ((2 : ℝ) ^ (k + 1)) ^ (-s) ≤ dyTail s a k₀ := by
  have hr : ∀ e : ℝ, e < 0 → 0 ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e < 1 := fun e he =>
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he⟩
  have hk : ∀ k : ℕ, (((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) *
      ((2 : ℝ) ^ (k + 1)) ^ (-s) =
      ((2 : ℝ) ^ (1 - 2 * a - s)) ^ (k + 1) + ((2 : ℝ) ^ (1 / 3 - s)) ^ (k + 1) := by
    intro k
    have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    rw [add_mul, ← Real.rpow_add hp, ← Real.rpow_add hp, two_pow_rpow, two_pow_rpow]
    ring_nf
  simp_rw [hk]
  rw [Finset.sum_add_distrib, dyTail]
  obtain ⟨a0, a1⟩ := hr (1 - 2 * a - s) (by linarith)
  obtain ⟨b0, b1⟩ := hr (1 / 3 - s) (by linarith)
  exact add_le_add (geom_tail_le a0 a1 k₀ K) (geom_tail_le b0 b1 k₀ K)

theorem dyTail_nonneg {s a : ℝ} (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (k₀ : ℕ) :
    0 ≤ dyTail s a k₀ := by
  have hr : ∀ e : ℝ, e < 0 → (2 : ℝ) ^ e < 1 := fun e he =>
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have := hr (1 - 2 * a - s) (by linarith)
  have := hr (1 / 3 - s) (by linarith)
  unfold dyTail
  have : 0 ≤ (1 - (2 : ℝ) ^ (1 - 2 * a - s))⁻¹ := inv_nonneg.2 (by linarith)
  have : 0 ≤ (1 - (2 : ℝ) ^ (1 / 3 - s))⁻¹ := inv_nonneg.2 (by linarith)
  positivity

/-- `A_{≤2^K} − A_{≤2^{k₀}}` is the sum of the dyadic pieces `k ∈ [k₀, K)`. -/
theorem lpLow_sub_eq_pieces (A : R3 → ℂ) (hA : Integrable A) {k₀ K : ℕ} (hk : k₀ ≤ K) :
    lpLow ((2 : ℝ) ^ K) A - lpLow ((2 : ℝ) ^ k₀) A =
      ∑ k ∈ Finset.Ico k₀ K, 𝓕⁻ (pieceH A k) := by
  rw [lpLow_eq_pieces A hA K, lpLow_eq_pieces A hA k₀, Finset.sum_Ico_eq_sub _ hk]
  abel

/-- **Low–low tail.** The dyadic pieces `k ∈ [k₀, K)` of `habU1i_slob`. -/
theorem habU1i_tail {a s τ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (hτ8 : 8 ≤ τ) (F : HabFrame) {A : R3 → ℂ}
    (hA : Integrable A) (hD : slobD s A ≠ ⊤) {k₀ K : ℕ} (hk : k₀ ≤ K) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, (lpLow ((2 : ℝ) ^ K) A x - lpLow ((2 : ℝ) ^ k₀) A x) *
        habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x * conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      ENNReal.ofReal (u1C a) * ENNReal.ofReal (dyTail s a k₀) *
        (kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * slobD s A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  set f := habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set g := habLowPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set XX := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set U := ENNReal.ofReal (u1C a)
  set Wd := kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  set D3 := slobD s A ^ (1 / 3 : ℝ)
  have hf := memLp_habLowPart τ F u
  have hg := memLp_habLowPart τ F v
  have hpc : ∀ k, Integrable (pieceH A k) := fun k =>
    integrable_piece (by positivity : (0 : ℝ) < 2 ^ (k + 1)) dBump hA
  have hs0 : -1 < s := by linarith
  have hWd : Wd ≠ ⊤ := by
    have : kerW s (𝓕⁻ (dBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  have hD3 : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hpcB : ∀ k : ℕ, ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ (pieceH A k) x * f x * conj (g x)‖ₑ ≤
      U * ENNReal.ofReal ((((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) +
        ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ (-s)) * (Wd * D3) * XX := by
    intro k
    set N : ℝ := (2 : ℝ) ^ (k + 1)
    have hN : 0 < N := by positivity
    have hPN : eLpNorm (𝓕⁻ (pieceH A k)) 3 volume ≤ Wd * ENNReal.ofReal (N ^ (-s)) * D3 :=
      eLpNorm_lpPiece_le hs0 hs1 hN hA
    have hsupp : ∀ ξ, 2 * N < ‖ξ‖ → pieceH A k ξ = 0 := fun ξ hξ => by
      simp only [pieceH]
      rw [dBumpF_eq_zero, zero_mul]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, le_inv_mul_iff₀ hN]
      linarith
    have hne : eLpNorm (𝓕⁻ (pieceH A k)) 3 volume ≠ ⊤ :=
      (hPN.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hWd.lt_top ENNReal.ofReal_lt_top)
        hD3.lt_top)).ne
    refine (habU1i_uncond ha14 ha3 hτ8 hN F (hpc k) hsupp hne u v).trans ?_
    rw [ENNReal.ofReal_mul' (by positivity)]
    calc _ = U * ENNReal.ofReal (N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
          eLpNorm (𝓕⁻ (pieceH A k)) 3 volume * XX := by simp only [U, u1C, XX]; ring
      _ ≤ U * ENNReal.ofReal (N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
          (Wd * ENNReal.ofReal (N ^ (-s)) * D3) * XX := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
  set w : ℕ → ℝ := fun k => (((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) +
    ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ (-s)
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have hwG : ∑ k ∈ Finset.Ico k₀ K, ENNReal.ofReal (w k) ≤ ENNReal.ofReal (dyTail s a k₀) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw0 k]
    exact ENNReal.ofReal_le_ofReal (sum_dyadic_tail_le h1 h2 k₀ K)
  set pT : ℕ → ℂ := fun k => ∫ x, 𝓕⁻ (pieceH A k) x * f x * conj (g x)
  have hsplit : ∫ x, (lpLow ((2 : ℝ) ^ K) A x - lpLow ((2 : ℝ) ^ k₀) A x) * f x * conj (g x) =
      ∑ k ∈ Finset.Ico k₀ K, pT k := by
    have h := congrFun (lpLow_sub_eq_pieces A hA hk)
    simp only [Pi.sub_apply, Finset.sum_apply] at h
    simp only [h, Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => integrable_triple (hpc k) hf hg]
  rw [hsplit]
  calc ENNReal.ofReal τ * ‖∑ k ∈ Finset.Ico k₀ K, pT k‖ₑ
      ≤ ENNReal.ofReal τ * ∑ k ∈ Finset.Ico k₀ K, ‖pT k‖ₑ := by
        gcongr; exact eNorm_sum_le _ _
    _ = ∑ k ∈ Finset.Ico k₀ K, ENNReal.ofReal τ * ‖pT k‖ₑ := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Ico k₀ K, U * ENNReal.ofReal (w k) * (Wd * D3) * XX :=
        Finset.sum_le_sum fun k _ => hpcB k
    _ = U * (∑ k ∈ Finset.Ico k₀ K, ENNReal.ofReal (w k)) * (Wd * D3) * XX := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ ≤ U * ENNReal.ofReal (dyTail s a k₀) * (Wd * D3) * XX := by gcongr

/-- `‖A_{≤2^K} − A_{≤2^{k₀}}‖₃ ≤ 2 W 2^{-s k₀} D^{1/3}` for `k₀ ≤ K`. -/
theorem eLpNorm_lpLow_sub_le {s : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) (hs : 0 ≤ s) {A : R3 → ℂ}
    (hA : Integrable A) {k₀ K : ℕ} (hk : k₀ ≤ K) :
    eLpNorm (lpLow ((2 : ℝ) ^ K) A - lpLow ((2 : ℝ) ^ k₀) A) 3 volume ≤
      2 * (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ)) := by
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hk0 : (0 : ℝ) < 2 ^ k₀ := by positivity
  have hmono : ((2 : ℝ) ^ K) ^ (-s) ≤ ((2 : ℝ) ^ k₀) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hk0 (pow_le_pow_right₀ (by norm_num) hk) (by linarith)
  have hAm := hA.aestronglyMeasurable
  have e1 : lpLow ((2 : ℝ) ^ K) A - lpLow ((2 : ℝ) ^ k₀) A =
      (A - lpLow ((2 : ℝ) ^ k₀) A) - (A - lpLow ((2 : ℝ) ^ K) A) := by abel
  rw [e1, two_mul]
  refine (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans ?_
  refine add_le_add (eLpNorm_sub_lpLow_le hs0 hs1 hk0 hA) ((eLpNorm_sub_lpLow_le hs0 hs1 hK hA).trans ?_)
  gcongr

/-- **Q6b, high part: Lemma U1(i) for `A_{≤2^K} − A_{≤2^{k₀}}`, with decay in `k₀`.**
`τ |∫ (A_{≤2^K} − A_{≤2^{k₀}}) u conj v| ≤ C (dyTail s a k₀ + 2^{-s k₀}) D_s(A)^{1/3} X(u)^½ X(v)^½`,
uniformly in `K ≥ k₀`, `τ ≥ 8`, the frame, `u`, `v`. -/
theorem habU1_tail {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      slobD s A ≠ ⊤ → ∀ {k₀ K : ℕ}, k₀ ≤ K → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, (lpLow ((2 : ℝ) ^ K) A x - lpLow ((2 : ℝ) ^ k₀) A x) * u x *
          conj (v x)‖ₑ ≤
        C * ENNReal.ofReal (dyTail s a k₀ + ((2 : ℝ) ^ k₀) ^ (-s)) * slobD s A ^ (1 / 3 : ℝ) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set W := kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  set Wd := kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  have hs0 : -1 < s := by linarith
  have hW : W ≠ ⊤ := by
    have : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  have hWd : Wd ≠ ⊤ := by
    have : kerW s (𝓕⁻ (dBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  refine ⟨ENNReal.ofReal (u1C a) * Wd + S5 * 2 * W * (C13 + L), ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWd, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (by norm_num)) hW)
      (ENNReal.add_ne_top.2 ⟨hC13, habLowConst_ne_top⟩)
  intro τ hτ8 F A hA hD k₀ K hk u v
  have hτ : 0 < τ := by linarith
  set B := lpLow ((2 : ℝ) ^ K) A - lpLow ((2 : ℝ) ^ k₀) A
  set ul := habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set uh := habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set vl := habLowPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set vh := habHighPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set Xu := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Xv := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set D3 := slobD s A ^ (1 / 3 : ℝ)
  set E := ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ (-s))
  set T := ENNReal.ofReal (dyTail s a k₀)
  have hD3 : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hk0 : (0 : ℝ) < 2 ^ k₀ := by positivity
  have hBm : AEStronglyMeasurable B volume :=
    ((continuous_lpLow hK hA).sub (continuous_lpLow hk0 hA)).aestronglyMeasurable
  have hB3 : eLpNorm B 3 volume ≤ 2 * (W * E * D3) :=
    eLpNorm_lpLow_sub_le hs0 hs1 (by linarith) hA hk
  have hB3f : eLpNorm B 3 volume ≠ ⊤ :=
    (hB3.trans_lt (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hW.lt_top ENNReal.ofReal_lt_top) hD3.lt_top))).ne
  have hS := measurableSet_habLow τ F
  have fu := habPiece_facts hτ F hS subset_rfl (𝓕 u : 𝓢(R3, ℂ))
  have huh2 : eLpNorm uh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 u : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hvh2 : eLpNorm vh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 v : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have huhm : AEStronglyMeasurable uh volume := (continuous_habHighPart τ F u).aestronglyMeasurable
  have hvhm : AEStronglyMeasurable vh volume := (continuous_habHighPart τ F v).aestronglyMeasurable
  have hv6 : eLpNorm (⇑v) 6 volume ≠ ⊤ := (v.memLp 6).eLpNorm_ne_top
  have hBi : Integrable B :=
    (integrable_lpLow hK hA).sub (integrable_lpLow hk0 hA)
  have I1 : Integrable (fun x => B x * uh x * conj (v x)) :=
    integrable_mul_conj_of' hBm hB3f huhm huh2 v.continuous.aestronglyMeasurable hv6
  have I2 : Integrable (fun x => B x * ul x * conj (vh x)) :=
    integrable_mul_conj_of hBm hB3f fu.1 (ne_top_of_le_ne_top (habK_ne_top _ _) fu.2.1)
      hvhm hvh2
  have I3 : Integrable (fun x => B x * ul x * conj (vl x)) :=
    integrable_mul_conj_of hBm hB3f fu.1 (ne_top_of_le_ne_top (habK_ne_top _ _) fu.2.1)
      (memLp_habLowPart τ F v).aestronglyMeasurable (memLp_habLowPart τ F v).eLpNorm_ne_top
  have hsplit : ∫ x, B x * u x * conj (v x) = (∫ x, B x * uh x * conj (v x)) +
      (∫ x, B x * ul x * conj (vh x)) + (∫ x, B x * ul x * conj (vl x)) := by
    have I12 : Integrable (fun x => B x * uh x * conj (v x) + B x * ul x * conj (vh x)) :=
      I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have eu := habLowPart_add_habHighPart τ F u x
    have ev := habLowPart_add_habHighPart τ F v x
    dsimp only
    rw [← eu, ← ev, map_add]
    ring
  have huh : eLpNorm uh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu :=
    rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F u)
  have hvh : eLpNorm vh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv :=
    rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F v)
  have T1 : ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ ≤
      S5 * 2 * W * C13 * (E * D3) * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * (eLpNorm B 3 volume * eLpNorm (⇑v) 6 volume * eLpNorm uh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le hBm huhm v.continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal τ * ((2 * (W * E * D3)) * (C13 * Xv) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu)) := by
          gcongr
          exact h13 hτ F v
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * 2 * W * C13 *
            (E * D3) * (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T2 : ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ ≤
      S5 * 2 * W * L * (E * D3) * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ
        ≤ ENNReal.ofReal τ * (eLpNorm B 3 volume * eLpNorm ul 6 volume * eLpNorm vh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le' hBm fu.1 hvhm
      _ ≤ ENNReal.ofReal τ * ((2 * (W * E * D3)) * (L * Xu) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv)) := by
          gcongr
          exact eLpNorm_habLowPart_six_le hτ F u
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * 2 * W * L *
            (E * D3) * (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T3 := habU1i_tail ha14 ha3 h1 h2 hs1 hτ8 F hA hD hk u v
  have hTE : ENNReal.ofReal (dyTail s a k₀ + ((2 : ℝ) ^ k₀) ^ (-s)) = T + E :=
    ENNReal.ofReal_add (dyTail_nonneg h1 h2 k₀) (by positivity)
  show ENNReal.ofReal τ * ‖∫ x, B x * u x * conj (v x)‖ₑ ≤ _
  rw [hsplit, hTE]
  calc ENNReal.ofReal τ * ‖(∫ x, B x * uh x * conj (v x)) + (∫ x, B x * ul x * conj (vh x)) +
        (∫ x, B x * ul x * conj (vl x))‖ₑ
      ≤ ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vl x)‖ₑ := by
        rw [← mul_add, ← mul_add]
        gcongr
        exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
    _ ≤ S5 * 2 * W * C13 * (E * D3) * (Xu * Xv) + S5 * 2 * W * L * (E * D3) * (Xu * Xv) +
        ENNReal.ofReal (u1C a) * T * (Wd * D3) * (Xu * Xv) := add_le_add (add_le_add T1 T2) T3
    _ ≤ (S5 * 2 * W * C13 * (E * D3) * (Xu * Xv) + S5 * 2 * W * L * (E * D3) * (Xu * Xv) +
        ENNReal.ofReal (u1C a) * T * (Wd * D3) * (Xu * Xv)) +
        (ENNReal.ofReal (u1C a) * Wd * E * D3 * (Xu * Xv) +
          S5 * 2 * W * (C13 + L) * T * D3 * (Xu * Xv)) := le_self_add
    _ = _ := by ring

/-! ### Q6b, low part: a bounded multiplier and Bernstein -/

/-- Plancherel for a Schwartz function, `ℝ≥0∞` form. -/
theorem lintegral_enorm_sq_schwartz (u : 𝓢(R3, ℂ)) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
  have h2 : ∀ f : R3 → ℂ, MemLp f 2 → ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) :=
    fun f hf => by
      rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun _ => by positivity)]
      congr 1; funext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h2 _ (u.memLp 2), h2 _ ((𝓕 u : 𝓢(R3, ℂ)).memLp 2), SchwartzMap.fourier_coe,
    integral_norm_sq_fourier_eq u.integrable (u.memLp 2)]

/-- **A bounded multiplier**: `τ |∫ f u conj v| ≤ M X(u)^½ X(v)^½` when `‖f‖ ≤ M` everywhere. -/
theorem enorm_pair_le_of_bdd {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {f : R3 → ℂ}
    {M : ℝ≥0∞} (hM : ∀ x, ‖f x‖ₑ ≤ M) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, f x * u x * conj (v x)‖ₑ ≤
      M * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  set a := ∫⁻ x, ‖u x‖ₑ ^ 2
  set b := ∫⁻ x, ‖v x‖ₑ ^ 2
  have hum : AEMeasurable (fun x => ‖u x‖ₑ) volume := u.continuous.eNorm.aemeasurable
  have hvm : AEMeasurable (fun x => ‖v x‖ₑ) volume := v.continuous.eNorm.aemeasurable
  have hCS : ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hum hvm
    simpa [a, b, ENNReal.rpow_two] using this
  have h1 : ‖∫ x, f x * u x * conj (v x)‖ₑ ≤ M * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ x, ‖f x * u x * conj (v x)‖ₑ ≤ ∫⁻ x, M * (‖u x‖ₑ * ‖v x‖ₑ) := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj, mul_assoc]
          gcongr; exact hM x
      _ = M * ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ :=
          lintegral_const_mul _ (u.continuous.eNorm.measurable.mul v.continuous.eNorm.measurable)
      _ ≤ _ := by gcongr
  have hua : ENNReal.ofReal τ * a ≤ habX τ F (1 / 2) u := by
    rw [show a = _ from lintegral_enorm_sq_schwartz u]
    exact ofReal_mul_lintegral_fourier_sq_le_habX τ F u
  have hvb : ENNReal.ofReal τ * b ≤ habX τ F (1 / 2) v := by
    rw [show b = _ from lintegral_enorm_sq_schwartz v]
    exact ofReal_mul_lintegral_fourier_sq_le_habX τ F v
  have hτ' : ENNReal.ofReal τ = ENNReal.ofReal τ ^ (1 / 2 : ℝ) * ENNReal.ofReal τ ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add _ _ (by simp [hτ]) ENNReal.ofReal_ne_top]; norm_num
  calc ENNReal.ofReal τ * ‖∫ x, f x * u x * conj (v x)‖ₑ
      ≤ ENNReal.ofReal τ * (M * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))) := by gcongr
    _ = M * ((ENNReal.ofReal τ * a) ^ (1 / 2 : ℝ) * (ENNReal.ofReal τ * b) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        nth_rewrite 1 [hτ']; ring
    _ ≤ _ := by gcongr

/-- **Bernstein**: `|A_{≤N}(x)| ≤ |B(0,2N)|^½ ‖𝓕A‖₂`. -/
theorem enorm_lpLow_le {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) (x : R3) :
    ‖lpLow N A x‖ₑ ≤ volume (Metric.closedBall (0 : R3) (2 * N)) ^ (1 / 2 : ℝ) *
      (∫⁻ ξ, ‖𝓕 A ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  set S := Metric.closedBall (0 : R3) (2 * N)
  set g : R3 → ℂ := fun ξ => bumpF (N⁻¹ • ξ) * 𝓕 A ξ
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have h0 : ‖lpLow N A x‖ₑ ≤ ∫⁻ ξ, ‖g ξ‖ₑ := by
    have h := norm_fourierInv_le (H := g) x
    rw [lpLow, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    by_cases hg : Integrable g
    · rw [ofReal_integral_norm_eq_lintegral_eNorm hg]
    · have hgm : AEStronglyMeasurable g volume :=
        ((contDiff_bumpF.continuous.comp (continuous_const_smul _)).mul
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ hA)).aestronglyMeasurable
      rw [integral_undef (fun h => hg ((integrable_norm_iff hgm).1 h)), ENNReal.ofReal_zero]
      exact bot_le
  have hFc : Continuous (𝓕 A) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hA
  have hpt : ∀ ξ, ‖g ξ‖ₑ ≤ S.indicator (fun ξ => ‖𝓕 A ξ‖ₑ) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, eNorm_mul]
      calc ‖bumpF (N⁻¹ • ξ)‖ₑ * ‖𝓕 A ξ‖ₑ ≤ 1 * ‖𝓕 A ξ‖ₑ := by
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (norm_bumpF_le _)
        _ = _ := one_mul _
    · rw [Set.indicator_of_notMem hξ]
      have h2 : 2 ≤ ‖N⁻¹ • ξ‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, le_inv_mul_iff₀ hN]
        simp only [S, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
        linarith
      simp [g, bumpF_eq_zero h2]
  have hFm : AEMeasurable (fun ξ => ‖𝓕 A ξ‖ₑ) (volume.restrict S) :=
    hFc.eNorm.aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hFm
  calc ‖lpLow N A x‖ₑ ≤ ∫⁻ ξ, ‖g ξ‖ₑ := h0
    _ ≤ ∫⁻ ξ, S.indicator (fun ξ => ‖𝓕 A ξ‖ₑ) ξ := lintegral_mono hpt
    _ = ∫⁻ ξ in S, 1 * ‖𝓕 A ξ‖ₑ := by rw [lintegral_indicator hS]; simp
    _ ≤ _ := hH
    _ ≤ _ := by
        simp only [lintegral_const, Measure.restrict_apply_univ, ENNReal.rpow_two, one_pow, one_mul]
        gcongr
        exact Measure.restrict_le_self

/-- **Q6b, low part**: `τ |∫ A_{≤N} u conj v| ≤ |B(0,2N)|^½ ‖𝓕A‖₂ X(u)^½ X(v)^½`. -/
theorem habU1_low {τ N : ℝ} (hτ : 0 < τ) (hN : 0 < N) (F : HabFrame) {A : R3 → ℂ}
    (hA : Integrable A) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, lpLow N A x * u x * conj (v x)‖ₑ ≤
      volume (Metric.closedBall (0 : R3) (2 * N)) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ, ‖𝓕 A ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
  enorm_pair_le_of_bdd hτ F (enorm_lpLow_le hN hA) u v

end MathlibExt.Analysis.Scattering.UnboundedMagneticQSplit3D
