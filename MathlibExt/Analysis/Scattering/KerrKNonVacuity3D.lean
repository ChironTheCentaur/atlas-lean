/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellNonVacuity3D
public import MathlibExt.Analysis.Scattering.KerrKUniform3D

/-!
# Kerr Maxwell, increasing stability in `k`: non-vacuity at every admissible `k` (rung R5)

Theorem K's non-vacuity (`kerrNonVacuousK`) holds for `k² ∈ ℤ + ½` with sizes `ρ₀, r₀` chosen after
`k`. Here it is restated for the hypothesis of Theorem K_k (`KerrStabThmKk`): for every `k > 0` with
`KGap k` (which includes the Legendre intervals `[m − ½, m + ½]`, `m = 4ᵃ(8b + 7)`), and with
`ρ₀, r₀ ∈ (0, r₁]` chosen **before** `k` (using `ck k ≤ 14`, `ck_le_fourteen`), every `δ > 0` has a
pair `q ≠ q′` in `𝒦(a, M)` with `δ`-close data (`kerrNonVacuousKk`).

The pair is the one of `kerrNonVacuousK`: `q = 0`, `q′ = tφ`, `t = min 1 (δ / (7π(B + 1)))`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-- **Non-vacuity of Theorem K_k's hypothesis with `q ≠ q′`**: for every radius `r₁ > 0` there are
sizes `ρ₀, r₀ ∈ (0, r₁]`, chosen before `k`, such that for every `k > 0` with `KGap k` and every
`δ > 0` some pair of distinct coefficients in `𝒦(a, M)` has `δ`-close tangential-curl data. -/
def KerrNonVacuousKk : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ r₁ : ℝ, 0 < r₁ →
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ k : ℝ, 0 < k → KGap k → ∀ δ : ℝ, 0 < δ →
        ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧ KDataClose k ρ₀ r₀ δ q q'

theorem kerrNonVacuousKk : KerrNonVacuousKk := by
  intro a ha ha2 M hM r₁ hr₁
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  obtain ⟨φ, hφ, hφ0⟩ := exists_kClass_ne_zero a M ha ha2 hM
  have hCW := CW_nonneg
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  have hL : 0 ≤ (14 : ℝ) * (16 * CW * |M|) := by positivity
  obtain ⟨K1, hK1d⟩ : ∃ K1, K1 = 64 * (14 * (16 * CW * |M|)) * chiSizeK a * Cd ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2d⟩ : ∃ K2, K2 = 16 * (14 * (16 * CW * |M|)) * Cd ^ 3 := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1d]; positivity
  have hK2 : 0 ≤ K2 := by rw [hK2d]; positivity
  obtain ⟨ρ₀, hρd⟩ : ∃ ρ₀, ρ₀ = min r₁ (min 1 (min (1 / (K1 + 1)) (r₁ / (K2 + 1)))) := ⟨_, rfl⟩
  have hρr : ρ₀ ≤ r₁ := hρd ▸ min_le_left _ _
  have hρ1 : ρ₀ ≤ 1 := hρd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ₀ ≤ 1 / (K1 + 1) :=
    hρd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ₀ ≤ r₁ / (K2 + 1) :=
    hρd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ0 : 0 < ρ₀ := by rw [hρd]; positivity
  -- the smallness condition and the radius, at `t = 1`
  have hsm : 14 * (16 * CW * |M|) * chiSizeK a * (Cd * ρ₀) ^ 2 ≤ 1 / 64 := by
    have h1 : K1 * ρ₀ ≤ 1 := by
      calc K1 * ρ₀ ≤ K1 * (1 / (K1 + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h2 : ρ₀ ^ 2 ≤ ρ₀ := by nlinarith
    have e : 14 * (16 * CW * |M|) * chiSizeK a * (Cd * ρ₀) ^ 2 = K1 * ρ₀ ^ 2 / 64 := by
      rw [hK1d]; ring
    rw [e]
    have : K1 * ρ₀ ^ 2 ≤ K1 * ρ₀ := mul_le_mul_of_nonneg_left h2 hK1
    linarith
  obtain ⟨B, hBd⟩ : ∃ B, B = K2 * ρ₀ ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hBr : B ≤ r₁ := by
    have h3 : ρ₀ ^ 3 ≤ ρ₀ := by nlinarith [pow_le_one₀ hρ0.le hρ1 (n := 2)]
    calc B = K2 * ρ₀ ^ 3 := hBd
      _ ≤ K2 * ρ₀ := mul_le_mul_of_nonneg_left h3 hK2
      _ ≤ K2 * (r₁ / (K2 + 1)) := by gcongr
      _ ≤ r₁ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨ρ₀, r₁, hρ0, hρr, hr₁, le_rfl, fun k hk hk2 δ hδ => ?_⟩
  have hck := ck_le_fourteen hk2
  have hck0 := (ck_pos k).le
  obtain ⟨t, htd⟩ : ∃ t, t = min 1 (δ / (7 * π * (B + 1))) := ⟨_, rfl⟩
  have ht1 : t ≤ 1 := htd ▸ min_le_left _ _
  have ht2 : t ≤ δ / (7 * π * (B + 1)) := htd ▸ min_le_right _ _
  have ht0 : 0 < t := by rw [htd]; have := Real.pi_pos; positivity
  have htB : t * B ≤ δ / (7 * π) := by
    have hπ := Real.pi_pos
    calc t * B ≤ δ / (7 * π * (B + 1)) * B := by gcongr
      _ = δ / (7 * π) * (B / (B + 1)) := by field_simp
      _ ≤ δ / (7 * π) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ / (7 * π) := mul_one _
  have hqt : KClass a (|t| * M) (fun x => t * φ x) := kClass_const_mul hφ t
  refine ⟨fun _ => 0, fun x => t * φ x, kClass_zero a M,
    kClass_mono hqt (by positivity) (by rw [abs_of_pos ht0]; nlinarith), ?_, ?_⟩
  · intro h
    apply hφ0
    funext x
    have hx := congrFun h x
    have : t * φ x = 0 := hx.symm
    simpa [ht0.ne'] using this
  · intro v hv hvρ
    obtain ⟨d, rfl, hr, hχ, hV, hqn⟩ := exists_kFwdData_gap ha ha2 hqt hk hk2 hv.1
    have hm := hCd v ρ₀ hv.1 hvρ
    have hm0 : 0 ≤ dataSizeK a v :=
      Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
    have hΛ : 16 * CW * |(|t| * M)| = t * (16 * CW * |M|) := by
      rw [abs_mul, abs_abs, abs_of_pos ht0]; ring
    rw [hΛ] at hqn
    have hsmall : ck d.k * (t * (16 * CW * |M|)) * chiSizeK a * dataSizeK a v ^ 2 ≤ 1 / 64 := by
      calc ck d.k * (t * (16 * CW * |M|)) * chiSizeK a * dataSizeK a v ^ 2
          ≤ 14 * (1 * (16 * CW * |M|)) * chiSizeK a * (Cd * ρ₀) ^ 2 := by
            gcongr
        _ ≤ 1 / 64 := by rw [one_mul]; exact hsm
    have hrad : 16 * ck d.k * (t * (16 * CW * |M|)) * dataSizeK a v ^ 3 ≤ t * B := by
      rw [hBd, hK2d]
      have : 16 * ck d.k * (t * (16 * CW * |M|)) * dataSizeK a v ^ 3 =
          t * (16 * (ck d.k * (16 * CW * |M|)) * dataSizeK a v ^ 3) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      calc 16 * (ck d.k * (16 * CW * |M|)) * dataSizeK a v ^ 3
          ≤ 16 * (14 * (16 * CW * |M|)) * (Cd * ρ₀) ^ 3 := by gcongr
        _ = 16 * (14 * (16 * CW * |M|)) * Cd ^ 3 * ρ₀ ^ 3 := by ring
    have hr0 : 16 * ck d.k * (t * (16 * CW * |M|)) * dataSizeK a v ^ 3 ≤ r₁ :=
      hrad.trans ((mul_le_of_le_one_left hB0 ht1).trans hBr)
    obtain ⟨w, hw, hsol⟩ := exists_isSmallSolK_wfunK_of_rep ha hr hv hχ hV hqn hsmall hr0
    refine ⟨v, v + wfunK w, isSmallSolK_zero hr₁.le hv, hsol, ?_⟩
    have e : (fun x => v x - (v + wfunK w) x) = fun y l => -wfunK w y l := by
      funext x l
      change v x l - (v x l + wfunK w x l) = -wfunK w x l
      ring
    rw [e]
    refine (tanCurlSq_neg_wfunK_le w).trans ?_
    have hw' : ‖w‖ ≤ δ / (7 * π) := hw.trans (hrad.trans htB)
    have hπ := Real.pi_pos
    have hwn : 0 ≤ ‖w‖ := norm_nonneg _
    have h7 : 7 * π * ‖w‖ ≤ δ := by
      have := mul_le_mul_of_nonneg_left hw' (by positivity : (0 : ℝ) ≤ 7 * π)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith [mul_nonneg hπ.le hwn]

/-- The hypotheses of Theorem K_k (`KerrStabThmKk`) in its own order: whatever `r₁` and `c₀ > 0`,
some `ρ₀, r₀ ≤ r₁` (chosen before `c₀` and `k`) give, at every `k > 0` with `KGap k`, a `δ > 0`
with `δ (1 + k)²⁰ ≤ c₀` and a pair `q ≠ q′` in `𝒦(a, M)` with `δ`-close data. -/
theorem kerrStabThmKk_hyp_nonempty {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {M : ℝ} (hM : 0 < M)
    {r₁ : ℝ} (hr₁ : 0 < r₁) : ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∀ k : ℝ, 0 < k → KGap k → ∃ δ : ℝ, 0 < δ ∧ δ * (1 + k) ^ 20 ≤ c₀ ∧
        ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧ KDataClose k ρ₀ r₀ δ q q' := by
  obtain ⟨ρ₀, r₀, h1, h2, h3, h4, h⟩ := kerrNonVacuousKk a ha ha2 M hM r₁ hr₁
  refine ⟨ρ₀, r₀, h1, h2, h3, h4, fun c₀ hc₀ k hk hk2 => ?_⟩
  have hp : 0 < (1 + k) ^ 20 := by positivity
  refine ⟨c₀ / (1 + k) ^ 20, by positivity, by rw [div_mul_cancel₀ _ hp.ne'], ?_⟩
  exact h k hk hk2 _ (by positivity)

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
