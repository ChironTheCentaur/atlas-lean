/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MathlibExt.Analysis.Fourier.RadialGaussianDensity

/-!
# CKMRV interpolation from generating series

This module is the kernel-free, dimension-general last step of the Cohn–Kumar–Miller–Radchenko–
Viazovska interpolation proof. It reduces `CKMRV n k₀` (for any `n ≥ 1` and `k₀ ≥ 1`) to the
two properties of the generating functions that the modular-form kernels are built to deliver.

For radial Schwartz families `a, b : Set.Ici k₀ → RadialSchwartz n` with polynomial seminorm
growth, the generating series at `τ` with `Im τ > 0` is the Schwartz function
`genSeries a b τ = ∑ₖ e^{2πikτ} a_k + ∑ₖ 2πiτ√(2k) e^{2πikτ} b_k`.
These are exactly the sample sequences of the complex Gaussian `x ↦ e^{πiτ‖x‖²}` at the radii
`√(2k)`, so the generating series is the interpolation formula applied to that Gaussian.

`GeneratingData n k₀ ε` packages Fourier `ε`-eigenfamilies `a, b` together with
* the **sampling identities**: for `Im τ` above some height `c`, at every radius `√(2m)`
  (`m ≥ k₀`) the series has the value `e^{2πimτ}` and radial derivative `2πiτ√(2m) e^{2πimτ}`
  of the Gaussian, and
* the **`S`-functional equation** on the imaginary axis: for every `t > 0`,
  `genSeries(it) + ε t^{-n/2} genSeries(i/t) = g_t + ε t^{-n/2} g_{1/t}`, where `g_t` is the
  real Gaussian `x ↦ e^{-πt‖x‖²}` (so the right side is `g_t + ε ĝ_t`).

## Main results

* `coeff_eq_zero_of_tsum_qExp_eq_zero`: uniqueness of `q`-expansions with polynomially bounded
  coefficients on a half-plane `{Im τ > c}`.
* `GeneratingData.toEigenInterpBasis`: the sampling identities force the Kronecker interpolation
  properties `a_k(√(2m)) = δ_{km}`, `a_k' = 0`, `b_k = 0`, `b_k'(√(2m)) = δ_{km}`.
* `ckmrv_of_generatingData`: `+1` and `-1` generating data give `CKMRV n k₀`.

Nothing here depends on the dimension beyond `n ≥ 1`, so it serves dimension `8` (`k₀ = 1`)
and dimension `24` (`k₀ = 2`) alike.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real FourierTransform SchwartzMap

namespace MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpReduction
open MathlibExt.Analysis.Fourier.RadialGaussianDensity

/-! ### Section 1: `q`-weights and their rapid decrease -/

section QWeights

variable {k₀ : ℕ}

/-- The `q`-power `e^{2πikτ}`. -/
noncomputable def qExp (τ : ℂ) (k : ℕ) : ℂ :=
  cexp (2 * π * I * (k : ℂ) * τ)

theorem norm_qExp (τ : ℂ) (k : ℕ) : ‖qExp τ k‖ = Real.exp (-(2 * π * k * τ.im)) := by
  rw [qExp, Complex.norm_exp]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, natCast_re, natCast_im,
    re_ofNat, im_ofNat]
  ring

/-- A polynomially bounded multiple of a rapidly decreasing sequence is rapidly decreasing. -/
theorem rapidlyDecreasing_polyBounded_mul {α β : Set.Ici k₀ → ℂ} {C : ℝ} {N : ℕ}
    (hα : ∀ k : Set.Ici k₀, ‖α k‖ ≤ C * (k.1 : ℝ) ^ N)
    (hβ : RapidlyDecreasing β) :
    RapidlyDecreasing (fun k => α k * β k) := by
  intro m
  have h := (hβ (m + N)).const_mul C
  rw [mul_zero] at h
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  rw [norm_mul, pow_add]
  calc (k.1 : ℝ) ^ m * (‖α k‖ * ‖β k‖)
      ≤ (k.1 : ℝ) ^ m * ((C * (k.1 : ℝ) ^ N) * ‖β k‖) := by gcongr; exact hα k
    _ = C * ((k.1 : ℝ) ^ m * (k.1 : ℝ) ^ N * ‖β k‖) := by ring

/-- For `Im τ > 0` the `q`-powers `k ↦ e^{2πikτ}` are rapidly decreasing. -/
theorem rapidlyDecreasing_qExp {τ : ℂ} (hτ : 0 < τ.im) :
    RapidlyDecreasing (fun k : Set.Ici k₀ => qExp τ k.1) := by
  intro m
  set a : ℝ := 2 * π * τ.im with ha_def
  have ha : 0 < a := by positivity
  have hval : Tendsto (fun k : Set.Ici k₀ => (k.1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_Ici_atTop.mp tendsto_id)
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (hval.const_mul_atTop ha)).const_mul (a ^ m)⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr fun k => ?_
  simp only [Function.comp_apply, norm_qExp, mul_pow]
  rw [← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero m ha.ne')]
  congr 2
  rw [ha_def]; ring

/-- The radial-derivative weight `2πiτ√(2k) e^{2πikτ}` of the Gaussian `e^{πiτ‖x‖²}`. -/
noncomputable def dExp (τ : ℂ) (k : ℕ) : ℂ :=
  2 * π * I * τ * (Real.sqrt (2 * (k : ℝ)) : ℂ) * qExp τ k

private lemma sqrt_two_mul_le (k : ℕ) : Real.sqrt (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · simp [h0]
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast h0
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith

/-- For `Im τ > 0` the derivative weights are rapidly decreasing. -/
theorem rapidlyDecreasing_dExp {τ : ℂ} (hτ : 0 < τ.im) :
    RapidlyDecreasing (fun k : Set.Ici k₀ => dExp τ k.1) := by
  refine rapidlyDecreasing_polyBounded_mul (C := 4 * π * ‖τ‖) (N := 1)
    (fun k => ?_) (rapidlyDecreasing_qExp hτ)
  have hs := sqrt_two_mul_le k.1
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _), pow_one]
  calc 2 * π * ‖τ‖ * Real.sqrt (2 * (k.1 : ℝ))
      ≤ 2 * π * ‖τ‖ * (2 * (k.1 : ℝ)) := by gcongr
    _ = 4 * π * ‖τ‖ * (k.1 : ℝ) := by ring

end QWeights

/-! ### Section 2: Uniqueness of `q`-expansions on a half-plane -/

section Uniqueness

variable {k₀ : ℕ}

private lemma integral_cexp_int (d : ℤ) :
    ∫ x in (0 : ℝ)..1, cexp (2 * π * I * (d : ℂ) * (x : ℂ)) = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · simp [hd]
  · have hc : (2 * π * I * (d : ℂ)) ≠ 0 := by
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      simp [Real.pi_ne_zero, I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * (d : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one, show 2 * (π : ℂ) * I * d = d * (2 * π * I) by ring]
      exact exp_int_mul_two_pi_mul_I d
    rw [h1]
    simp

/-- The `q`-series summability used for coefficient extraction. -/
def QSummable (α : Set.Ici k₀ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → Summable fun k : Set.Ici k₀ => ‖α k‖ * Real.exp (-(2 * π * k.1 * y))

theorem qSummable_of_polyBound {α : Set.Ici k₀ → ℂ} {C : ℝ} {N : ℕ}
    (hα : ∀ k : Set.Ici k₀, ‖α k‖ ≤ C * (k.1 : ℝ) ^ N) : QSummable α := by
  intro y hy
  have hrd := rapidlyDecreasing_polyBounded_mul hα (rapidlyDecreasing_qExp (k₀ := k₀)
    (τ := I * y) (by simpa using hy))
  refine (rapidlyDecreasing_summable_norm hrd).congr fun k => ?_
  simp [norm_qExp]

theorem QSummable.summable {α : Set.Ici k₀ → ℂ} (hα : QSummable α) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun k : Set.Ici k₀ => α k * qExp τ k.1 := by
  refine Summable.of_norm ((hα τ.im hτ).congr fun k => ?_)
  rw [norm_mul, norm_qExp]

theorem QSummable.sub_single {α : Set.Ici k₀ → ℂ} (hα : QSummable α) (m : Set.Ici k₀)
    (δ : ℂ) : QSummable fun k => α k - if k = m then δ else 0 := by
  intro y hy
  have hfin : Summable fun k : Set.Ici k₀ =>
      ‖(if k = m then δ else 0 : ℂ)‖ * Real.exp (-(2 * π * k.1 * y)) :=
    summable_of_ne_finset_zero (s := {m}) fun k hk => by
      simp only [Finset.mem_singleton] at hk
      simp [hk]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((hα y hy).add hfin)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le

/-- **Uniqueness of `q`-expansions.** If a `q`-series with `q`-summable coefficients vanishes on
a half-plane `{Im τ > c}`, all its coefficients vanish. -/
theorem coeff_eq_zero_of_tsum_qExp_eq_zero {α : Set.Ici k₀ → ℂ} (hα : QSummable α) {c : ℝ}
    (h : ∀ τ : ℂ, 0 < τ.im → c < τ.im → ∑' k : Set.Ici k₀, α k * qExp τ k.1 = 0)
    (j : Set.Ici k₀) : α j = 0 := by
  set Y : ℝ := max c 0 + 1 with hY
  have hY0 : 0 < Y := by have := le_max_right c 0; linarith
  have hYc : c < Y := by have := le_max_left c 0; linarith
  let τx : ℝ → ℂ := fun x => (x : ℂ) + I * Y
  have him : ∀ x : ℝ, (τx x).im = Y := by intro x; simp [τx]
  let w : Set.Ici k₀ → ℂ := fun k => α k * Real.exp (-(2 * π * ((k.1 : ℝ) - j.1) * Y))
  let F : Set.Ici k₀ → ℝ → ℂ := fun k x =>
    α k * qExp (τx x) k.1 * cexp (-(2 * π * I * (j.1 : ℂ) * τx x))
  have hF : ∀ k x, F k x =
      w k * cexp (2 * π * I * (((k.1 : ℤ) - j.1 : ℤ) : ℂ) * (x : ℂ)) := by
    intro k x
    simp only [F, w, τx, qExp, mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
    congr 2
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hFcont : ∀ k, Continuous (F k) := by
    intro k
    rw [show F k = fun x : ℝ => w k * cexp (2 * π * I * (((k.1 : ℤ) - j.1 : ℤ) : ℂ) * (x : ℂ)) from
      funext (hF k)]
    fun_prop
  have hnormF : ∀ k x, ‖F k x‖ = ‖w k‖ := by
    intro k x
    rw [hF, norm_mul, Complex.norm_exp]
    have : (2 * π * I * (((k.1 : ℤ) - j.1 : ℤ) : ℂ) * (x : ℂ)).re = 0 := by
      simp [mul_re, mul_im]
    rw [this, Real.exp_zero, mul_one]
  have hint : ∀ k, ∫ x in (0 : ℝ)..1, F k x = if k = j then α k else 0 := by
    intro k
    simp_rw [hF]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int]
    by_cases hkj : k = j
    · subst hkj
      simp [w]
    · have hne : ((k.1 : ℤ) - j.1 : ℤ) ≠ 0 := by
        intro h0
        exact hkj (Subtype.ext (by omega))
      simp [hkj, hne]
  have hsumw : Summable (fun k : Set.Ici k₀ => ‖w k‖) := by
    refine ((hα Y hY0).mul_right (Real.exp (2 * π * (j.1 : ℝ) * Y))).congr fun k => ?_
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hswap : ∑' k : Set.Ici k₀, ∫ x in (0 : ℝ)..1, F k x =
      ∫ x in (0 : ℝ)..1, ∑' k : Set.Ici k₀, F k x := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine integral_tsum_of_summable_integral_norm
      (fun k => (hFcont k).integrableOn_Ioc) ?_
    refine hsumw.congr fun k => ?_
    simp_rw [hnormF]
    simp
  have hzero : ∀ x : ℝ, ∑' k : Set.Ici k₀, F k x = 0 := by
    intro x
    simp only [F]
    rw [tsum_mul_right, h (τx x) (by rw [him]; exact hY0) (by rw [him]; exact hYc), zero_mul]
  simp_rw [hint, hzero, intervalIntegral.integral_zero] at hswap
  rwa [tsum_ite_eq] at hswap

/-- **Uniqueness of `q`-expansions with a `τ`-linear part.** If
`∑ α_k q^k + τ ∑ β_k q^k = γ q^m + τ δ q^m` on `{Im τ > c}`, with `α, β` polynomially bounded,
then `α = γ δ_{·m}` and `β = δ δ_{·m}`. -/
theorem coeff_eq_of_tsum_qExp_affine_eq {α β : Set.Ici k₀ → ℂ} (hα : QSummable α)
    (hβ : QSummable β) {c : ℝ} {γ δ : ℂ} (m : Set.Ici k₀)
    (h : ∀ τ : ℂ, 0 < τ.im → c < τ.im →
      ∑' k : Set.Ici k₀, α k * qExp τ k.1 + τ * ∑' k : Set.Ici k₀, β k * qExp τ k.1 =
        γ * qExp τ m.1 + τ * (δ * qExp τ m.1))
    (j : Set.Ici k₀) :
    α j = (if j = m then γ else 0) ∧ β j = (if j = m then δ else 0) := by
  have hper : ∀ (τ : ℂ) (k : ℕ), qExp (τ + 1) k = qExp τ k := by
    intro τ k
    rw [qExp, qExp, mul_add, mul_one, Complex.exp_add,
      show 2 * (π : ℂ) * I * (k : ℂ) = ((k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, mul_one]
  have hsplit : ∀ {θ : Set.Ici k₀ → ℂ}, QSummable θ → ∀ (ε : ℂ) (τ : ℂ), 0 < τ.im →
      ∑' k : Set.Ici k₀, (θ k - if k = m then ε else 0) * qExp τ k.1 =
        ∑' k : Set.Ici k₀, θ k * qExp τ k.1 - ε * qExp τ m.1 := by
    intro θ hθ ε τ hτ
    simp_rw [sub_mul]
    rw [Summable.tsum_sub (hθ.summable hτ)]
    · congr 1
      simp_rw [ite_mul, zero_mul]
      exact tsum_ite_eq m _
    · exact summable_of_ne_finset_zero (s := {m}) fun k hk => by
        simp only [Finset.mem_singleton] at hk
        simp [hk]
  have hQ : ∀ τ : ℂ, 0 < τ.im → c < τ.im →
      ∑' k : Set.Ici k₀, (β k - if k = m then δ else 0) * qExp τ k.1 = 0 := by
    intro τ hτ hτc
    have h1 := h (τ + 1) (by simpa using hτ) (by simpa using hτc)
    have h0 := h τ hτ hτc
    simp_rw [hper] at h1
    rw [hsplit hβ δ τ hτ]
    linear_combination h1 - h0
  have hP : ∀ τ : ℂ, 0 < τ.im → c < τ.im →
      ∑' k : Set.Ici k₀, (α k - if k = m then γ else 0) * qExp τ k.1 = 0 := by
    intro τ hτ hτc
    have h0 := h τ hτ hτc
    have hq := hQ τ hτ hτc
    rw [hsplit hβ δ τ hτ] at hq
    rw [hsplit hα γ τ hτ]
    linear_combination h0 - τ * hq
  have hαj := coeff_eq_zero_of_tsum_qExp_eq_zero (hα.sub_single m γ) hP j
  have hβj := coeff_eq_zero_of_tsum_qExp_eq_zero (hβ.sub_single m δ) hQ j
  exact ⟨sub_eq_zero.mp hαj, sub_eq_zero.mp hβj⟩

end Uniqueness

/-! ### Section 3: Generating series and generating data -/

section GeneratingData

variable {n k₀ : ℕ} [NeZero n]

theorem im_I_mul_ofReal (t : ℝ) : (I * (t : ℂ)).im = t := by simp

/-- The generating series `∑ₖ e^{2πikτ} a_k + ∑ₖ 2πiτ√(2k) e^{2πikτ} b_k`, a Schwartz function
for `Im τ > 0`. -/
noncomputable def genSeries (a b : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ha : PolySeminormGrowth a) (hb : PolySeminormGrowth b) (τ : ℂ) (hτ : 0 < τ.im) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzSeries a ha (fun k => qExp τ k.1) (rapidlyDecreasing_qExp hτ) +
    schwartzSeries b hb (fun k => dExp τ k.1) (rapidlyDecreasing_dExp hτ)

omit [NeZero n] in
theorem genSeries_apply (a b : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ha : PolySeminormGrowth a) (hb : PolySeminormGrowth b) (τ : ℂ) (hτ : 0 < τ.im)
    (x : EuclideanSpace ℝ (Fin n)) :
    genSeries a b ha hb τ hτ x =
      (∑' k : Set.Ici k₀, qExp τ k.1 * a k x) + ∑' k : Set.Ici k₀, dExp τ k.1 * b k x :=
  rfl

theorem deriv_genSeries (a b : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ha : PolySeminormGrowth a) (hb : PolySeminormGrowth b) (τ : ℂ) (hτ : 0 < τ.im) (r : ℝ) :
    deriv ((genSeries a b ha hb τ hτ) ∘ realIncl) r =
      (∑' k : Set.Ici k₀, qExp τ k.1 * deriv ((a k) ∘ realIncl) r) +
        ∑' k : Set.Ici k₀, dExp τ k.1 * deriv ((b k) ∘ realIncl) r := by
  let S₁ := schwartzSeries a ha (fun k => qExp τ k.1) (rapidlyDecreasing_qExp hτ)
  let S₂ := schwartzSeries b hb (fun k => dExp τ k.1) (rapidlyDecreasing_dExp hτ)
  have hcomp : ((genSeries a b ha hb τ hτ) ∘ realIncl) = (S₁ ∘ realIncl) + (S₂ ∘ realIncl) :=
    rfl
  rw [hcomp, deriv_add
    (S₁.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt)
    (S₂.differentiableAt.comp _ (hasDerivAt_realIncl _).differentiableAt),
    deriv_comp_realIncl_schwartzSeries _ ha, deriv_comp_realIncl_schwartzSeries _ hb]

/-- **Generating data for the `ε`-sector.** Fourier `ε`-eigenfamilies `a, b` of radial Schwartz
functions with polynomial seminorm growth whose generating series reproduces, above some height,
the samples of the Gaussian `e^{πiτ‖x‖²}` at every radius `√(2m)`, `m ≥ k₀`, and satisfies the
`S`-functional equation on the imaginary axis. -/
structure GeneratingData (n k₀ : ℕ) [NeZero n] (ε : ℂ) where
  /-- The value family. -/
  a : Set.Ici k₀ → RadialSchwartz n
  /-- The derivative family. -/
  b : Set.Ici k₀ → RadialSchwartz n
  /-- Each `a_k` is a Fourier `ε`-eigenfunction. -/
  fourier_a : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (a k).1 =
    ε • (a k).1
  /-- Each `b_k` is a Fourier `ε`-eigenfunction. -/
  fourier_b : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (b k).1 =
    ε • (b k).1
  /-- Polynomial seminorm growth of `a`. -/
  poly_a : PolySeminormGrowth (fun k => (a k).1)
  /-- Polynomial seminorm growth of `b`. -/
  poly_b : PolySeminormGrowth (fun k => (b k).1)
  /-- The height above which the sampling identities hold. -/
  height : ℝ
  /-- Value sampling identity: the series takes the Gaussian's value `e^{2πimτ}` at `√(2m)`. -/
  sample_eval : ∀ (τ : ℂ) (hτ : 0 < τ.im), height < τ.im → ∀ m : Set.Ici k₀,
    genSeries (fun k => (a k).1) (fun k => (b k).1) poly_a poly_b τ hτ
      (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = qExp τ m.1
  /-- Derivative sampling identity: the series has the Gaussian's radial derivative
  `2πiτ√(2m) e^{2πimτ}` at `√(2m)`. -/
  sample_deriv : ∀ (τ : ℂ) (hτ : 0 < τ.im), height < τ.im → ∀ m : Set.Ici k₀,
    deriv ((genSeries (fun k => (a k).1) (fun k => (b k).1) poly_a poly_b τ hτ) ∘ realIncl)
      (Real.sqrt (2 * (m.1 : ℝ))) = dExp τ m.1
  /-- The `S`-functional equation on the imaginary axis. -/
  functional : ∀ (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)),
    genSeries (fun k => (a k).1) (fun k => (b k).1) poly_a poly_b (I * t)
        ((im_I_mul_ofReal t).symm ▸ ht) x +
      ε * (t : ℂ) ^ (-(n : ℂ) / 2) *
        genSeries (fun k => (a k).1) (fun k => (b k).1) poly_a poly_b (I * (t⁻¹ : ℝ))
          ((im_I_mul_ofReal t⁻¹).symm ▸ inv_pos.mpr ht) x =
    gaussianSchwartz n t ht x +
      ε * (t : ℂ) ^ (-(n : ℂ) / 2) * gaussianSchwartz n t⁻¹ (inv_pos.mpr ht) x

namespace GeneratingData

variable {ε : ℂ}

private lemma dExp_mul_eq (τ : ℂ) (k : ℕ) (z : ℂ) :
    dExp τ k * z = τ * ((2 * π * I * (Real.sqrt (2 * (k : ℝ)) : ℂ) * z) * qExp τ k) := by
  rw [dExp]; ring

private lemma two_pi_I_sqrt_ne_zero (hk₀ : 1 ≤ k₀) (k : Set.Ici k₀) :
    (2 * π * I * (Real.sqrt (2 * (k.1 : ℝ)) : ℂ)) ≠ 0 := by
  have hk : (0 : ℝ) < 2 * (k.1 : ℝ) := by
    have : (1 : ℝ) ≤ k.1 := by exact_mod_cast le_trans hk₀ k.2
    linarith
  have hs : (Real.sqrt (2 * (k.1 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hs

private lemma qSummable_scaled {β : Set.Ici k₀ → ℂ} {C : ℝ} {N : ℕ}
    (hβ : ∀ k : Set.Ici k₀, ‖β k‖ ≤ C * (k.1 : ℝ) ^ N) :
    QSummable fun k : Set.Ici k₀ => 2 * π * I * (Real.sqrt (2 * (k.1 : ℝ)) : ℂ) * β k := by
  refine qSummable_of_polyBound (C := 4 * π * C) (N := N + 1) fun k => ?_
  have hs := sqrt_two_mul_le k.1
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc 2 * π * Real.sqrt (2 * (k.1 : ℝ)) * ‖β k‖
      ≤ 2 * π * (2 * (k.1 : ℝ)) * (C * (k.1 : ℝ) ^ N) := by gcongr; exact hβ k
    _ = 4 * π * C * (k.1 : ℝ) ^ (N + 1) := by ring

/-- The sampling identities force the Kronecker interpolation properties. -/
theorem sample_coeffs (D : GeneratingData n k₀ ε) (hk₀ : 1 ≤ k₀) (k m : Set.Ici k₀) :
    ((D.a k).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = if k = m then 1 else 0) ∧
    (D.b k).1 (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = 0 ∧
    deriv ((D.a k).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) = 0 ∧
    deriv ((D.b k).1 ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) = if k = m then 1 else 0 := by
  set r := Real.sqrt (2 * (m.1 : ℝ))
  obtain ⟨Ca0, Na0, -, ha0⟩ := D.poly_a 0 0
  obtain ⟨Cb0, Nb0, -, hb0⟩ := D.poly_b 0 0
  obtain ⟨Ca1, Na1, -, ha1⟩ := D.poly_a 0 1
  obtain ⟨Cb1, Nb1, -, hb1⟩ := D.poly_b 0 1
  have hva : ∀ j : Set.Ici k₀, ‖(D.a j).1 (realIncl r)‖ ≤ Ca0 * (j.1 : ℝ) ^ Na0 :=
    fun j => ((D.a j).1.norm_le_seminorm ℝ _).trans (ha0 j)
  have hvb : ∀ j : Set.Ici k₀, ‖(D.b j).1 (realIncl r)‖ ≤ Cb0 * (j.1 : ℝ) ^ Nb0 :=
    fun j => ((D.b j).1.norm_le_seminorm ℝ _).trans (hb0 j)
  have hda : ∀ j : Set.Ici k₀, ‖deriv ((D.a j).1 ∘ realIncl) r‖ ≤ Ca1 * (j.1 : ℝ) ^ Na1 := by
    intro j
    have h := norm_deriv_realIncl_sqrt_le (D.a j).1 0 m
    simp only [pow_zero, one_mul, mul_zero] at h
    exact h.trans (ha1 j)
  have hdb : ∀ j : Set.Ici k₀, ‖deriv ((D.b j).1 ∘ realIncl) r‖ ≤ Cb1 * (j.1 : ℝ) ^ Nb1 := by
    intro j
    have h := norm_deriv_realIncl_sqrt_le (D.b j).1 0 m
    simp only [pow_zero, one_mul, mul_zero] at h
    exact h.trans (hb1 j)
  have hval := coeff_eq_of_tsum_qExp_affine_eq (qSummable_of_polyBound hva)
    (qSummable_scaled hvb) (c := D.height) (γ := 1) (δ := 0) m (fun τ hτ hτc => by
      have h := D.sample_eval τ hτ hτc m
      rw [genSeries_apply] at h
      simp_rw [dExp_mul_eq] at h
      rw [tsum_mul_left] at h
      simp_rw [mul_comm (qExp τ _) _] at h
      rw [h]; ring) k
  have hder := coeff_eq_of_tsum_qExp_affine_eq (qSummable_of_polyBound hda)
    (qSummable_scaled hdb) (c := D.height) (γ := 0)
    (δ := 2 * π * I * (Real.sqrt (2 * (m.1 : ℝ)) : ℂ)) m (fun τ hτ hτc => by
      have h := D.sample_deriv τ hτ hτc m
      rw [deriv_genSeries] at h
      simp_rw [dExp_mul_eq] at h
      rw [tsum_mul_left] at h
      simp_rw [mul_comm (qExp τ _) _] at h
      rw [h, dExp]; ring) k
  have hne := two_pi_I_sqrt_ne_zero hk₀ k
  refine ⟨hval.1, ?_, by simpa using hder.1, ?_⟩
  · have h2 := hval.2
    simp only [ite_self] at h2
    exact (mul_eq_zero.mp h2).resolve_left hne
  · have h2 := hder.2
    by_cases hkm : k = m
    · subst hkm
      simp only [ite_true] at h2 ⊢
      have h3 : (2 * π * I * (Real.sqrt (2 * (k.1 : ℝ)) : ℂ)) *
          deriv ((D.b k).1 ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ))) =
          (2 * π * I * (Real.sqrt (2 * (k.1 : ℝ)) : ℂ)) * 1 := by rw [h2, mul_one]
      exact mul_left_cancel₀ hne h3
    · simp only [hkm, ite_false] at h2 ⊢
      exact (mul_eq_zero.mp h2).resolve_left hne

/-- **Generating data give an interpolation basis.** -/
noncomputable def toEigenInterpBasis (D : GeneratingData n k₀ ε) (hk₀ : 1 ≤ k₀) :
    EigenInterpBasis n k₀ ε where
  a := D.a
  b := D.b
  fourier_a := D.fourier_a
  fourier_b := D.fourier_b
  a_eval k m := (D.sample_coeffs hk₀ k m).1
  a_deriv k m := (D.sample_coeffs hk₀ k m).2.2.1
  b_eval k m := (D.sample_coeffs hk₀ k m).2.1
  b_deriv k m := (D.sample_coeffs hk₀ k m).2.2.2
  poly_a := D.poly_a
  poly_b := D.poly_b

end GeneratingData

end GeneratingData

/-! ### Section 4: Gaussian reproduction and `CKMRV n k₀` -/

section Reproduction

variable {n k₀ : ℕ} [NeZero n]

/-- The samples of the real Gaussian `g_s` are the `q`-weights at `τ = is`. -/
theorem gaussianSchwartz_realIncl_sqrt (s : ℝ) (hs : 0 < s) (k : ℕ) :
    gaussianSchwartz n s hs (realIncl (Real.sqrt (2 * (k : ℝ)))) = qExp (I * s) k := by
  rw [gaussianSchwartz_apply, norm_realIncl, qExp]
  congr 1
  have hsq : ((|Real.sqrt (2 * (k : ℝ))| : ℝ) : ℂ) ^ 2 = 2 * (k : ℂ) := by
    rw [← Complex.ofReal_pow, sq_abs, Real.sq_sqrt (by positivity)]
    push_cast; ring
  rw [hsq]
  ring_nf
  rw [I_sq]
  ring

/-- The radial derivatives of the real Gaussian `g_s` are the derivative weights at `τ = is`. -/
theorem deriv_gaussianSchwartz_realIncl_sqrt (s : ℝ) (hs : 0 < s) (k : ℕ) :
    deriv ((gaussianSchwartz n s hs) ∘ realIncl) (Real.sqrt (2 * (k : ℝ))) =
      dExp (I * s) k := by
  rw [deriv_comp_realIncl_gaussianSchwartz, dExp, qExp]
  have hsq : ((Real.sqrt (2 * (k : ℝ)) : ℝ) : ℂ) ^ 2 = 2 * (k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  rw [hsq]
  have : cexp (-(↑π * ↑s * (2 * (k : ℂ)))) = cexp (2 * ↑π * I * (k : ℂ) * (I * ↑s)) := by
    congr 1
    ring_nf
    rw [I_sq]
    ring
  rw [this]
  ring_nf
  rw [I_sq]
  ring

omit [NeZero n] in
private lemma summable_coeff_mul {g : Set.Ici k₀ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hg : PolySeminormGrowth g) {w : Set.Ici k₀ → ℂ} (hw : RapidlyDecreasing w)
    (x : EuclideanSpace ℝ (Fin n)) :
    Summable fun k : Set.Ici k₀ => w k * g k x := by
  obtain ⟨C, N, -, hC⟩ := hg 0 0
  have hb : ∀ k : Set.Ici k₀, ‖g k x‖ ≤ C * (k.1 : ℝ) ^ N :=
    fun k => ((g k).norm_le_seminorm ℝ _).trans (hC k)
  refine Summable.of_norm ?_
  refine (rapidlyDecreasing_summable_norm (rapidlyDecreasing_polyBounded_mul hb hw)).congr
    fun k => ?_
  rw [norm_mul, norm_mul, mul_comm]

private lemma tsum_half_combo {A B f : Set.Ici k₀ → ℂ} (hA : Summable fun k => A k * f k)
    (hB : Summable fun k => B k * f k) (c : ℂ) :
    ∑' k : Set.Ici k₀, (1 / 2 : ℂ) * (A k + c * B k) * f k =
      (1 / 2 : ℂ) * ∑' k : Set.Ici k₀, A k * f k +
        (1 / 2 : ℂ) * c * ∑' k : Set.Ici k₀, B k * f k := by
  have h : ∀ k : Set.Ici k₀, (1 / 2 : ℂ) * (A k + c * B k) * f k =
      (1 / 2 : ℂ) * (A k * f k) + ((1 / 2 : ℂ) * c) * (B k * f k) := fun k => by ring
  simp_rw [h]
  rw [Summable.tsum_add (hA.mul_left _) (hB.mul_left _), tsum_mul_left, tsum_mul_left]

namespace GeneratingData

variable {ε : ℂ}

/-- **Sector reproduction.** In the `ε`-sector, the interpolation series of the `ε`-part of the
real Gaussian `g_t` returns `½ (g_t + ε t^{-n/2} g_{1/t})`. -/
theorem sector_reproduction (D : GeneratingData n k₀ ε) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Set.Ici k₀, (1 / 2 : ℂ) * (qExp (I * t) k.1 +
        ε * ((t : ℂ) ^ (-(n : ℂ) / 2) * qExp (I * (t⁻¹ : ℝ)) k.1)) * (D.a k).1 x) +
      ∑' k : Set.Ici k₀, (1 / 2 : ℂ) * (dExp (I * t) k.1 +
        ε * ((t : ℂ) ^ (-(n : ℂ) / 2) * dExp (I * (t⁻¹ : ℝ)) k.1)) * (D.b k).1 x =
    (1 / 2 : ℂ) * (gaussianSchwartz n t ht x +
      ε * (t : ℂ) ^ (-(n : ℂ) / 2) * gaussianSchwartz n t⁻¹ (inv_pos.mpr ht) x) := by
  have h1 : 0 < (I * (t : ℂ)).im := (im_I_mul_ofReal t).symm ▸ ht
  have h2 : 0 < (I * ((t⁻¹ : ℝ) : ℂ)).im := (im_I_mul_ofReal t⁻¹).symm ▸ inv_pos.mpr ht
  set T : ℂ := (t : ℂ) ^ (-(n : ℂ) / 2)
  have hT : ∀ (w : ℕ → ℂ) (k : Set.Ici k₀),
      ε * (T * w k.1) = (ε * T) * w k.1 := fun w k => by ring
  simp_rw [hT]
  rw [tsum_half_combo (summable_coeff_mul D.poly_a (rapidlyDecreasing_qExp h1) x)
      (summable_coeff_mul D.poly_a (rapidlyDecreasing_qExp h2) x),
    tsum_half_combo (summable_coeff_mul D.poly_b (rapidlyDecreasing_dExp h1) x)
      (summable_coeff_mul D.poly_b (rapidlyDecreasing_dExp h2) x)]
  have hf := D.functional t ht x
  rw [genSeries_apply, genSeries_apply] at hf
  linear_combination (1 / 2 : ℂ) * hf

/-- The samples of a real Gaussian, in `q`-weight form. -/
private lemma coeffs_gaussian (t : ℝ) (ht : 0 < t) (k : Set.Ici k₀) :
    coeffs n k₀ (gaussianSchwartz n t ht) (k, 0) = qExp (I * t) k.1 ∧
    coeffs n k₀ (gaussianSchwartz n t ht) (k, 1) =
      (t : ℂ) ^ (-(n : ℂ) / 2) * qExp (I * (t⁻¹ : ℝ)) k.1 ∧
    coeffs n k₀ (gaussianSchwartz n t ht) (k, 2) = dExp (I * t) k.1 ∧
    coeffs n k₀ (gaussianSchwartz n t ht) (k, 3) =
      (t : ℂ) ^ (-(n : ℂ) / 2) * dExp (I * (t⁻¹ : ℝ)) k.1 := by
  have hF := fourierCLM_gaussianSchwartz n t ht
  have hcomp : ((FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (gaussianSchwartz n t ht)) ∘ realIncl) = fun r : ℝ =>
        (t : ℂ) ^ (-(n : ℂ) / 2) * (gaussianSchwartz n t⁻¹ (inv_pos.mpr ht) ∘ realIncl) r := by
    rw [hF]; rfl
  simp only [coeffs, Function.uncurry_apply_pair]
  refine ⟨gaussianSchwartz_realIncl_sqrt t ht k.1, ?_,
    deriv_gaussianSchwartz_realIncl_sqrt t ht k.1, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hF, smul_apply, smul_eq_mul, gaussianSchwartz_realIncl_sqrt]
  · change deriv ((FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (gaussianSchwartz n t ht)) ∘ realIncl) (Real.sqrt (2 * (k.1 : ℝ))) = _
    rw [hcomp, deriv_const_mul _ ((gaussianSchwartz n t⁻¹ (inv_pos.mpr ht)).differentiableAt.comp
      _ (hasDerivAt_realIncl _).differentiableAt)]
    exact congrArg _ (deriv_gaussianSchwartz_realIncl_sqrt t⁻¹ (inv_pos.mpr ht) k.1)

end GeneratingData

/-- **CKMRV from generating data.** `+1` and `-1` generating data with `k₀ ≥ 1` give the radial
Fourier interpolation theorem `CKMRV n k₀`. -/
theorem ckmrv_of_generatingData (hk₀ : 1 ≤ k₀) (Dpos : GeneratingData n k₀ 1)
    (Dneg : GeneratingData n k₀ (-1)) : CKMRV n k₀ := by
  refine ckmrv_of_eigen_bases_and_gaussian_reproduction (Dpos.toEigenInterpBasis hk₀)
    (Dneg.toEigenInterpBasis hk₀) fun t ht x => ?_
  have hp := Dpos.sector_reproduction t ht x
  have hn := Dneg.sector_reproduction t ht x
  simp only [reconstructFromSamples]
  rw [Subtype.coe_mk, add_apply, EigenInterpBasis.reconstruct_apply,
    EigenInterpBasis.reconstruct_apply]
  have c0 := fun k => (GeneratingData.coeffs_gaussian (n := n) (k₀ := k₀) t ht k).1
  have c1 := fun k => (GeneratingData.coeffs_gaussian (n := n) (k₀ := k₀) t ht k).2.1
  have c2 := fun k => (GeneratingData.coeffs_gaussian (n := n) (k₀ := k₀) t ht k).2.2.1
  have c3 := fun k => (GeneratingData.coeffs_gaussian (n := n) (k₀ := k₀) t ht k).2.2.2
  simp only [forwardMap_apply_coe, c0, c1, c2, c3, GeneratingData.toEigenInterpBasis]
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hn hp
  linear_combination -hp - hn

end Reproduction

end MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries
