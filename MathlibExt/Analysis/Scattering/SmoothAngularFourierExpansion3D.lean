/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Angular Fourier expansion of a smooth amplitude (BR-11b-2, piece B-2a)

Piece B-2a of BR-11b-2 (the rung B-2 that #1542 released). #1542 bounds the factorised operator
`T u(x) = Σ_k c_k(x) K_{φ_k} u(x)` in terms of `Σ_k sup|c_k|` and a re-summed gradient amplitude.
This file produces such an expansion of a smooth angular amplitude `b(z, θ, s)`, at fixed `z`, on
the box `(0, 2π] × (-P, P]` (`θ` ranges over `(0, 2π]` in the line family of #1535/#1537), with
modes `e^{ikθ} e^{iπms/P}` (modulus one) and coefficients
`c_{k,m}[g] = (1/2π) ∫₀^{2π} e^{-ikθ} (1/2P) ∫_{-P}^{P} e^{-iπms/P} g(θ, s) ds dθ`.

* `fourierCoeffOn_two_deriv`, `norm_fourierCoeffOn_le_decay`: two integrations by parts on an
  interval (Mathlib's one-step lemma twice), `‖ĉ_n‖ ≤ 2(A + ((b-a)/2π)² A'')/(1+n²)`;
* `boxCoeff_swap` (Fubini on the box) and `boxCoeff_eq_tt`: the `θ`-integration by parts is done at
  fixed `s`, so no differentiation under the integral sign is needed;
* `norm_boxCoeff_le`: `‖c_{k,m}[g]‖ ≤ 4 (A₀₀ + A₂₀ + (P/π)²(A₀₂ + A₂₂)) / ((1+k²)(1+m²))`, where
  `A_{ac} = sup |∂θ^a ∂s^c g|` (the regularity `BoxSmooth`: four mixed derivatives, periodic to
  first order in both variables);
* `hasSum_fourierCoeffOn` (pointwise Fourier inversion on an interval, from Mathlib's
  `has_pointwise_sum_fourier_series_of_summable`) and `hasSum_boxCoeff`: the expansion converges
  absolutely on `ℤ²` to `g(θ, s)` at every point of the box;
* `norm_sum_boxCoeff_le`: every finite partial sum is bounded by `4 (…) Z²`, `Z = Σ_ℤ 1/(1+n²)`;
* `norm_ampCoeff_le`, `sup_ampCoeff_le`, `smooth_angular_fourier_expansion` (headline): if the four
  angular derivatives of `b(z, ·)` are `≤ G₀ ‖z - z₀‖` (e.g. `b(z₀, ·) = 0` and `∂_z ∂θ^a ∂s^c b`
  bounded), then `sup_{‖z-z₀‖≤L} ‖c_{k,m}‖ ≤ B_{k,m}` with `Σ B_{k,m} = 8(1 + (P/π)²) G₀ L Z²`: the
  smallness is `O(L)`.

At this regularity (`C⁴`-type in the angles, the board's spec) the coefficient sums converge
absolutely, so the `C^{1,1}` divergence of `Σ sup|∇c_k|` found in the B-1 open check does not arise.

## Scope

Piece B-2a only: the expansion at fixed `z` and the `O(L)` size of the coefficients. NOT done
(released, priced in the open check): B-2b, the `z`-regularity of `c_{k,m}` (`#1542` needs
`HasTemperateGrowth`, i.e. `C^∞` in `z`, so `b` must be `C^∞` in `z`, not only `C¹` as the board
says) and `∂ᵥ c_{k,m} = c_{k,m}[∂ᵥ b]`, which with `norm_sum_boxCoeff_le` gives the re-summed
gradient bound; B-2c, cut-off real modes on all `s ∈ ℝ` (a series in `s` is `2P`-periodic, so
`#1542`'s `φ_k` need a cut-off `ρ(s)`), the partial sums `T_N` in `#1542`'s headline and their
limit.
Real modes (review of `#1554`, F1): `#1542` takes real `c` and `φ`; the modes here are complex.
For real `b`, `c_{-k,-m} = conj c_{k,m}`, so pairing `(k,m)` with `(-k,-m)` gives
`2 Re c · cos(kθ + πms/P) - 2 Im c · sin(kθ + πms/P)`: real modes with `|φ| ≤ 1`, and the `O(L)`
sum at most doubles. B-2c can use this, or `#1542` can be generalized to complex coefficients.
This file imports only Mathlib and does not touch `#1542`'s operators.
Mathematics classical (Fourier series on the torus); first formalization here as far as we know.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D

open Real Complex MeasureTheory Set
open scoped Interval

/-- Each Fourier mode has modulus one. -/
theorem norm_fourier_apply {T : ℝ} (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-! ## One variable: two integrations by parts -/

section OneVar

variable {a b : ℝ} (hab : a < b)

/-- `‖ĉ_n‖ ≤ A` when `‖f‖ ≤ A` on `(a, b]`. -/
theorem norm_fourierCoeffOn_le {f : ℝ → ℂ} {A : ℝ} (hA : ∀ x ∈ Ioc a b, ‖f x‖ ≤ A) (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤ A := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA b ⟨hab, le_rfl⟩)
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := A)
    (f := fun x => fourier (-n) (x : AddCircle (b - a)) • f x) (fun x hx => by
      rw [uIoc_of_le hab.le] at hx
      rw [norm_smul, norm_fourier_apply, one_mul]; exact hA x hx)
  rw [abs_of_pos hba] at h
  calc ‖1 / (b - a)‖ * ‖∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x‖
      ≤ 1 / (b - a) * (A * (b - a)) := by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; gcongr
    _ = A := by field_simp

/-- Two integrations by parts for a function whose value and first derivative agree at the two
ends: `ĉ_n(f) = -((b - a)/(2πn))² ĉ_n(f'')` for `n ≠ 0`. -/
theorem fourierCoeffOn_two_deriv {f f' f'' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x) (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) (h0 : f b = f a) (h1 : f' b = f' a) :
    fourierCoeffOn hab f n = -(((b - a) / (2 * π * n)) ^ 2 : ℝ) * fourierCoeffOn hab f'' n := by
  have hf'i : IntervalIntegrable f' volume a b :=
    (ContinuousOn.intervalIntegrable fun x hx => (hf' x hx).continuousAt.continuousWithinAt)
  rw [fourierCoeffOn_of_hasDerivAt hab hn hf hf'i, fourierCoeffOn_of_hasDerivAt hab hn hf' hf'',
    h0, h1]
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Elementary weight inequality: `min A (B/n²) ≤ 2(A + B)/(1 + n²)`. -/
theorem le_two_mul_div_one_add_sq {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℤ)
    (h0 : x ≤ A) (h1 : n ≠ 0 → x ≤ B / (n : ℝ) ^ 2) :
    x ≤ 2 * (A + B) / (1 + (n : ℝ) ^ 2) := by
  have hpos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hn : n = 0
  · subst hn; simp; nlinarith
  · have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
    have h := h1 hn
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith

/-- Decay of the interval Fourier coefficients of a function with periodic value and first
derivative: `‖ĉ_n(f)‖ ≤ 2(A + ((b-a)/2π)² A'')/(1 + n²)` when `‖f‖ ≤ A`, `‖f''‖ ≤ A''`. -/
theorem norm_fourierCoeffOn_le_decay {f f' f'' : ℝ → ℂ}
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x) (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf''c : ContinuousOn f'' [[a, b]]) (h0 : f b = f a) (h1 : f' b = f' a) {A A'' : ℝ}
    (hA : ∀ x ∈ Ioc a b, ‖f x‖ ≤ A) (hA'' : ∀ x ∈ Ioc a b, ‖f'' x‖ ≤ A'') (n : ℤ) :
    ‖fourierCoeffOn hab f n‖ ≤
      2 * (A + ((b - a) / (2 * π)) ^ 2 * A'') / (1 + (n : ℝ) ^ 2) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA b ⟨hab, le_rfl⟩)
  have hA''0 : 0 ≤ A'' := (norm_nonneg _).trans (hA'' b ⟨hab, le_rfl⟩)
  refine le_two_mul_div_one_add_sq hA0 (by positivity) n (norm_fourierCoeffOn_le hab hA n)
    fun hn => ?_
  rw [fourierCoeffOn_two_deriv hab hn hf hf' (hf''c.intervalIntegrable) h0 h1, norm_mul,
    norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  calc ((b - a) / (2 * π * n)) ^ 2 * ‖fourierCoeffOn hab f'' n‖
      ≤ ((b - a) / (2 * π * n)) ^ 2 * A'' := by gcongr; exact norm_fourierCoeffOn_le hab hA'' n
    _ = ((b - a) / (2 * π)) ^ 2 * A'' / (n : ℝ) ^ 2 := by
        field_simp

/-- Pointwise Fourier inversion on an interval: a function continuous on `[a, b]` with
`f a = f b` and summable coefficients is the sum of its Fourier series on `(a, b]`. -/
theorem hasSum_fourierCoeffOn {f : ℝ → ℂ} (hc : ContinuousOn f (Icc a b)) (hper : f a = f b)
    (hs : Summable (fourierCoeffOn hab f)) {x : ℝ} (hx : x ∈ Ioc a b) :
    HasSum (fun n => fourierCoeffOn hab f n * fourier n (x : AddCircle (b - a))) (f x) := by
  have : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  have hab' : a + (b - a) = b := by ring
  let F : C(AddCircle (b - a), ℂ) := ⟨AddCircle.liftIoc (b - a) a f,
    AddCircle.liftIoc_continuous (by rwa [hab']) (by rwa [hab'])⟩
  have h := has_pointwise_sum_fourier_series_of_summable (f := F) hs (x : AddCircle (b - a))
  have hF : F (x : AddCircle (b - a)) = f x :=
    AddCircle.liftIoc_coe_apply (by rwa [hab'])
  rw [hF] at h
  exact h

end OneVar

/-! ## Two variables: coefficients on the box `(0, 2π] × (-P, P]` -/

section Box

variable {P : ℝ} (hP : 0 < P)

/-- The mode `θ ↦ e^{ikθ}` (period `2π`). -/
def eT (k : ℤ) (θ : ℝ) : ℂ := fourier k (θ : AddCircle (2 * π - 0))

/-- The mode `s ↦ e^{iπms/P}` (period `2P`). -/
def eS (P : ℝ) (m : ℤ) (s : ℝ) : ℂ := fourier m (s : AddCircle (P - -P))

theorem continuous_fourier_coe {T : ℝ} (n : ℤ) :
    Continuous fun x : ℝ => fourier n (x : AddCircle T) :=
  (fourier n).continuous.comp (AddCircle.continuous_mk' T)

/-- Fourier coefficient in `θ` on `(0, 2π]`. -/
def tCoeff (g : ℝ → ℂ) (k : ℤ) : ℂ := fourierCoeffOn Real.two_pi_pos g k

/-- Fourier coefficient in `s` on `(-P, P]`. -/
def sCoeff (g : ℝ → ℂ) (m : ℤ) : ℂ := fourierCoeffOn (neg_lt_self hP) g m

/-- The box coefficient `c_{k,m}[g]`: first in `s`, then in `θ`. -/
def boxCoeff (g : ℝ → ℝ → ℂ) (k m : ℤ) : ℂ := tCoeff (fun θ => sCoeff hP (g θ) m) k

include hP in
theorem integral_integral_swap_box {H : ℝ → ℝ → ℂ} (hH : Continuous fun q : ℝ × ℝ => H q.1 q.2) :
    ∫ θ in (0 : ℝ)..2 * π, ∫ s in -P..P, H θ s = ∫ s in -P..P, ∫ θ in (0 : ℝ)..2 * π, H θ s := by
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le (neg_lt_self hP).le]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hH.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod (isCompact_Icc (a := -P) (b := P)))).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Fubini: the box coefficient may be taken in `θ` first. -/
theorem boxCoeff_swap {g : ℝ → ℝ → ℂ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (k m : ℤ) :
    boxCoeff hP g k m = sCoeff hP (fun s => tCoeff (fun θ => g θ s) k) m := by
  unfold boxCoeff tCoeff sCoeff
  simp only [fourierCoeffOn_eq_integral, Complex.real_smul, smul_eq_mul]
  simp_rw [← intervalIntegral.integral_const_mul]
  have := integral_integral_swap_box hP (H := fun θ s => ((1 / (2 * π - 0) : ℝ) : ℂ) *
    (fourier (-k) (θ : AddCircle (2 * π - 0)) *
      (((1 / (P - -P) : ℝ) : ℂ) * (fourier (-m) (s : AddCircle (P - -P)) * g θ s)))) (by
    have h1 := continuous_fourier_coe (T := 2 * π - 0) (-k)
    have h2 := continuous_fourier_coe (T := P - -P) (-m)
    exact continuous_const.mul ((h1.comp continuous_fst).mul (continuous_const.mul
      ((h2.comp continuous_snd).mul hg))))
  rw [this]
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun θ _ => ?_
  ring

/-- A function on `ℝ × ℝ` (`θ`, `s`) with the derivatives the decay bound uses, `2π`-periodic in
`θ` to first order and `2P`-periodic in `s` to first order (for an amplitude supported in
`|s| < P`, the `s`-conditions say only that it vanishes to first order at `s = ±P`; for `#1542`'s
amplitude, supported in `s ∈ [-2S, 2S]`, this holds only after
B-2c's cut-off in `s`). Fields:
`gt = ∂θ g`, `gtt = ∂θ² g`, `gs = ∂s g`, `gss = ∂s² g`, `gtts = ∂s ∂θ² g`, `gttss = ∂s² ∂θ² g`. -/
structure BoxSmooth (P : ℝ) (g : ℝ → ℝ → ℂ) where
  /-- `∂θ g`. -/
  gt : ℝ → ℝ → ℂ
  /-- `∂θ² g`. -/
  gtt : ℝ → ℝ → ℂ
  /-- `∂s g`. -/
  gs : ℝ → ℝ → ℂ
  /-- `∂s² g`. -/
  gss : ℝ → ℝ → ℂ
  /-- `∂s ∂θ² g`. -/
  gtts : ℝ → ℝ → ℂ
  /-- `∂s² ∂θ² g`. -/
  gttss : ℝ → ℝ → ℂ
  hgt : ∀ θ s, HasDerivAt (fun θ => g θ s) (gt θ s) θ
  hgtt : ∀ θ s, HasDerivAt (fun θ => gt θ s) (gtt θ s) θ
  hgs : ∀ θ s, HasDerivAt (g θ) (gs θ s) s
  hgss : ∀ θ s, HasDerivAt (gs θ) (gss θ s) s
  hgtts : ∀ θ s, HasDerivAt (gtt θ) (gtts θ s) s
  hgttss : ∀ θ s, HasDerivAt (gtts θ) (gttss θ s) s
  cont : Continuous fun q : ℝ × ℝ => g q.1 q.2
  cont_tt : Continuous fun q : ℝ × ℝ => gtt q.1 q.2
  cont_ss : Continuous fun q : ℝ × ℝ => gss q.1 q.2
  cont_ttss : Continuous fun q : ℝ × ℝ => gttss q.1 q.2
  per_t : ∀ s, g (2 * π) s = g 0 s
  per_tt : ∀ s, gt (2 * π) s = gt 0 s
  per_s : ∀ θ, g θ P = g θ (-P)
  per_ss : ∀ θ, gs θ P = gs θ (-P)
  per_tts : ∀ θ, gtt θ P = gtt θ (-P)
  per_ttss : ∀ θ, gtts θ P = gtts θ (-P)

/-- Constant multiples keep the regularity. -/
def BoxSmooth.const_mul {g : ℝ → ℝ → ℂ} (G : BoxSmooth P g) (r : ℂ) :
    BoxSmooth P fun θ s => r * g θ s where
  gt θ s := r * G.gt θ s
  gtt θ s := r * G.gtt θ s
  gs θ s := r * G.gs θ s
  gss θ s := r * G.gss θ s
  gtts θ s := r * G.gtts θ s
  gttss θ s := r * G.gttss θ s
  hgt θ s := (G.hgt θ s).const_mul r
  hgtt θ s := (G.hgtt θ s).const_mul r
  hgs θ s := (G.hgs θ s).const_mul r
  hgss θ s := (G.hgss θ s).const_mul r
  hgtts θ s := (G.hgtts θ s).const_mul r
  hgttss θ s := (G.hgttss θ s).const_mul r
  cont := continuous_const.mul G.cont
  cont_tt := continuous_const.mul G.cont_tt
  cont_ss := continuous_const.mul G.cont_ss
  cont_ttss := continuous_const.mul G.cont_ttss
  per_t s := by simp only [G.per_t]
  per_tt s := by simp only [G.per_tt]
  per_s θ := by simp only [G.per_s]
  per_ss θ := by simp only [G.per_ss]
  per_tts θ := by simp only [G.per_tts]
  per_ttss θ := by simp only [G.per_ttss]

/-- The size constant of the decay bound, `A₀₀ + A₂₀ + (P/π)²(A₀₂ + A₂₂)`. -/
def boxSize (P A00 A02 A20 A22 : ℝ) : ℝ := A00 + A20 + (P / π) ^ 2 * (A02 + A22)

theorem sq_two_P_div (P : ℝ) : ((P - -P) / (2 * π)) ^ 2 = (P / π) ^ 2 := by
  have : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-- Decay of the `s`-coefficients of a single slice. -/
theorem norm_sCoeff_le {h h' h'' : ℝ → ℂ} (hh : ∀ s, HasDerivAt h (h' s) s)
    (hh' : ∀ s, HasDerivAt h' (h'' s) s) (hc : Continuous h'') (h0 : h P = h (-P))
    (h1 : h' P = h' (-P)) {A A'' : ℝ} (hA : ∀ s, ‖h s‖ ≤ A) (hA'' : ∀ s, ‖h'' s‖ ≤ A'') (m : ℤ) :
    ‖sCoeff hP h m‖ ≤ 2 * (A + (P / π) ^ 2 * A'') / (1 + (m : ℝ) ^ 2) := by
  have := norm_fourierCoeffOn_le_decay (neg_lt_self hP) (fun s _ => hh s) (fun s _ => hh' s)
    hc.continuousOn h0 h1 (fun s _ => hA s) (fun s _ => hA'' s) m
  rwa [sq_two_P_div] at this

/-- Coefficient of the `θ`-second derivative: `c_{k,m}[g] = -(1/k²) c_{k,m}[∂θ² g]`. -/
theorem boxCoeff_eq_tt {g : ℝ → ℝ → ℂ} (G : BoxSmooth P g) {k : ℤ} (hk : k ≠ 0) (m : ℤ) :
    boxCoeff hP g k m = -((1 / (k : ℝ) ^ 2 : ℝ) : ℂ) * boxCoeff hP G.gtt k m := by
  rw [boxCoeff_swap hP G.cont, boxCoeff_swap hP G.cont_tt, sCoeff, sCoeff,
    ← fourierCoeffOn.const_mul _ _ _ (neg_lt_self hP)]
  congr 1; funext s
  rw [tCoeff, tCoeff, fourierCoeffOn_two_deriv Real.two_pi_pos hk (fun θ _ => G.hgt θ s)
    (fun θ _ => G.hgtt θ s)
    ((G.cont_tt.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    (G.per_t s) (G.per_tt s)]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have : ((2 * π - 0) / (2 * π * k)) ^ 2 = 1 / (k : ℝ) ^ 2 := by
    have : π ≠ 0 := pi_ne_zero
    field_simp; ring
  rw [this]

/-- **Decay of the box coefficients.** With `‖g‖ ≤ A₀₀`, `‖∂s²g‖ ≤ A₀₂`, `‖∂θ²g‖ ≤ A₂₀`,
`‖∂s²∂θ²g‖ ≤ A₂₂`: `‖c_{k,m}[g]‖ ≤ 4 (A₀₀ + A₂₀ + (P/π)²(A₀₂ + A₂₂)) / ((1+k²)(1+m²))`. -/
theorem norm_boxCoeff_le {g : ℝ → ℝ → ℂ} (G : BoxSmooth P g) {A00 A02 A20 A22 : ℝ}
    (h00 : ∀ θ s, ‖g θ s‖ ≤ A00) (h02 : ∀ θ s, ‖G.gss θ s‖ ≤ A02)
    (h20 : ∀ θ s, ‖G.gtt θ s‖ ≤ A20) (h22 : ∀ θ s, ‖G.gttss θ s‖ ≤ A22) (k m : ℤ) :
    ‖boxCoeff hP g k m‖ ≤
      4 * boxSize P A00 A02 A20 A22 / ((1 + (k : ℝ) ^ 2) * (1 + (m : ℝ) ^ 2)) := by
  have hA00 : 0 ≤ A00 := (norm_nonneg _).trans (h00 0 0)
  have hA02 : 0 ≤ A02 := (norm_nonneg _).trans (h02 0 0)
  have hA20 : 0 ≤ A20 := (norm_nonneg _).trans (h20 0 0)
  have hA22 : 0 ≤ A22 := (norm_nonneg _).trans (h22 0 0)
  have hm : 0 < 1 + (m : ℝ) ^ 2 := by positivity
  set X := 2 * (A00 + (P / π) ^ 2 * A02) / (1 + (m : ℝ) ^ 2)
  set Y := 2 * (A20 + (P / π) ^ 2 * A22) / (1 + (m : ℝ) ^ 2)
  have hX : ∀ θ, ‖sCoeff hP (g θ) m‖ ≤ X := fun θ =>
    norm_sCoeff_le hP (G.hgs θ) (G.hgss θ) (G.cont_ss.comp (continuous_const.prodMk continuous_id))
      (G.per_s θ) (G.per_ss θ) (h00 θ) (h02 θ) m
  have hY : ∀ θ, ‖sCoeff hP (G.gtt θ) m‖ ≤ Y := fun θ =>
    norm_sCoeff_le hP (G.hgtts θ) (G.hgttss θ)
      (G.cont_ttss.comp (continuous_const.prodMk continuous_id))
      (G.per_tts θ) (G.per_ttss θ) (h20 θ) (h22 θ) m
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have key := le_two_mul_div_one_add_sq hX0 hY0 k
    (norm_fourierCoeffOn_le Real.two_pi_pos (fun θ _ => hX θ) k) fun hk => by
      change ‖boxCoeff hP g k m‖ ≤ Y / (k : ℝ) ^ 2
      rw [boxCoeff_eq_tt hP G hk, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      calc 1 / (k : ℝ) ^ 2 * ‖boxCoeff hP G.gtt k m‖ ≤ 1 / (k : ℝ) ^ 2 * Y := by
            gcongr; exact norm_fourierCoeffOn_le Real.two_pi_pos (fun θ _ => hY θ) k
        _ = Y / (k : ℝ) ^ 2 := by ring
  refine key.trans (le_of_eq ?_)
  simp only [X, Y, boxSize]
  field_simp
  ring

/-- The weight `1/(1+n²)`. -/
def wt (n : ℤ) : ℝ := 1 / (1 + (n : ℝ) ^ 2)

theorem wt_pos (n : ℤ) : 0 < wt n := by unfold wt; positivity

theorem summable_wt : Summable wt := by
  refine Summable.of_norm_bounded_eventually (summable_one_div_int_pow.mpr one_lt_two) ?_
  have : {n : ℤ | n ≠ 0} ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite]; simp
  filter_upwards [this] with n hn
  rw [Real.norm_eq_abs, abs_of_pos (wt_pos n), wt]
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  exact one_div_le_one_div_of_le hn2 (by linarith)

/-- `Z = Σ_{n∈ℤ} 1/(1+n²)` (it equals `π coth π`, not used). -/
def wtSum : ℝ := ∑' n, wt n

theorem norm_boxCoeff_le_wt {g : ℝ → ℝ → ℂ} (G : BoxSmooth P g) {A00 A02 A20 A22 : ℝ}
    (h00 : ∀ θ s, ‖g θ s‖ ≤ A00) (h02 : ∀ θ s, ‖G.gss θ s‖ ≤ A02)
    (h20 : ∀ θ s, ‖G.gtt θ s‖ ≤ A20) (h22 : ∀ θ s, ‖G.gttss θ s‖ ≤ A22) (k m : ℤ) :
    ‖boxCoeff hP g k m‖ ≤ 4 * boxSize P A00 A02 A20 A22 * (wt k * wt m) := by
  refine (norm_boxCoeff_le hP G h00 h02 h20 h22 k m).trans (le_of_eq ?_)
  unfold wt; field_simp

theorem continuous_sCoeff {g : ℝ → ℝ → ℂ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (m : ℤ) :
    Continuous fun θ => sCoeff hP (g θ) m := by
  unfold sCoeff
  simp_rw [fourierCoeffOn_eq_integral]
  refine Continuous.const_smul ?_ _
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ s => fourier (-m) (s : AddCircle (P - -P)) • g θ s)
    (((continuous_fourier_coe (-m)).comp continuous_snd).smul hg) _ _

/-- **Pointwise convergence of the box expansion.** On `(0, 2π] × (-P, P]`,
`g(θ, s) = Σ_{(k,m) ∈ ℤ²} c_{k,m}[g] e^{ikθ} e^{iπms/P}`, the family being absolutely summable. -/
theorem hasSum_boxCoeff {g : ℝ → ℝ → ℂ} (G : BoxSmooth P g) {A00 A02 A20 A22 : ℝ}
    (h00 : ∀ θ s, ‖g θ s‖ ≤ A00) (h02 : ∀ θ s, ‖G.gss θ s‖ ≤ A02)
    (h20 : ∀ θ s, ‖G.gtt θ s‖ ≤ A20) (h22 : ∀ θ s, ‖G.gttss θ s‖ ≤ A22) {θ s : ℝ}
    (hθ : θ ∈ Ioc 0 (2 * π)) (hs : s ∈ Ioc (-P) P) :
    HasSum (fun q : ℤ × ℤ => boxCoeff hP g q.1 q.2 * (eT q.1 θ * eS P q.2 s)) (g θ s) := by
  set C := 4 * boxSize P A00 A02 A20 A22
  have hA00 : 0 ≤ A00 := (norm_nonneg _).trans (h00 0 0)
  have hA02 : 0 ≤ A02 := (norm_nonneg _).trans (h02 0 0)
  have hA20 : 0 ≤ A20 := (norm_nonneg _).trans (h20 0 0)
  have hA22 : 0 ≤ A22 := (norm_nonneg _).trans (h22 0 0)
  have hC : 0 ≤ C := by simp only [C, boxSize]; positivity
  -- step 1: the `s`-series of the slice `g θ`
  have h1 : HasSum (fun m => sCoeff hP (g θ) m * eS P m s) (g θ s) := by
    refine hasSum_fourierCoeffOn (neg_lt_self hP)
      (G.cont.comp (continuous_const.prodMk continuous_id)).continuousOn (G.per_s θ).symm ?_ hs
    refine Summable.of_norm_bounded
      ((summable_wt.mul_left (2 * (A00 + (P / π) ^ 2 * A02)))) fun m => ?_
    refine (norm_sCoeff_le hP (G.hgs θ) (G.hgss θ)
      (G.cont_ss.comp (continuous_const.prodMk continuous_id)) (G.per_s θ) (G.per_ss θ)
      (h00 θ) (h02 θ) m).trans (le_of_eq ?_)
    unfold wt; ring
  -- step 2: the `θ`-series of each `s`-coefficient
  have h2 : ∀ m, HasSum (fun k => boxCoeff hP g k m * eT k θ) (sCoeff hP (g θ) m) := by
    intro m
    refine hasSum_fourierCoeffOn Real.two_pi_pos (continuous_sCoeff hP G.cont m).continuousOn
      (by show sCoeff hP (g 0) m = sCoeff hP (g (2 * π)) m
          rw [show g (2 * π) = g 0 from funext G.per_t]) ?_ hθ
    refine Summable.of_norm_bounded (summable_wt.mul_left (C * wt m)) fun k => ?_
    refine (norm_boxCoeff_le_wt hP G h00 h02 h20 h22 k m).trans (le_of_eq ?_)
    ring
  -- step 3: absolute summability on `ℤ × ℤ`
  have hsum : Summable (fun q : ℤ × ℤ => boxCoeff hP g q.1 q.2 * (eT q.1 θ * eS P q.2 s)) := by
    have hw : Summable fun q : ℤ × ℤ => wt q.1 * wt q.2 := by
      have := summable_mul_of_summable_norm (f := wt) (g := wt)
        (summable_wt.congr fun n => (Real.norm_of_nonneg (wt_pos n).le).symm)
        (summable_wt.congr fun n => (Real.norm_of_nonneg (wt_pos n).le).symm)
      exact this
    refine Summable.of_norm_bounded (hw.mul_left C) fun q => ?_
    rw [norm_mul, norm_mul, eT, eS, norm_fourier_apply, norm_fourier_apply, mul_one, mul_one]
    exact norm_boxCoeff_le_wt hP G h00 h02 h20 h22 q.1 q.2
  -- step 4: sum fibrewise over `m`, then identify
  have hsw := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hsum.hasSum
  have hfib := hsw.prod_fiberwise fun m => by
    have := (h2 m).mul_right (eS P m s)
    simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, mul_assoc]
      using this
  rw [h1.unique hfib]
  exact hsum.hasSum

theorem summable_wt_prod : Summable fun q : ℤ × ℤ => wt q.1 * wt q.2 :=
  summable_mul_of_summable_norm (f := wt) (g := wt)
    (summable_wt.congr fun n => (Real.norm_of_nonneg (wt_pos n).le).symm)
    (summable_wt.congr fun n => (Real.norm_of_nonneg (wt_pos n).le).symm)

theorem tsum_wt_prod : ∑' q : ℤ × ℤ, wt q.1 * wt q.2 = wtSum ^ 2 := by
  rw [sq, wtSum, tsum_mul_tsum_of_summable_norm (f := wt) (g := wt)
    (summable_wt.congr fun n => (Real.norm_of_nonneg (wt_pos n).le).symm)
    (summable_wt.congr fun n => (Real.norm_of_nonneg (wt_pos n).le).symm)]

/-- Every finite partial sum of the weights is at most `Z²`. -/
theorem sum_wt_prod_le (S : Finset (ℤ × ℤ)) : ∑ q ∈ S, wt q.1 * wt q.2 ≤ wtSum ^ 2 := by
  rw [← tsum_wt_prod]
  exact summable_wt_prod.sum_le_tsum S fun q _ => (mul_pos (wt_pos q.1) (wt_pos q.2)).le

/-- **Partial sums of the expansion are uniformly bounded**: for every finite set of modes,
`‖Σ_{(k,m)∈S} c_{k,m}[g] e^{ikθ} e^{iπms/P}‖ ≤ 4 (A₀₀ + A₂₀ + (P/π)²(A₀₂ + A₂₂)) Z²`.
(Applied to `g = ∂ᵥ b(z, ·)` this is the re-summed gradient bound, once `∂ᵥ c_{k,m} = c_{k,m}[∂ᵥ b]`
is known; that identification is piece B-2b.) -/
theorem norm_sum_boxCoeff_le {g : ℝ → ℝ → ℂ} (G : BoxSmooth P g) {A00 A02 A20 A22 : ℝ}
    (h00 : ∀ θ s, ‖g θ s‖ ≤ A00) (h02 : ∀ θ s, ‖G.gss θ s‖ ≤ A02)
    (h20 : ∀ θ s, ‖G.gtt θ s‖ ≤ A20) (h22 : ∀ θ s, ‖G.gttss θ s‖ ≤ A22) (S : Finset (ℤ × ℤ))
    (θ s : ℝ) :
    ‖∑ q ∈ S, boxCoeff hP g q.1 q.2 * (eT q.1 θ * eS P q.2 s)‖ ≤
      4 * boxSize P A00 A02 A20 A22 * wtSum ^ 2 := by
  have hA00 : 0 ≤ A00 := (norm_nonneg _).trans (h00 0 0)
  have hA02 : 0 ≤ A02 := (norm_nonneg _).trans (h02 0 0)
  have hA20 : 0 ≤ A20 := (norm_nonneg _).trans (h20 0 0)
  have hA22 : 0 ≤ A22 := (norm_nonneg _).trans (h22 0 0)
  have hC : 0 ≤ 4 * boxSize P A00 A02 A20 A22 := by unfold boxSize; positivity
  calc _ ≤ ∑ q ∈ S, ‖boxCoeff hP g q.1 q.2 * (eT q.1 θ * eS P q.2 s)‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S, 4 * boxSize P A00 A02 A20 A22 * (wt q.1 * wt q.2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul, norm_mul, eT, eS, norm_fourier_apply, norm_fourier_apply, mul_one, mul_one]
        exact norm_boxCoeff_le_wt hP G h00 h02 h20 h22 q.1 q.2
    _ = 4 * boxSize P A00 A02 A20 A22 * ∑ q ∈ S, wt q.1 * wt q.2 := by rw [Finset.mul_sum]
    _ ≤ 4 * boxSize P A00 A02 A20 A22 * wtSum ^ 2 := by gcongr; exact sum_wt_prod_le S

end Box

/-! ## The amplitude `b(z, θ, s)`: coefficients small on a ball -/

section Amplitude

variable {P : ℝ} (hP : 0 < P) {E : Type*} [NormedAddCommGroup E]

/-- The constant `8 (1 + (P/π)²)`: `4 · boxSize P 1 1 1 1`. -/
def ampConst (P : ℝ) : ℝ := 8 * (1 + (P / π) ^ 2)

theorem ampConst_nonneg (P : ℝ) : 0 ≤ ampConst P := by unfold ampConst; positivity

/-- Size of `c_{k,m}(z) = c_{k,m}[b(z, ·)]` when the four angular derivatives of `b` are
`O(‖z - z₀‖)` (for instance `b(z₀, ·) = 0` and `∂_z ∂θ^a ∂s^c b` bounded by `G₀`, `a, c ∈ {0, 2}`):
`‖c_{k,m}(z)‖ ≤ 8(1 + (P/π)²) G₀ ‖z - z₀‖ / ((1+k²)(1+m²))`. -/
theorem norm_ampCoeff_le {b : E → ℝ → ℝ → ℂ} (G : ∀ z, BoxSmooth P (b z)) {z₀ : E} {G₀ : ℝ}
    (hb : ∀ z θ s, ‖b z θ s‖ ≤ G₀ * ‖z - z₀‖) (hss : ∀ z θ s, ‖(G z).gss θ s‖ ≤ G₀ * ‖z - z₀‖)
    (htt : ∀ z θ s, ‖(G z).gtt θ s‖ ≤ G₀ * ‖z - z₀‖)
    (httss : ∀ z θ s, ‖(G z).gttss θ s‖ ≤ G₀ * ‖z - z₀‖) (z : E) (k m : ℤ) :
    ‖boxCoeff hP (b z) k m‖ ≤ ampConst P * G₀ * ‖z - z₀‖ * (wt k * wt m) := by
  refine (norm_boxCoeff_le_wt hP (G z) (hb z) (hss z) (htt z) (httss z) k m).trans (le_of_eq ?_)
  unfold boxSize ampConst; ring

/-- **Smallness on the ball.** On `‖z - z₀‖ ≤ L` every coefficient obeys
`sup_{B_L} ‖c_{k,m}‖ ≤ B_{k,m} := 8(1 + (P/π)²) G₀ L /((1+k²)(1+m²))`, and every finite family of
modes has `Σ_S B_{k,m} ≤ 8(1 + (P/π)²) G₀ L Z²`, i.e. `Σ_{k,m} sup_{B_L} |c_{k,m}| = O(L)`. -/
theorem sup_ampCoeff_le {b : E → ℝ → ℝ → ℂ} (G : ∀ z, BoxSmooth P (b z)) {z₀ : E} {G₀ L : ℝ}
    (hG₀ : 0 ≤ G₀) (hL : 0 ≤ L)
    (hb : ∀ z θ s, ‖b z θ s‖ ≤ G₀ * ‖z - z₀‖) (hss : ∀ z θ s, ‖(G z).gss θ s‖ ≤ G₀ * ‖z - z₀‖)
    (htt : ∀ z θ s, ‖(G z).gtt θ s‖ ≤ G₀ * ‖z - z₀‖)
    (httss : ∀ z θ s, ‖(G z).gttss θ s‖ ≤ G₀ * ‖z - z₀‖) :
    (∀ z, ‖z - z₀‖ ≤ L → ∀ k m : ℤ,
        ‖boxCoeff hP (b z) k m‖ ≤ ampConst P * G₀ * L * (wt k * wt m)) ∧
      ∀ S : Finset (ℤ × ℤ),
        ∑ q ∈ S, ampConst P * G₀ * L * (wt q.1 * wt q.2) ≤ ampConst P * G₀ * L * wtSum ^ 2 := by
  have hA := ampConst_nonneg P
  refine ⟨fun z hz k m => (norm_ampCoeff_le hP G hb hss htt httss z k m).trans ?_, fun S => ?_⟩
  · have := (mul_pos (wt_pos k) (wt_pos m)).le
    gcongr
  · rw [← Finset.mul_sum]
    gcongr; exact sum_wt_prod_le S

/-- **B-2a headline.** For an amplitude `b(z, θ, s)` with the regularity of `BoxSmooth` in the
angles at every `z`, and angular derivatives `O(‖z - z₀‖)`:
* (expansion) `b(z, θ, s) = Σ_{(k,m)∈ℤ²} c_{k,m}(z) e^{ikθ} e^{iπms/P}` on `(0, 2π] × (-P, P]`,
  absolutely summable;
* (smallness) `sup_{‖z - z₀‖ ≤ L} ‖c_{k,m}(z)‖ ≤ B_{k,m}` with
  `Σ_{k,m} B_{k,m} = 8(1 + (P/π)²) G₀ L Z²`, `Z = Σ_{n∈ℤ} 1/(1+n²)`. -/
theorem smooth_angular_fourier_expansion {b : E → ℝ → ℝ → ℂ} (G : ∀ z, BoxSmooth P (b z))
    {z₀ : E} {G₀ L : ℝ} (hG₀ : 0 ≤ G₀) (hL : 0 ≤ L)
    (hb : ∀ z θ s, ‖b z θ s‖ ≤ G₀ * ‖z - z₀‖) (hss : ∀ z θ s, ‖(G z).gss θ s‖ ≤ G₀ * ‖z - z₀‖)
    (htt : ∀ z θ s, ‖(G z).gtt θ s‖ ≤ G₀ * ‖z - z₀‖)
    (httss : ∀ z θ s, ‖(G z).gttss θ s‖ ≤ G₀ * ‖z - z₀‖) :
    (∀ z, ∀ θ ∈ Ioc 0 (2 * π), ∀ s ∈ Ioc (-P) P,
        HasSum (fun q : ℤ × ℤ => boxCoeff hP (b z) q.1 q.2 * (eT q.1 θ * eS P q.2 s))
          (b z θ s)) ∧
      (∀ z, ‖z - z₀‖ ≤ L → ∀ k m : ℤ,
        ‖boxCoeff hP (b z) k m‖ ≤ ampConst P * G₀ * L * (wt k * wt m)) ∧
      HasSum (fun q : ℤ × ℤ => ampConst P * G₀ * L * (wt q.1 * wt q.2))
        (ampConst P * G₀ * L * wtSum ^ 2) := by
  refine ⟨fun z θ hθ s hs => hasSum_boxCoeff hP (G z) (hb z) (hss z) (htt z) (httss z) hθ hs,
    (sup_ampCoeff_le hP G hG₀ hL hb hss htt httss).1, ?_⟩
  rw [← tsum_wt_prod]
  exact summable_wt_prod.hasSum.mul_left _

end Amplitude

end MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
