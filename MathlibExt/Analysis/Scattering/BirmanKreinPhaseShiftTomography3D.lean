/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Birman–Krein phase-shift tomography for radial potentials in `ℝ³`

Honest-scope formalization of the three ingredients of Birman–Krein phase-shift tomography.

## Section 1: spectral shift function and Krein's trace formula (finite rank, exact)

* `spectralShift μ ν`: the spectral shift function `ξ(t) = #{μᵢ < t} - #{νᵢ < t}` of a free
  spectrum `μ` and a perturbed spectrum `ν` (`spectralShift_eq_count`), vanishing outside the
  convex hull of both spectra.
* `krein_trace_formula`: `∑ f(νᵢ) - ∑ f(μᵢ) = ∫ₐᵇ f'(t) ξ(t) dt` for every `C¹` function `f`.
* `krein_trace_formula_matrix`: for Hermitian `H₀`, `H` (continuous functional calculus `cfc`),
  `tr (f(H) - f(H₀)) = ∫ₐᵇ f' ξ`, and `integral_spectralShift_matrix`: `∫ ξ = tr V` for
  `H = H₀ + V`.

## Section 2: Birman–Krein formula for the truncated partial-wave S-matrix

* `sMatrix δ = diag(e^{2iδᵢ})` is unitary (`sMatrix_mem_unitaryGroup`) with
  `det = exp(2i ∑ δᵢ)` (`det_sMatrix`), one channel per index.
* `sMatrix3D N δ`: the 3D partial-wave S-matrix of a radial potential on the channels
  `(ℓ, m)`, `ℓ ≤ N`, `|m| ≤ ℓ`; `det_sMatrix3D`: `det S_N = exp(2i ∑_{ℓ ≤ N} (2ℓ+1) δ_ℓ)`
  (the `2ℓ + 1` multiplicity is forced in 3D), and `birmanKrein_partialWave`:
  `det S_N = exp(-2πi ξ_N)` with `ξ_N = -(1/π) ∑ (2ℓ+1) δ_ℓ`.
* Multi-channel witness `witness_det` / `witness_shift`: `δ₁ = π/12` alone gives
  `det S₁ = i` and `ξ₁ = -1/4 ≠ 0`.

## Section 3: Born phase shifts and radial moments

* `bornPhaseShift0 V R k = -(1/k) ∫₀ᴿ sin²(kr) V(r) dr` (first-Born s-wave phase shift,
  `-k ∫ r² j₀(kr)² V`), `radialMoment V R j = ∫₀ᴿ r^j V`.
* `tendsto_mul_bornPhaseShift0_atTop` (**high energy**, Riemann–Lebesgue):
  `k δ₀ᴮ(k) → -(1/2) M₀`.
* `tendsto_bornPhaseShift0_div` (**low energy**): `δ₀ᴮ(k)/k → -M₂`.
* `hasSum_bornPhaseShift0`: every even moment appears,
  `δ₀ᴮ(k) = -∑ₘ (-1)ᵐ 2^(2m+1) k^(2m+1) M_{2m+2} / (2m+2)!` for every `k ≠ 0`.
* Uniform-barrier witness: `bornPhaseShift0_const`, `radialMoment_const`.

## Not formalized here

The infinite-dimensional Birman–Krein theorem (trace-class `S - 1`, `det S(λ) = e^{-2πi ξ(λ)}`
for the Lebesgue-a.e. spectral shift of a Schrödinger pair) and the identification of the
partial-wave phase shifts with that `ξ` need trace-class scattering theory, absent from Mathlib.
Born phase shifts for `ℓ ≥ 1` need spherical Bessel functions `j_ℓ`, also absent.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D

open MeasureTheory Set Filter Topology

/-! ### Section 1: spectral shift function and Krein's trace formula -/

/-- Spectral shift function of two finite real spectra `μ` (free) and `ν` (perturbed). -/
noncomputable def spectralShift {n : ℕ} (μ ν : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ({x : ℝ | x ≤ ν i}.indicator (fun _ => (1 : ℝ)) t -
    {x : ℝ | x ≤ μ i}.indicator (fun _ => (1 : ℝ)) t)

/-- Eigenvalue-counting form: `ξ(t) = #{μᵢ < t} - #{νᵢ < t}`. -/
theorem spectralShift_eq_count {n : ℕ} (μ ν : Fin n → ℝ) (t : ℝ) :
    spectralShift μ ν t =
      ((Finset.univ.filter fun i => μ i < t).card : ℝ) -
        ((Finset.univ.filter fun i => ν i < t).card : ℝ) := by
  have key : ∀ c : ℝ, {x : ℝ | x ≤ c}.indicator (fun _ => (1 : ℝ)) t =
      1 - (if c < t then 1 else 0) := by
    intro c
    by_cases h : c < t
    · simp [indicator, h, not_le.mpr h]
    · simp [indicator, h, not_lt.mp h]
  simp only [spectralShift, key, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_sub_distrib]
  ring

/-- `ξ` vanishes above both spectra. -/
theorem spectralShift_eq_zero_of_le {n : ℕ} (μ ν : Fin n → ℝ) (b t : ℝ)
    (hμ : ∀ i, μ i ≤ b) (hν : ∀ i, ν i ≤ b) (ht : b < t) : spectralShift μ ν t = 0 := by
  rw [spectralShift_eq_count]
  have h1 : (Finset.univ.filter fun i => μ i < t) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => (hμ i).trans_lt ht
  have h2 : (Finset.univ.filter fun i => ν i < t) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => (hν i).trans_lt ht
  rw [h1, h2, sub_self]

/-- `ξ` vanishes at and below a common lower bound of both spectra. -/
theorem spectralShift_eq_zero_of_lt {n : ℕ} (μ ν : Fin n → ℝ) (a t : ℝ)
    (hμ : ∀ i, a ≤ μ i) (hν : ∀ i, a ≤ ν i) (ht : t ≤ a) : spectralShift μ ν t = 0 := by
  rw [spectralShift_eq_count]
  have h1 : (Finset.univ.filter fun i => μ i < t) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_lt.mpr (ht.trans (hμ i))
  have h2 : (Finset.univ.filter fun i => ν i < t) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_lt.mpr (ht.trans (hν i))
  rw [h1, h2, sub_self]

private lemma integral_indicator_ftc {f f' : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Icc a b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, {x : ℝ | x ≤ c}.indicator f' t = f c - f a := by
  rw [intervalIntegral.integral_indicator hc]
  have hsub : uIcc a c ⊆ uIcc a b := uIcc_subset_uIcc_left (by
    rw [uIcc_of_le (hc.1.trans hc.2)]; exact hc)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hf x (hsub hx))
    (hint.mono_set hsub)

/-- **Krein trace formula** (finite-dimensional, exact): for `f ∈ C¹` on `[a, b]` containing both
spectra, `∑ f(νᵢ) - ∑ f(μᵢ) = ∫ₐᵇ f'(t) ξ(t) dt`. -/
theorem krein_trace_formula {n : ℕ} (μ ν : Fin n → ℝ) {f f' : ℝ → ℝ} {a b : ℝ}
    (hμ : ∀ i, μ i ∈ Icc a b) (hν : ∀ i, ν i ∈ Icc a b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b) :
    ∑ i, f (ν i) - ∑ i, f (μ i) = ∫ t in a..b, f' t * spectralShift μ ν t := by
  have hpt : (fun t => f' t * spectralShift μ ν t) = fun t => ∑ i,
      ({x : ℝ | x ≤ ν i}.indicator f' t - {x : ℝ | x ≤ μ i}.indicator f' t) := by
    funext t
    simp only [spectralShift, Finset.mul_sum, mul_sub]
    congr 1; funext i
    simp only [indicator]; split_ifs <;> simp
  have hI : ∀ c ∈ Icc a b, IntervalIntegrable ({x : ℝ | x ≤ c}.indicator f') volume a b := by
    intro c _
    rw [intervalIntegrable_iff] at hint ⊢
    exact hint.indicator measurableSet_Iic
  rw [hpt, intervalIntegral.integral_finsetSum (fun i _ => (hI _ (hν i)).sub (hI _ (hμ i)))]
  simp only [intervalIntegral.integral_sub (hI _ (hν _)) (hI _ (hμ _)),
    integral_indicator_ftc (hν _) hf hint, integral_indicator_ftc (hμ _) hf hint]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- Krein's trace identity `∫ ξ = tr V` in eigenvalue form (`f = id`). -/
theorem integral_spectralShift {n : ℕ} (μ ν : Fin n → ℝ) {a b : ℝ}
    (hμ : ∀ i, μ i ∈ Icc a b) (hν : ∀ i, ν i ∈ Icc a b) :
    ∫ t in a..b, spectralShift μ ν t = ∑ i, ν i - ∑ i, μ i := by
  have := krein_trace_formula μ ν (f := id) (f' := fun _ => 1) hμ hν
    (fun x _ => hasDerivAt_id x) intervalIntegrable_const
  simpa using this.symm


/-- `tr f(H) = ∑ f(λᵢ)` for a Hermitian matrix `H` with eigenvalues `λᵢ`. -/
theorem trace_cfc_eq_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace = ∑ i, (f (hH.eigenvalues i) : ℂ) := by
  rw [Matrix.IsHermitian.cfc_eq hH, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← mul_assoc]
  have hu : (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  rw [hu, one_mul, Matrix.trace_diagonal]
  rfl

/-- **Krein trace formula for Hermitian matrices**: for `H₀`, `H = H₀ + V` Hermitian with spectra in
`[a, b]` and `f ∈ C¹`, `tr (f(H) - f(H₀)) = ∫ₐᵇ f'(t) ξ(t) dt`, `ξ` the spectral shift function. -/
theorem krein_trace_formula_matrix {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℂ) (h₀ : H₀.IsHermitian)
    (h : H.IsHermitian) {f f' : ℝ → ℝ} {a b : ℝ}
    (hμ : ∀ i, h₀.eigenvalues i ∈ Icc a b) (hν : ∀ i, h.eigenvalues i ∈ Icc a b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hint : IntervalIntegrable f' volume a b) :
    (cfc f H - cfc f H₀).trace =
      ((∫ t in a..b, f' t * spectralShift h₀.eigenvalues h.eigenvalues t : ℝ) : ℂ) := by
  rw [Matrix.trace_sub, trace_cfc_eq_sum H h, trace_cfc_eq_sum H₀ h₀,
    ← krein_trace_formula _ _ hμ hν hf hint]
  push_cast; ring

/-- `∫ ξ = tr V` for `H = H₀ + V`. -/
theorem integral_spectralShift_matrix {n : ℕ} (H₀ V : Matrix (Fin n) (Fin n) ℂ)
    (h₀ : H₀.IsHermitian)
    (h : (H₀ + V).IsHermitian) {a b : ℝ}
    (hμ : ∀ i, h₀.eigenvalues i ∈ Icc a b) (hν : ∀ i, h.eigenvalues i ∈ Icc a b) :
    ((∫ t in a..b, spectralShift h₀.eigenvalues h.eigenvalues t : ℝ) : ℂ) = V.trace := by
  rw [integral_spectralShift _ _ hμ hν]
  have e1 := h.trace_eq_sum_eigenvalues
  have e0 := h₀.trace_eq_sum_eigenvalues
  rw [Matrix.trace_add] at e1
  push_cast
  have e1' : H₀.trace + V.trace = ∑ i, ((h.eigenvalues i : ℝ) : ℂ) := e1
  have e0' : H₀.trace = ∑ i, ((h₀.eigenvalues i : ℝ) : ℂ) := e0
  rw [← e1', ← e0']
  ring

/-- Rank-one witness: free eigenvalue `0`, perturbed eigenvalue `1`; `ξ = 1` on `(0, 1]`. -/
theorem witness_spectralShift : spectralShift ![0] ![1] (1 / 2) = 1 := by
  rw [spectralShift_eq_count]
  norm_num [Finset.filter_singleton]

/-! ### Section 2: Birman–Krein formula for the partial-wave S-matrix -/

/-- Diagonal (partial-wave) S-matrix with phase shifts `δ`. -/
noncomputable def sMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => Complex.exp (2 * Complex.I * δ i)

/-- `det diag(e^{2iδᵢ}) = exp(2i ∑ δᵢ)`. -/
theorem det_sMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ι → ℝ) :
    (sMatrix δ).det = Complex.exp (2 * Complex.I * ∑ i, (δ i : ℂ)) := by
  rw [sMatrix, Matrix.det_diagonal, Finset.mul_sum, Complex.exp_sum]

/-- The partial-wave S-matrix is unitary. -/
theorem sMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ι → ℝ) :
    sMatrix δ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [sMatrix, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring_nf; exact Complex.exp_zero

/-- Angular-momentum channels `(ℓ, m)`, `ℓ ≤ N`, `m` running over `2ℓ + 1` values. -/
abbrev Channel (N : ℕ) := Σ ℓ : Fin (N + 1), Fin (2 * (ℓ : ℕ) + 1)

/-- Truncated 3D partial-wave S-matrix of a radial potential: each `ℓ` repeated `2ℓ+1` times. -/
noncomputable def sMatrix3D (N : ℕ) (δ : ℕ → ℝ) : Matrix (Channel N) (Channel N) ℂ :=
  sMatrix fun p : Channel N => δ p.1

/-- Partial-wave spectral shift `ξ_N = -(1/π) ∑_{ℓ ≤ N} (2ℓ+1) δ_ℓ`. -/
noncomputable def partialWaveShift (N : ℕ) (δ : ℕ → ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ ℓ ∈ Finset.range (N + 1), (2 * (ℓ : ℝ) + 1) * δ ℓ

/-- Summing a function of `ℓ` over the channels `(ℓ, m)` weights it by `2ℓ + 1`. -/
theorem sum_channel (N : ℕ) (g : ℕ → ℝ) :
    ∑ p : Channel N, g p.1 = ∑ ℓ ∈ Finset.range (N + 1), (2 * (ℓ : ℝ) + 1) * g ℓ := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => ((2 * ℓ + 1 : ℕ) : ℝ) * g ℓ)]
  push_cast; rfl

/-- **Birman–Krein, partial-wave form**: `det S_N = exp(2i ∑ (2ℓ+1) δ_ℓ) = exp(-2πi ξ_N)`. -/
theorem det_sMatrix3D (N : ℕ) (δ : ℕ → ℝ) :
    (sMatrix3D N δ).det =
      Complex.exp (2 * Complex.I * ∑ ℓ ∈ Finset.range (N + 1), (2 * (ℓ : ℂ) + 1) * δ ℓ) := by
  rw [sMatrix3D, det_sMatrix]
  congr 2
  have := sum_channel N δ
  exact_mod_cast this

/-- **Birman–Krein, partial-wave form**: `det S_N = exp(-2πi ξ_N)`. -/
theorem birmanKrein_partialWave (N : ℕ) (δ : ℕ → ℝ) :
    (sMatrix3D N δ).det = Complex.exp (-2 * Real.pi * Complex.I * partialWaveShift N δ) := by
  rw [det_sMatrix3D, partialWaveShift]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Multi-channel witness: `δ₀ = 0`, `δ₁ = π/12`; the `2ℓ+1 = 3` copies of `ℓ = 1` give
`det S₁ = exp(iπ/2) = i`, and `ξ₁ = -1/4 ≠ 0`. -/
theorem witness_det : (sMatrix3D 1 fun ℓ => if ℓ = 1 then Real.pi / 12 else 0).det = Complex.I := by
  rw [det_sMatrix3D, ← Complex.exp_pi_div_two_mul_I]
  congr 1
  simp [Finset.sum_range_succ]
  ring

theorem witness_shift :
    partialWaveShift 1 (fun ℓ => if ℓ = 1 then Real.pi / 12 else 0) = -1 / 4 := by
  simp [partialWaveShift]
  field_simp
  ring

/-! ### Section 3: Born phase shifts and radial moments -/

/-- First-Born s-wave phase shift of a radial potential `V` supported in `[0, R]`
(units `ħ²/2m = 1`): `δ₀ᴮ(k) = -k ∫₀ᴿ r² j₀(kr)² V(r) dr = -(1/k) ∫₀ᴿ sin²(kr) V(r) dr`. -/
noncomputable def bornPhaseShift0 (V : ℝ → ℝ) (R k : ℝ) : ℝ :=
  -(1 / k) * ∫ r in (0 : ℝ)..R, Real.sin (k * r) ^ 2 * V r

/-- Radial moment `M_j = ∫₀ᴿ r^j V(r) dr`. -/
noncomputable def radialMoment (V : ℝ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..R, r ^ j * V r

/-- Riemann–Lebesgue on `[0, R]`: `∫₀ᴿ cos(2kr) V(r) dr → 0` as `k → ∞`. -/
theorem tendsto_integral_cos_mul (V : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hV : IntervalIntegrable V volume 0 R) :
    Tendsto (fun k : ℝ => ∫ r in (0 : ℝ)..R, Real.cos (2 * k * r) * V r) atTop (𝓝 0) := by
  set f : ℝ → ℂ := (Ioc 0 R).indicator fun r => (V r : ℂ)
  have hfi : Integrable f := by
    have : IntegrableOn V (Ioc 0 R) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hV
    exact (this.ofReal (𝕜 := ℂ)).integrable_indicator measurableSet_Ioc
  have h1 := Real.tendsto_integral_exp_smul_cocompact f
  have h2 : Tendsto (fun k : ℝ => k / Real.pi) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact
  have h3 := (Complex.continuous_re.tendsto 0).comp (h1.comp h2)
  rw [Complex.zero_re] at h3
  refine h3.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [show ∀ z : ℂ, z.re = RCLike.re z from fun _ => rfl, ← integral_re]
  · rw [intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioc]
    congr 1; funext r
    simp only [f, indicator]
    split_ifs
    · rw [RCLike.re_to_complex, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
        Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
      have hθ : 2 * Real.pi * -(r * (k / Real.pi)) = -(2 * k * r) := by
        field_simp
      rw [hθ, Real.cos_neg]
    · simp
  · exact hfi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun r => by simp)

/-- `k δ₀ᴮ(k) = -(1/2) ∫ V + (1/2) ∫ cos(2kr) V` for `k ≠ 0`. -/
theorem mul_bornPhaseShift0 (V : ℝ → ℝ) {R k : ℝ} (hk : k ≠ 0)
    (hV : IntervalIntegrable V volume 0 R) :
    k * bornPhaseShift0 V R k = -(1 / 2) * (∫ r in (0 : ℝ)..R, V r) +
      (1 / 2) * ∫ r in (0 : ℝ)..R, Real.cos (2 * k * r) * V r := by
  have hs : ∀ r, Real.sin (k * r) ^ 2 * V r =
      (1 / 2) * V r - (1 / 2) * (Real.cos (2 * k * r) * V r) :=
    fun r => by
      have := Real.cos_sq_add_sin_sq (k * r)
      have h2 : Real.cos (2 * k * r) = 1 - 2 * Real.sin (k * r) ^ 2 := by
        rw [show 2 * k * r = 2 * (k * r) by ring, Real.cos_two_mul]; nlinarith
      rw [h2]; ring
  have hc : IntervalIntegrable (fun r => Real.cos (2 * k * r) * V r) volume 0 R :=
    hV.continuousOn_mul (by fun_prop)
  rw [bornPhaseShift0]
  simp_rw [hs]
  rw [intervalIntegral.integral_sub (hV.const_mul _) (hc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  field_simp
  ring

/-- **High-energy Born phase-shift asymptotics**: `k δ₀ᴮ(k) → -(1/2) ∫₀ᴿ V = -(1/2) M₀`. -/
theorem tendsto_mul_bornPhaseShift0_atTop (V : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hV : IntervalIntegrable V volume 0 R) :
    Tendsto (fun k => k * bornPhaseShift0 V R k) atTop (𝓝 (-(1 / 2) * radialMoment V R 0)) := by
  have h := ((tendsto_integral_cos_mul V hR hV).const_mul (1 / 2)).const_add
    (-(1 / 2) * ∫ r in (0 : ℝ)..R, V r)
  rw [mul_zero, add_zero] at h
  have hM : radialMoment V R 0 = ∫ r in (0 : ℝ)..R, V r := by simp [radialMoment]
  rw [hM]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [mul_bornPhaseShift0 V hk.ne' hV]

/-- **Low-energy Born phase-shift asymptotics**: `δ₀ᴮ(k) / k → -M₂ = -∫₀ᴿ r² V`. -/
theorem tendsto_bornPhaseShift0_div (V : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hV : IntervalIntegrable V volume 0 R) :
    Tendsto (fun k => bornPhaseShift0 V R k / k) (𝓝[≠] 0) (𝓝 (-radialMoment V R 2)) := by
  have key : ∀ k ≠ 0, bornPhaseShift0 V R k / k =
      -∫ r in (0 : ℝ)..R, (Real.sin (k * r) / k) ^ 2 * V r := by
    intro k hk
    have e : ∀ r, (Real.sin (k * r) / k) ^ 2 * V r = (1 / k ^ 2) * (Real.sin (k * r) ^ 2 * V r) :=
      fun r => by field_simp
    simp_rw [e]
    rw [bornPhaseShift0, intervalIntegral.integral_const_mul]
    field_simp
  have hlim : Tendsto (fun k => ∫ r in (0 : ℝ)..R, (Real.sin (k * r) / k) ^ 2 * V r) (𝓝[≠] 0)
      (𝓝 (∫ r in (0 : ℝ)..R, r ^ 2 * V r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun r => R ^ 2 * |V r|) ?_ ?_ (hV.abs.const_mul _) ?_
    · rw [uIoc_of_le hR]
      exact Eventually.of_forall fun k =>
        (hV.continuousOn_mul (g := fun r => (Real.sin (k * r) / k) ^ 2)
          (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with k hk
      refine Eventually.of_forall fun r hr => ?_
      rw [uIoc_of_le hR] at hr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      gcongr
      have h1 : |Real.sin (k * r) / k| ≤ r := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hk)]
        have := Real.abs_sin_le_abs (x := k * r)
        rw [abs_mul, abs_of_pos hr.1] at this; linarith
      exact h1.trans hr.2
    · refine Eventually.of_forall fun r _ => ?_
      have hd : HasDerivAt (fun k => Real.sin (k * r)) (Real.cos (0 * r) * r) 0 :=
        ((hasDerivAt_id 0).mul_const r).sin.congr_deriv (by simp)
      have := hd.tendsto_slope_zero
      simp only [zero_add, zero_mul, Real.sin_zero, sub_zero, Real.cos_zero, one_mul,
        smul_eq_mul] at this
      have h2 : Tendsto (fun k => Real.sin (k * r) / k) (𝓝[≠] 0) (𝓝 r) :=
        this.congr fun k => by rw [inv_mul_eq_div]
      exact (h2.pow 2).mul_const (V r)
  have := hlim.neg
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [key k hk]

/-- Power series `sin² x = ∑ₘ (-1)ᵐ 2^(2m+1) x^(2m+2) / (2m+2)!`. -/
theorem hasSum_sin_sq (x : ℝ) :
    HasSum (fun m : ℕ => (-1) ^ m * 2 ^ (2 * m + 1) * x ^ (2 * m + 2) / (2 * m + 2).factorial)
      (Real.sin x ^ 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos (2 * x))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one] at h
  have h2 := h.mul_left (-(1 / 2))
  have hs : Real.sin x ^ 2 = -(1 / 2) * (Real.cos (2 * x) - 1) := by
    rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq x
  rw [hs]
  refine h2.congr_fun fun m => ?_
  rw [show 2 * (m + 1) = 2 * m + 2 by ring]
  ring

/-- **All even radial moments in the Born s-wave phase shift**: for every `k ≠ 0`,
`δ₀ᴮ(k) = -∑ₘ (-1)ᵐ 2^(2m+1) k^(2m+1) M_{2m+2} / (2m+2)!`. -/
theorem hasSum_bornPhaseShift0 (V : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hV : IntervalIntegrable V volume 0 R) {k : ℝ} (hk : k ≠ 0) :
    HasSum (fun m : ℕ => -((-1) ^ m * 2 ^ (2 * m + 1) / (2 * m + 2).factorial) *
      k ^ (2 * m + 1) * radialMoment V R (2 * m + 2)) (bornPhaseShift0 V R k) := by
  set c : ℕ → ℝ := fun m => (2 * |k| * R) ^ (2 * m + 2) / (2 * m + 2).factorial
  have hc : Summable c := by
    have := Real.summable_pow_div_factorial (2 * |k| * R)
    exact this.comp_injective (i := fun m => 2 * m + 2) (fun a b h => by simpa using h)
  let F : ℕ → ℝ → ℝ := fun m r => (-1 : ℝ) ^ m * 2 ^ (2 * m + 1) * (k * r) ^ (2 * m + 2) /
      ((2 * m + 2).factorial : ℝ) * V r
  have hmeas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (uIoc 0 R)) := by
    intro m
    have hg : ContinuousOn (fun r : ℝ => (-1 : ℝ) ^ m * 2 ^ (2 * m + 1) * (k * r) ^ (2 * m + 2) /
        ((2 * m + 2).factorial : ℝ)) (uIcc 0 R) := by fun_prop
    rw [uIoc_of_le hR]
    exact (hV.continuousOn_mul hg).aestronglyMeasurable
  have hbd : ∀ m, ∀ᵐ r ∂volume, r ∈ uIoc 0 R → ‖F m r‖ ≤ c m * |V r| := by
    intro m
    refine Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hR] at hr
    simp only [F, c]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_two]
    gcongr ?_ / _
    rw [abs_pow, abs_mul, abs_of_pos hr.1, mul_pow, mul_pow, mul_pow]
    have h1 : (2 : ℝ) ^ (2 * m + 1) ≤ 2 ^ (2 * m + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : r ^ (2 * m + 2) ≤ R ^ (2 * m + 2) := pow_le_pow_left₀ hr.1.le hr.2 _
    have h3 : 0 ≤ |k| ^ (2 * m + 2) * r ^ (2 * m + 2) := by
      have := hr.1.le; positivity
    calc 2 ^ (2 * m + 1) * (|k| ^ (2 * m + 2) * r ^ (2 * m + 2))
        ≤ 2 ^ (2 * m + 2) * (|k| ^ (2 * m + 2) * R ^ (2 * m + 2)) := by gcongr
      _ = _ := by ring
  have hsm : ∀ᵐ r ∂volume, r ∈ uIoc 0 R → Summable fun m => c m * |V r| :=
    Eventually.of_forall fun r _ => hc.mul_right _
  have hint : IntervalIntegrable (fun r => ∑' m, c m * |V r|) volume 0 R := by
    simp_rw [tsum_mul_right]
    exact hV.abs.const_mul _
  have hlim : ∀ᵐ r ∂volume, r ∈ uIoc 0 R →
      HasSum (fun m => F m r) (Real.sin (k * r) ^ 2 * V r) :=
    Eventually.of_forall fun r _ => (hasSum_sin_sq (k * r)).mul_right (V r)
  have hI := intervalIntegral.hasSum_integral_of_dominated_convergence _ hmeas hbd hsm hint hlim
  have h2 := hI.mul_left (-(1 / k))
  refine h2.congr_fun fun m => ?_
  simp only [radialMoment]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext r
  simp only [F]
  rw [mul_pow]
  field_simp
  ring

/-- Uniform-barrier witness `V ≡ V₀` on `[0, R]`: closed-form Born phase shift. -/
theorem bornPhaseShift0_const (V₀ R : ℝ) {k : ℝ} (hk : k ≠ 0) :
    bornPhaseShift0 (fun _ => V₀) R k =
      -V₀ * (k * R - Real.sin (k * R) * Real.cos (k * R)) / (2 * k ^ 2) := by
  rw [bornPhaseShift0, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hk, integral_sin_sq]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, smul_eq_mul]
  field_simp
  ring

/-- Radial moments of the uniform barrier: `M_j = V₀ R^(j+1) / (j+1)`. -/
theorem radialMoment_const (V₀ R : ℝ) (j : ℕ) :
    radialMoment (fun _ => V₀) R j = V₀ * R ^ (j + 1) / (j + 1) := by
  rw [radialMoment, intervalIntegral.integral_mul_const, integral_pow]
  simp
  ring

end MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D
