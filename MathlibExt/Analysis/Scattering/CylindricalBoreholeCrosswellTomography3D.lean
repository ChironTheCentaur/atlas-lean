/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cylindrical borehole crosswell diffraction tomography in 3D (Born level)

Sources sit in one vertical borehole and receivers in another; the well-to-well axis is `e₀`
and depth is coordinate `2`. A propagating wave with depth wavenumber `p ∈ [-k, k]` and azimuth
`θ` about the borehole axis has wave vector (Devaney's cylindrical `(k_z, θ)` coordinates)
`wavevector k p θ = (γ(p) cos θ, γ(p) sin θ, p)`, `γ(p) = √(k² - p²)`. Waves that travel from
the source well to the receiver well have `cos θ ≥ 0`, i.e. lie on the forward hemisphere.

The Born datum for source `s` and receiver `r` is modelled as `∫ e^{-i⟨r - s, x⟩} η(x) dx`
(`bornData`), i.e. the Fourier transform of the contrast at `K = r - s`; this file does **not**
derive that formula from a Green's function.

## Main results

* `mem_hemisphere_iff`: the `(k_z, θ)` parametrisation with `p ∈ [-k, k]`, `θ ∈ [-π/2, π/2]`
  covers exactly the forward hemisphere (inverse map: `p = v 2`, `θ = arg (v 0 + i v 1)`).
* `mem_coverage_iff`: **exact Fourier coverage** — `K` is a difference of two forward wave
  vectors iff `‖K‖² ≤ 2 k ‖K_⊥‖` (a horn torus about the well-to-well axis), with the explicit
  realising pair `sourceOf`, `receiverOf`.
* Missing cone: `compl_coverage` (complement = `missingRegion`, an explicit set),
  `not_mem_coverage_of_perpNorm_eq_zero` (the well-to-well axis is never seen),
  `smul_mem_coverage_iff` (along a unit direction at angle `ψ` to the axis the coverage is
  exactly `ρ ≤ 2 k sin ψ`), `norm_le_of_mem_coverage_of_perpNorm_le` (cone resolution).
* `inner_wavevector_cyl`, `planeWave_vertical_array`: cylindrical factorisation of the incident
  phase `a γ(p) cos(t - θ) + p z`, and depth dependence `e^{i p z}` along any vertical array.
* `devaneyRecon_crosswellData`, `eq_of_crosswellData_eq`: Devaney-type backpropagation from the
  `(k_z, θ)` data recovers every contrast band-limited to the coverage, hence uniqueness.
* `norm_devaneyRecon_sub_le`: Lipschitz stability in sup norm, constant `|coverage/(2π)|`.
* `exists_invisible`: a nonzero Schwartz contrast with identically zero crosswell data.
* `cylindricalBoreholeCrosswellTomography3D`: the bundle.

## Not attacked

Hankel/Bessel functions, the line-source Green's function `(i/4) H₀⁽¹⁾(γ ρ)` and its
Sommerfeld/Weyl plane-wave expansion, Jacobi–Anger, the Jacobian-weighted backpropagation
integral over `(k_z, θ)` (the reconstruction here is assembled in `K`-space through the explicit
pair map), evanescent waves (`|p| > k`), multiple scattering, and recovery beyond band-limited
contrasts (e.g. analytic continuation for compactly supported contrasts).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D

open Real Complex MeasureTheory Set Metric
open scoped RealInnerProductSpace FourierTransform ContDiff SchwartzMap

/-- Physical space `ℝ³`; coordinate `0` is the well-to-well axis, coordinate `2` is depth. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point with coordinates `(a, b, c)`. -/
def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp]
theorem mk3_zero (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp]
theorem mk3_one (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp]
theorem mk3_two (a b c : ℝ) : mk3 a b c 2 = c := rfl

theorem norm_sq_eq (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Norm of the component of `K` transverse to the well-to-well axis `e₀`. -/
def perpNorm (K : E3) : ℝ := √(K 1 ^ 2 + K 2 ^ 2)

theorem perpNorm_nonneg (K : E3) : 0 ≤ perpNorm K := Real.sqrt_nonneg _

theorem perpNorm_sq (K : E3) : perpNorm K ^ 2 = K 1 ^ 2 + K 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem perpNorm_le_norm (K : E3) : perpNorm K ≤ ‖K‖ := by
  have h := norm_sq_eq K
  have := perpNorm_sq K
  nlinarith [perpNorm_nonneg K, norm_nonneg K, sq_nonneg (K 0)]

/-- Horizontal wavenumber `γ(p) = √(k² - p²)` of a propagating wave with depth wavenumber `p`. -/
def horizWavenumber (k p : ℝ) : ℝ := √(k ^ 2 - p ^ 2)

/-- Devaney's cylindrical `(k_z, θ)` parametrisation of a wave vector: depth wavenumber `p`,
azimuth `θ` about the borehole axis. -/
def wavevector (k p θ : ℝ) : E3 :=
  mk3 (horizWavenumber k p * Real.cos θ) (horizWavenumber k p * Real.sin θ) p

/-- Wave vectors of propagating waves travelling from the source well towards the receiver well
(`v 0 ≥ 0`): a closed hemisphere of the Ewald sphere of radius `k`. -/
def hemisphere (k : ℝ) : Set E3 := {v | ‖v‖ = k ∧ 0 ≤ v 0}

/-- Crosswell aperture in `(k_z, θ)`: `p ∈ [-k, k]` (no evanescent waves), `θ ∈ [-π/2, π/2]`. -/
def Aperture (k p θ : ℝ) : Prop := p ∈ Icc (-k) k ∧ θ ∈ Icc (-(π / 2)) (π / 2)

/-- Born-level crosswell Fourier coverage: differences `r - s` of receiver and source wave
vectors, both in the forward hemisphere. -/
def coverage (k : ℝ) : Set E3 := {K | ∃ s ∈ hemisphere k, ∃ r ∈ hemisphere k, K = r - s}

/-- The missing region (explicit set): `2 k ‖K_⊥‖ < ‖K‖²`. -/
def missingRegion (k : ℝ) : Set E3 := {K | 2 * k * perpNorm K < ‖K‖ ^ 2}

theorem norm_wavevector_sq {k p : ℝ} (hp : p ∈ Icc (-k) k) (θ : ℝ) :
    ‖wavevector k p θ‖ ^ 2 = k ^ 2 := by
  have hkp : 0 ≤ k ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
  rw [norm_sq_eq]
  simp only [wavevector, mk3_zero, mk3_one, mk3_two, horizWavenumber]
  have := Real.sq_sqrt hkp
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (√(k ^ 2 - p ^ 2) ^ 2) * this + Real.sq_sqrt hkp

theorem wavevector_mem_hemisphere {k p θ : ℝ} (hk : 0 ≤ k) (h : Aperture k p θ) :
    wavevector k p θ ∈ hemisphere k := by
  refine ⟨?_, ?_⟩
  · have := norm_wavevector_sq h.1 θ
    exact (sq_eq_sq₀ (norm_nonneg _) hk).1 this
  · simp only [wavevector, mk3_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc h.2)

/-- The `(k_z, θ)` coordinates of a wave vector: depth wavenumber and azimuth. -/
def azimuth (v : E3) : ℝ := Complex.arg ⟨v 0, v 1⟩

theorem aperture_of_mem_hemisphere {k : ℝ} {v : E3} (hv : v ∈ hemisphere k) :
    Aperture k (v 2) (azimuth v) := by
  obtain ⟨hn, h0⟩ := hv
  have hk : 0 ≤ k := hn ▸ norm_nonneg v
  have hs := norm_sq_eq v
  rw [hn] at hs
  refine ⟨?_, ?_⟩
  · have h2 : v 2 ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have := abs_le_of_sq_le_sq' h2 hk
    exact ⟨this.1, this.2⟩
  · have : |Complex.arg ⟨v 0, v 1⟩| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 h0
    exact ⟨(abs_le.1 this).1, (abs_le.1 this).2⟩

theorem wavevector_azimuth {k : ℝ} {v : E3} (hv : v ∈ hemisphere k) :
    wavevector k (v 2) (azimuth v) = v := by
  obtain ⟨hn, -⟩ := hv
  have hs := norm_sq_eq v
  rw [hn] at hs
  have hγ : horizWavenumber k (v 2) = ‖(⟨v 0, v 1⟩ : ℂ)‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, horizWavenumber]
    congr 1
    linarith
  have h0 := Complex.norm_mul_cos_arg (⟨v 0, v 1⟩ : ℂ)
  have h1 := Complex.norm_mul_sin_arg (⟨v 0, v 1⟩ : ℂ)
  ext i
  fin_cases i <;> simp [wavevector, azimuth, hγ, h0, h1]

/-- Devaney's `(k_z, θ)` parametrisation covers exactly the forward hemisphere. -/
theorem mem_hemisphere_iff {k : ℝ} (hk : 0 ≤ k) (v : E3) :
    v ∈ hemisphere k ↔ ∃ p θ, Aperture k p θ ∧ v = wavevector k p θ := by
  constructor
  · intro hv
    exact ⟨v 2, azimuth v, aperture_of_mem_hemisphere hv, (wavevector_azimuth hv).symm⟩
  · rintro ⟨p, θ, h, rfl⟩
    exact wavevector_mem_hemisphere hk h

/-- Coordinate inequality behind the necessity half of the coverage theorem. -/
theorem coverage_core (a0 a1 a2 b0 b1 b2 k : ℝ) (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = k ^ 2)
    (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = k ^ 2) (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) :
    ((a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2) ^ 2 ≤
      4 * k ^ 2 * ((a1 - b1) ^ 2 + (a2 - b2) ^ 2) := by
  set K0 := a0 - b0
  set K1 := a1 - b1
  set K2 := a2 - b2
  set c0 := a0 + b0
  set c1 := a1 + b1
  set c2 := a2 + b2
  have horth : c0 * K0 = -(c1 * K1 + c2 * K2) := by
    simp only [K0, K1, K2, c0, c1, c2]; linear_combination ha - hb
  have h4k : 4 * k ^ 2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + K0 ^ 2 + K1 ^ 2 + K2 ^ 2 := by
    simp only [K0, K1, K2, c0, c1, c2]; linear_combination (-2) * ha - 2 * hb
  have h2 : c0 ^ 2 * K0 ^ 2 ≤ (c1 ^ 2 + c2 ^ 2) * (K1 ^ 2 + K2 ^ 2) := by
    have : (c0 * K0) ^ 2 = (c1 * K1 + c2 * K2) ^ 2 := by rw [horth]; ring
    nlinarith [sq_nonneg (c1 * K2 - c2 * K1)]
  have h3 : K0 ^ 2 ≤ c0 ^ 2 := by
    simp only [K0, c0]; nlinarith [mul_nonneg ha0 hb0]
  have h5 : K0 ^ 2 * K0 ^ 2 ≤ c0 ^ 2 * K0 ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h6 : K0 ^ 2 * (K1 ^ 2 + K2 ^ 2) ≤ c0 ^ 2 * (K1 ^ 2 + K2 ^ 2) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  rw [h4k]
  nlinarith [h2, h5, h6]

/-- **Necessity**: every crosswell Born frequency lies in the horn torus `‖K‖² ≤ 2k‖K_⊥‖`. -/
theorem norm_sq_le_of_mem_coverage {k : ℝ} {K : E3} (hK : K ∈ coverage k) :
    ‖K‖ ^ 2 ≤ 2 * k * perpNorm K := by
  obtain ⟨s, ⟨hsn, hs0⟩, r, ⟨hrn, hr0⟩, rfl⟩ := hK
  have hk : 0 ≤ k := hsn ▸ norm_nonneg s
  have ha := norm_sq_eq r
  have hb := norm_sq_eq s
  rw [hrn] at ha
  rw [hsn] at hb
  have hcore := coverage_core (r 0) (r 1) (r 2) (s 0) (s 1) (s 2) k ha.symm hb.symm hr0 hs0
  have hN := norm_sq_eq (r - s)
  have hP := perpNorm_sq (r - s)
  simp only [PiLp.sub_apply] at hN hP
  rw [← hN, ← hP] at hcore
  have hT : 0 ≤ 2 * k * perpNorm (r - s) := mul_nonneg (by linarith) (perpNorm_nonneg _)
  nlinarith [sq_nonneg (‖r - s‖ ^ 2 - 2 * k * perpNorm (r - s)), sq_nonneg (‖r - s‖)]

/-- The well-to-well unit vector `e₀`. -/
def e0 : E3 := mk3 1 0 0

@[simp]
theorem e0_zero : e0 0 = 1 := rfl

theorem inner_e0 (K : E3) : ⟪K, e0⟫ = K 0 := by simp [e0, inner_eq]

theorem norm_e0 : ‖e0‖ = 1 := by
  have h : ‖e0‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq]; simp [e0]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The midpoint `(r + s)/2` of the explicit source/receiver pair realising a frequency `K`:
orthogonal to `K`, of length `√(k² - ‖K‖²/4)`, tilted as far towards `e₀` as possible. -/
def pairCentre (k : ℝ) (K : E3) : E3 :=
  if perpNorm K = 0 then k • e0 else
    (√(k ^ 2 - ‖K‖ ^ 2 / 4) * ‖K‖ / perpNorm K) • (e0 - (K 0 / ‖K‖ ^ 2) • K)

/-- Explicit receiver wave vector realising `K`. -/
def receiverOf (k : ℝ) (K : E3) : E3 := pairCentre k K + (1 / 2 : ℝ) • K

/-- Explicit source wave vector realising `K`. -/
def sourceOf (k : ℝ) (K : E3) : E3 := pairCentre k K - (1 / 2 : ℝ) • K

theorem receiverOf_sub_sourceOf (k : ℝ) (K : E3) : receiverOf k K - sourceOf k K = K := by
  simp only [receiverOf, sourceOf]; module

/-- **Sufficiency**, with an explicit pair: if `‖K‖² ≤ 2k‖K_⊥‖` then `sourceOf k K` and
`receiverOf k K` lie in the forward hemisphere. -/
theorem pair_mem_hemisphere {k : ℝ} (hk : 0 ≤ k) {K : E3} (hK : ‖K‖ ^ 2 ≤ 2 * k * perpNorm K) :
    sourceOf k K ∈ hemisphere k ∧ receiverOf k K ∈ hemisphere k := by
  by_cases hn : perpNorm K = 0
  · have hK0 : K = 0 := by
      rw [hn, mul_zero] at hK
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hK (by positivity)))
    subst hK0
    have hc : pairCentre k 0 = k • e0 := by simp [pairCentre, perpNorm]
    have hmem : k • e0 ∈ hemisphere k := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_nonneg hk]
      · simp [hk]
    simp only [sourceOf, receiverOf, hc, smul_zero, sub_zero, add_zero]
    exact ⟨hmem, hmem⟩
  have hnpos : 0 < perpNorm K := lt_of_le_of_ne (perpNorm_nonneg K) (Ne.symm hn)
  set m := ‖K‖ with hm
  set n := perpNorm K with hn'
  have hmpos : 0 < m := lt_of_lt_of_le hnpos (perpNorm_le_norm K)
  have hmn : m ^ 2 = K 0 ^ 2 + n ^ 2 := by rw [hm, norm_sq_eq, hn', perpNorm_sq]; ring
  have hm2k : m ≤ 2 * k := by
    have : m ^ 2 ≤ 2 * k * m :=
      hK.trans (mul_le_mul_of_nonneg_left (perpNorm_le_norm K) (by linarith))
    nlinarith
  set ρ := √(k ^ 2 - m ^ 2 / 4) with hρ
  have hρsq : ρ ^ 2 = k ^ 2 - m ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set u : E3 := e0 - (K 0 / m ^ 2) • K with hu
  have hKu : ⟪K, u⟫ = 0 := by
    rw [hu, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_e0]
    field_simp; ring
  have hu0 : u 0 = n ^ 2 / m ^ 2 := by
    simp only [hu, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0_zero]
    field_simp; linear_combination hmn
  have huu : ‖u‖ ^ 2 = n ^ 2 / m ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪u, u⟫ = ⟪e0, u⟫ - (K 0 / m ^ 2) * ⟪K, u⟫ := by
      nth_rewrite 1 [hu]
      rw [inner_sub_left, real_inner_smul_left]
    rw [this, hKu, mul_zero, sub_zero, real_inner_comm, inner_e0, hu0]
  set t := ρ * m / n with ht
  have hc : pairCentre k K = t • u := by 
    unfold pairCentre
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ perpNorm K = 0 from hn))]
  have hcK : ⟪t • u, K⟫ = 0 := by rw [inner_smul_left, real_inner_comm, hKu]; simp
  have hcc : ‖t • u‖ ^ 2 = ρ ^ 2 := by
    rw [norm_smul, mul_pow, huu, Real.norm_eq_abs, sq_abs, ht]; field_simp
  have hc0 : (t • u) 0 = ρ * n / m := by
    simp only [PiLp.smul_apply, smul_eq_mul, hu0, ht]; field_simp
  -- the forward condition `|K 0| / 2 ≤ c 0`
  have hfwd : |K 0| / 2 ≤ ρ * n / m := by
    have hrhs : 0 ≤ ρ * n / m := by positivity
    have hsq : (|K 0| / 2) ^ 2 ≤ (ρ * n / m) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, hρsq, sq_abs, le_div_iff₀ (by positivity)]
      have h4 : m ^ 2 * m ^ 2 ≤ 4 * k ^ 2 * n ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hK
        nlinarith [this]
      nlinarith [h4, hmn]
    exact abs_le_of_sq_le_sq' hsq hrhs |>.2 |> fun h => by
      nlinarith [abs_le_of_sq_le_sq' hsq hrhs, le_abs_self (|K 0| / 2)]
  have hnormsq : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖t • u + (σ / 2) • K‖ ^ 2 = k ^ 2 := by
    intro σ hσ
    rw [norm_add_sq_real, hcc, inner_smul_right, hcK, mul_zero, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hρsq]
    rcases hσ with rfl | rfl <;> ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := hnormsq (-1) (Or.inr rfl)
    rw [sourceOf, hc, sub_eq_add_neg, ← neg_smul]
    refine (sq_eq_sq₀ (norm_nonneg _) hk).1 ?_
    convert this using 3; norm_num
  · simp only [sourceOf, hc, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc0 ⊢
    rw [hc0]; linarith [neg_abs_le (K 0), le_abs_self (K 0)]
  · have := hnormsq 1 (Or.inl rfl)
    rw [receiverOf, hc]
    refine (sq_eq_sq₀ (norm_nonneg _) hk).1 ?_
    convert this using 3
  · simp only [receiverOf, hc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc0 ⊢
    rw [hc0]; linarith [neg_abs_le (K 0), le_abs_self (K 0)]

/-- **Exact crosswell coverage (horn torus)**: for `k ≥ 0`, a frequency `K` is a difference of
two forward wave vectors iff `‖K‖² ≤ 2 k ‖K_⊥‖`. -/
theorem mem_coverage_iff {k : ℝ} (hk : 0 ≤ k) (K : E3) :
    K ∈ coverage k ↔ ‖K‖ ^ 2 ≤ 2 * k * perpNorm K := by
  refine ⟨norm_sq_le_of_mem_coverage, fun h => ?_⟩
  obtain ⟨hs, hr⟩ := pair_mem_hemisphere hk h
  exact ⟨_, hs, _, hr, (receiverOf_sub_sourceOf k K).symm⟩

/-! ### Missing cone -/

theorem norm_le_of_mem_coverage {k : ℝ} {K : E3} (hK : K ∈ coverage k) : ‖K‖ ≤ 2 * k := by
  have h := norm_sq_le_of_mem_coverage hK
  have hk : 0 ≤ k := by
    obtain ⟨s, ⟨hs, -⟩, -⟩ := hK
    exact hs ▸ norm_nonneg s
  have := mul_le_mul_of_nonneg_left (perpNorm_le_norm K) (by linarith : 0 ≤ 2 * k)
  nlinarith [norm_nonneg K]

/-- The missing region is exactly the complement of the coverage. -/
theorem compl_coverage {k : ℝ} (hk : 0 ≤ k) : (coverage k)ᶜ = missingRegion k := by
  ext K
  simp only [mem_compl_iff, mem_coverage_iff hk, missingRegion, mem_ofPred_eq, not_le]

theorem perpNorm_smul (ρ : ℝ) (K : E3) : perpNorm (ρ • K) = |ρ| * perpNorm K := by
  simp only [perpNorm, PiLp.smul_apply, smul_eq_mul]
  rw [show (ρ * K 1) ^ 2 + (ρ * K 2) ^ 2 = ρ ^ 2 * (K 1 ^ 2 + K 2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Directional resolution limit**: along a unit direction `u` making angle `ψ` with the
well-to-well axis (`‖u_⊥‖ = sin ψ`), crosswell data reach exactly the frequencies
`ρ ≤ 2 k sin ψ`. -/
theorem smul_mem_coverage_iff {k : ℝ} (hk : 0 ≤ k) {u : E3} (hu : ‖u‖ = 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ρ • u ∈ coverage k ↔ ρ ≤ 2 * k * perpNorm u := by
  rw [mem_coverage_iff hk, norm_smul, perpNorm_smul, hu, Real.norm_eq_abs, abs_of_pos hρ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Missing cone**: the nonzero frequencies on the well-to-well axis are never observed. -/
theorem not_mem_coverage_of_perpNorm_eq_zero {k : ℝ} (hk : 0 ≤ k) {K : E3} (hK : K ≠ 0)
    (h : perpNorm K = 0) : K ∉ coverage k := by
  rw [mem_coverage_iff hk, h, mul_zero, not_le]
  exact pow_pos (norm_pos_iff.2 hK) 2

/-- **Cone resolution**: inside the cone `‖K_⊥‖ ≤ t ‖K‖` around the well-to-well axis, observed
frequencies have `‖K‖ ≤ 2 k t`. -/
theorem norm_le_of_mem_coverage_of_perpNorm_le {k t : ℝ} {K : E3} (hK : K ∈ coverage k)
    (hk : 0 ≤ k) (ht0 : 0 ≤ t) (ht : perpNorm K ≤ t * ‖K‖) : ‖K‖ ≤ 2 * k * t := by
  have h := norm_sq_le_of_mem_coverage hK
  rcases (norm_nonneg K).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 2 * k)
    nlinarith

/-! ### Vertical-array and cylindrical factorisation of the incident field -/

/-- The point at radius `a`, azimuth `t`, depth `z` around a borehole on the `x₂`-axis. -/
def cyl (a t z : ℝ) : E3 := mk3 (a * Real.cos t) (a * Real.sin t) z

/-- Cylindrical factorisation of the incident phase: `⟨s, x⟩ = a γ(p) cos(t - θ) + p z`. -/
theorem inner_wavevector_cyl (k p θ a t z : ℝ) :
    ⟪wavevector k p θ, cyl a t z⟫ = a * horizWavenumber k p * Real.cos (t - θ) + p * z := by
  simp only [inner_eq, wavevector, cyl, mk3_zero, mk3_one, mk3_two, Real.cos_sub]
  ring

/-- Along a vertical array through `x₀`, a crosswell plane wave depends on depth only through
`e^{i p z}`: the depth Fourier variable of the array is the vertical wavenumber `p`. -/
theorem planeWave_vertical_array (k p θ z : ℝ) (x₀ : E3) :
    Complex.exp (⟪wavevector k p θ, x₀ + mk3 0 0 z⟫ * I) =
      Complex.exp (⟪wavevector k p θ, x₀⟫ * I) * Complex.exp (p * z * I) := by
  rw [← Complex.exp_add, inner_add_right]
  congr 1
  simp only [inner_eq, wavevector, mk3_zero, mk3_one, mk3_two]
  push_cast; ring

/-! ### Born data and Devaney backpropagation in `(k_z, θ)` -/

/-- Born (plane-wave decomposed) crosswell datum for incident wave vector `s` and received wave
vector `r`: `∫ e^{-i⟨r - s, x⟩} η(x) dx`. -/
def bornData (η : E3 → ℂ) (s r : E3) : ℂ :=
  ∫ x, Complex.exp (-(⟪r - s, x⟫ : ℂ) * I) * η x

theorem bornData_eq_fourier (η : E3 → ℂ) (s r : E3) :
    bornData η s r = 𝓕 η ((2 * π)⁻¹ • (r - s)) := by
  rw [Real.fourier_eq', bornData]
  congr 1
  ext x
  rw [smul_eq_mul, real_inner_smul_right, real_inner_comm]
  congr 2
  push_cast
  field_simp

/-- Crosswell data in Devaney's coordinates: source `(p, θ)`, receiver `(q, φ)`. -/
def crosswellData (η : E3 → ℂ) (k p θ q φ : ℝ) : ℂ :=
  bornData η (wavevector k p θ) (wavevector k q φ)

/-- The coverage in Mathlib's Fourier variable `w = K / (2π)`. -/
def scaledCoverage (k : ℝ) : Set E3 := {w | (2 * π) • w ∈ coverage k}

/-- `η` is band-limited to the crosswell coverage. -/
def BandLimited (k : ℝ) (η : E3 → ℂ) : Prop := ∀ w ∉ scaledCoverage k, 𝓕 η w = 0

/-- Spectrum assembled from `(k_z, θ)` data: each covered `w` is read off the explicit
source/receiver pair `sourceOf`, `receiverOf` of `K = 2π w`. -/
def devaneySpectrum (k : ℝ) (D : ℝ → ℝ → ℝ → ℝ → ℂ) (w : E3) : ℂ :=
  (scaledCoverage k).indicator (fun w =>
    D (sourceOf k ((2 * π) • w) 2) (azimuth (sourceOf k ((2 * π) • w)))
      (receiverOf k ((2 * π) • w) 2) (azimuth (receiverOf k ((2 * π) • w)))) w

/-- Devaney-type filtered backpropagation: inverse Fourier transform of the assembled spectrum. -/
def devaneyRecon (k : ℝ) (D : ℝ → ℝ → ℝ → ℝ → ℂ) : E3 → ℂ := 𝓕⁻ (devaneySpectrum k D)

theorem pair_of_mem_scaledCoverage {k : ℝ} (hk : 0 ≤ k) {w : E3} (hw : w ∈ scaledCoverage k) :
    sourceOf k ((2 * π) • w) ∈ hemisphere k ∧ receiverOf k ((2 * π) • w) ∈ hemisphere k :=
  pair_mem_hemisphere hk ((mem_coverage_iff hk _).1 hw)

/-- The assembled spectrum of exact crosswell data is `𝓕 η` cut to the coverage. -/
theorem devaneySpectrum_crosswellData {k : ℝ} (hk : 0 ≤ k) (η : E3 → ℂ) :
    devaneySpectrum k (crosswellData η k) = (scaledCoverage k).indicator (𝓕 η) := by
  ext w
  by_cases hw : w ∈ scaledCoverage k
  · obtain ⟨hs, hr⟩ := pair_of_mem_scaledCoverage hk hw
    rw [devaneySpectrum, indicator_of_mem hw, indicator_of_mem hw]
    simp only [crosswellData]
    rw [wavevector_azimuth hs, wavevector_azimuth hr, bornData_eq_fourier,
      receiverOf_sub_sourceOf, inv_smul_smul₀ (by positivity)]
  · rw [devaneySpectrum, indicator_of_notMem hw, indicator_of_notMem hw]

/-- Data agreeing on the crosswell aperture give the same spectrum. -/
theorem devaneySpectrum_congr {k : ℝ} (hk : 0 ≤ k) {D₁ D₂ : ℝ → ℝ → ℝ → ℝ → ℂ}
    (h : ∀ p θ q φ, Aperture k p θ → Aperture k q φ → D₁ p θ q φ = D₂ p θ q φ) :
    devaneySpectrum k D₁ = devaneySpectrum k D₂ := by
  ext w
  by_cases hw : w ∈ scaledCoverage k
  · obtain ⟨hs, hr⟩ := pair_of_mem_scaledCoverage hk hw
    rw [devaneySpectrum, devaneySpectrum, indicator_of_mem hw, indicator_of_mem hw]
    exact h _ _ _ _ (aperture_of_mem_hemisphere hs) (aperture_of_mem_hemisphere hr)
  · rw [devaneySpectrum, devaneySpectrum, indicator_of_notMem hw, indicator_of_notMem hw]

/-- **Exact recovery** of a band-limited contrast from its `(k_z, θ)` crosswell data. -/
theorem devaneyRecon_crosswellData {k : ℝ} (hk : 0 ≤ k) {η : E3 → ℂ} (hc : Continuous η)
    (hi : Integrable η) (hF : Integrable (𝓕 η)) (hb : BandLimited k η) :
    devaneyRecon k (crosswellData η k) = η := by
  rw [devaneyRecon, devaneySpectrum_crosswellData hk, indicator_eq_self.2]
  · exact hc.fourierInv_fourier_eq hi hF
  · intro w hw
    by_contra h
    exact hw (hb w h)

/-- **Uniqueness**: band-limited contrasts with equal crosswell data on the aperture coincide. -/
theorem eq_of_crosswellData_eq {k : ℝ} (hk : 0 ≤ k) {η₁ η₂ : E3 → ℂ}
    (hc₁ : Continuous η₁) (hi₁ : Integrable η₁) (hF₁ : Integrable (𝓕 η₁)) (hb₁ : BandLimited k η₁)
    (hc₂ : Continuous η₂) (hi₂ : Integrable η₂) (hF₂ : Integrable (𝓕 η₂)) (hb₂ : BandLimited k η₂)
    (h : ∀ p θ q φ, Aperture k p θ → Aperture k q φ →
      crosswellData η₁ k p θ q φ = crosswellData η₂ k p θ q φ) : η₁ = η₂ := by
  rw [← devaneyRecon_crosswellData hk hc₁ hi₁ hF₁ hb₁,
    ← devaneyRecon_crosswellData hk hc₂ hi₂ hF₂ hb₂, devaneyRecon, devaneyRecon,
    devaneySpectrum_congr hk h]

theorem isClosed_coverage {k : ℝ} (hk : 0 ≤ k) : IsClosed (coverage k) := by
  have : coverage k = {K : E3 | ‖K‖ ^ 2 ≤ 2 * k * perpNorm K} := by
    ext K; exact mem_coverage_iff hk K
  rw [this]
  refine isClosed_le (by fun_prop) ?_
  unfold perpNorm
  fun_prop

theorem measurableSet_scaledCoverage {k : ℝ} (hk : 0 ≤ k) : MeasurableSet (scaledCoverage k) :=
  ((isClosed_coverage hk).preimage (continuous_const_smul (2 * π))).measurableSet

theorem scaledCoverage_subset_closedBall {k : ℝ} : scaledCoverage k ⊆ closedBall 0 (k / π) := by
  intro w hw
  have h := norm_le_of_mem_coverage hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ pi_pos]
  linarith

theorem volume_scaledCoverage_lt_top (k : ℝ) : volume (scaledCoverage k) < ⊤ :=
  (measure_mono scaledCoverage_subset_closedBall).trans_lt measure_closedBall_lt_top

/-- **Lipschitz stability** of the backpropagation in sup norm: if two data sets differ by at
most `δ` on the aperture, the reconstructions differ by at most `δ · |coverage/(2π)|`. -/
theorem norm_devaneyRecon_sub_le {k δ : ℝ} (hk : 0 ≤ k) {D₁ D₂ : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hδ : ∀ p θ q φ, Aperture k p θ → Aperture k q φ → ‖D₁ p θ q φ - D₂ p θ q φ‖ ≤ δ)
    (h₁ : Integrable (devaneySpectrum k D₁)) (h₂ : Integrable (devaneySpectrum k D₂)) (x : E3) :
    ‖devaneyRecon k D₁ x - devaneyRecon k D₂ x‖ ≤ δ * volume.real (scaledCoverage k) := by
  have hsub : devaneyRecon k D₁ x - devaneyRecon k D₂ x =
      𝓕 (devaneySpectrum k D₁ - devaneySpectrum k D₂) (-x) := by
    rw [devaneyRecon, devaneyRecon, Real.fourierInv_eq_fourier_neg,
      Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      ← integral_sub ((Real.fourierIntegral_convergent_iff _).2 h₁)
        ((Real.fourierIntegral_convergent_iff _).2 h₂)]
    congr 1; ext v; simp [smul_sub]
  rw [hsub]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hind : (fun v => ‖(devaneySpectrum k D₁ - devaneySpectrum k D₂) v‖) =
      (scaledCoverage k).indicator
        (fun v => ‖(devaneySpectrum k D₁ - devaneySpectrum k D₂) v‖) := by
    ext v
    by_cases hv : v ∈ scaledCoverage k
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      simp [devaneySpectrum, indicator_of_notMem hv]
  rw [hind, integral_indicator (measurableSet_scaledCoverage hk)]
  have hb : ∀ v ∈ scaledCoverage k,
      ‖‖(devaneySpectrum k D₁ - devaneySpectrum k D₂) v‖‖ ≤ δ := by
    intro v hv
    obtain ⟨hs, hr⟩ := pair_of_mem_scaledCoverage hk hv
    rw [norm_norm, Pi.sub_apply, devaneySpectrum, devaneySpectrum, indicator_of_mem hv,
      indicator_of_mem hv]
    exact hδ _ _ _ _ (aperture_of_mem_hemisphere hs) (aperture_of_mem_hemisphere hr)
  exact (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using
      norm_setIntegral_le_of_norm_le_const (volume_scaledCoverage_lt_top k) hb)

/-! ### The missing cone is invisible -/

/-- **Non-uniqueness**: there is a nonzero smooth, integrable contrast with integrable spectrum
whose crosswell data vanish identically; its spectrum sits in the missing cone. -/
theorem exists_invisible {k : ℝ} (hk : 0 < k) :
    ∃ η : E3 → ℂ, Continuous η ∧ Integrable η ∧ Integrable (𝓕 η) ∧ η ≠ 0 ∧
      ∀ p θ q φ, Aperture k p θ → Aperture k q φ → crosswellData η k p θ q φ = 0 := by
  set w₀ : E3 := (k / π) • e0 with hw₀
  have hopen : IsOpen ((fun w : E3 => (2 * π) • w) ⁻¹' (coverage k)ᶜ) :=
    (isClosed_coverage hk.le).isOpen_compl.preimage (continuous_const_smul _)
  have hw₀mem : w₀ ∈ (fun w : E3 => (2 * π) • w) ⁻¹' (coverage k)ᶜ := by
    simp only [mem_preimage, mem_compl_iff, hw₀, smul_smul]
    refine not_mem_coverage_of_perpNorm_eq_zero hk.le ?_ ?_
    · refine smul_ne_zero (by positivity) ?_
      intro h; have := norm_e0; rw [h, norm_zero] at this; exact zero_ne_one this
    · rw [perpNorm_smul]; simp [perpNorm, e0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen w₀ hw₀mem
  let f : ContDiffBump w₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let g : E3 → ℂ := fun x => (f x : ℂ)
  have hgs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hgc : HasCompactSupport g := f.hasCompactSupport.comp_left Complex.ofReal_zero
  let S := hgc.toSchwartzMap hgs
  let T : 𝓢(E3, ℂ) := 𝓕⁻ S
  let η : E3 → ℂ := ⇑T
  have hFT : 𝓕 η = ⇑(𝓕 T : 𝓢(E3, ℂ)) := (SchwartzMap.fourier_coe T).symm
  have hFη : 𝓕 η = g := by
    rw [hFT, FourierTransform.fourier_fourierInv_eq]
    rfl
  refine ⟨η, T.continuous, T.integrable, ?_, ?_, ?_⟩
  · rw [hFT]
    exact (𝓕 T : 𝓢(E3, ℂ)).integrable
  · intro h0
    have h1 : g w₀ = 1 := by
      simp [g, f.one_of_mem_closedBall (mem_closedBall_self (half_pos hε).le)]
    have : g w₀ = 0 := by rw [← hFη, h0]; simp [Real.fourier_eq]
    rw [h1] at this; exact one_ne_zero this
  · intro p θ q φ hs hr
    rw [crosswellData, bornData_eq_fourier, hFη]
    set w := (2 * π)⁻¹ • (wavevector k q φ - wavevector k p θ)
    have hwcov : (2 * π) • w ∈ coverage k := by
      rw [smul_inv_smul₀ (by positivity)]
      exact ⟨_, wavevector_mem_hemisphere hk.le hs, _, wavevector_mem_hemisphere hk.le hr, rfl⟩
    have hwn : w ∉ ball w₀ ε := fun hb => by
      have := hball hb
      exact this hwcov
    have : f w = 0 := by
      rw [← Function.notMem_support, f.support_eq]; exact hwn
    simp [g, this]

/-! ### Headline -/

/-- **Cylindrical borehole crosswell tomography in 3D (Born level).** For `k > 0`:
1. Devaney's `(k_z, θ)` parametrisation covers exactly the forward hemisphere;
2. the crosswell Fourier coverage is exactly the horn torus `‖K‖² ≤ 2k‖K_⊥‖`;
3. its complement is the explicit missing region `2k‖K_⊥‖ < ‖K‖²`, which contains every nonzero
   frequency on the well-to-well axis, and along a unit direction `u` the coverage is exactly
   `ρ ≤ 2k‖u_⊥‖`;
4. backpropagation of the `(k_z, θ)` data recovers every band-limited contrast exactly, and is
   Lipschitz in sup norm;
5. some nonzero contrast has identically vanishing crosswell data. -/
theorem cylindricalBoreholeCrosswellTomography3D {k : ℝ} (hk : 0 < k) :
    (∀ v : E3, v ∈ hemisphere k ↔ ∃ p θ, Aperture k p θ ∧ v = wavevector k p θ) ∧
    (∀ K : E3, K ∈ coverage k ↔ ‖K‖ ^ 2 ≤ 2 * k * perpNorm K) ∧
    (coverage k)ᶜ = missingRegion k ∧
    (∀ K : E3, K ≠ 0 → perpNorm K = 0 → K ∉ coverage k) ∧
    (∀ u : E3, ‖u‖ = 1 → ∀ ρ : ℝ, 0 < ρ → (ρ • u ∈ coverage k ↔ ρ ≤ 2 * k * perpNorm u)) ∧
    (∀ η : E3 → ℂ, Continuous η → Integrable η → Integrable (𝓕 η) → BandLimited k η →
      devaneyRecon k (crosswellData η k) = η) ∧
    (∀ (δ : ℝ) (D₁ D₂ : ℝ → ℝ → ℝ → ℝ → ℂ),
      (∀ p θ q φ, Aperture k p θ → Aperture k q φ → ‖D₁ p θ q φ - D₂ p θ q φ‖ ≤ δ) →
      Integrable (devaneySpectrum k D₁) → Integrable (devaneySpectrum k D₂) → ∀ x : E3,
      ‖devaneyRecon k D₁ x - devaneyRecon k D₂ x‖ ≤ δ * volume.real (scaledCoverage k)) ∧
    (∃ η : E3 → ℂ, Continuous η ∧ Integrable η ∧ Integrable (𝓕 η) ∧ η ≠ 0 ∧
      ∀ p θ q φ, Aperture k p θ → Aperture k q φ → crosswellData η k p θ q φ = 0) :=
  ⟨mem_hemisphere_iff hk.le, mem_coverage_iff hk.le, compl_coverage hk.le,
    fun _ hK h => not_mem_coverage_of_perpNorm_eq_zero hk.le hK h,
    fun _ hu _ hρ => smul_mem_coverage_iff hk.le hu hρ,
    fun _ hc hi hF hb => devaneyRecon_crosswellData hk.le hc hi hF hb,
    fun _ _ _ hδ h₁ h₂ x => norm_devaneyRecon_sub_le hk.le hδ h₁ h₂ x,
    exists_invisible hk⟩

end MathlibExt.Analysis.Scattering.CylindricalBoreholeCrosswellTomography3D
