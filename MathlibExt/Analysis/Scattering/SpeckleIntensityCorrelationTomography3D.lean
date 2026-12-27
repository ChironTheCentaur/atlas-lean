/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Speckle intensity-correlation (Hanbury Brown–Twiss) tomography in 3D

An incoherent object `η = Σ_j w_j δ_{x_j}` (`w_j = |α_j|²`, `x_j ∈ ℝ³`) radiates a speckle field
`E(q) = Σ_j α_j e^{-2πi⟪x_j,q⟫} e^{2πiφ_j}` with independent uniform phases `φ_j ∈ ℝ/ℤ`
(`phaseMeasure`, the product of normalised Haar measures). Only the intensity `I(q) = |E(q)|²`
is measured. This file proves, with no hypotheses beyond those stated:

1. **Wick reduction, exact.** `E[χ_j χ̄_k χ_l χ̄_m] = δ_jk δ_lm + δ_jm δ_lk − δ_jk δ_lm δ_jl`
   (`integral_four_phasor`), hence `E[I_a I_b] = ΣΣ + |Σ a b̄|² − Σ|a|²|b|²`
   (`integral_intensity_mul`). The first two terms are the circular-Gaussian (Isserlis) pairings;
   the last is the exact non-Gaussian correction of a finite emitter ensemble, bounded by
   `max_j w_j · W` (`abs_hbt_sub_gaussian_le`).
2. **Hanbury Brown–Twiss law.** `E[I(q+Δ) I(q)] = W² + |η̂(Δ)|² − Σ w_j²` for every `q`
   (`hbt_correlation`), stationary in `q`, and the closed form
   `|η̂(Δ)|² = C(Δ) − C(0) + E[I]²` from intensity moments alone
   (`normSq_objectFT_eq_of_intensity`).
3. **Wiener–Khinchin.** Discrete: `|η̂|²` is the Fourier transform of the pair-difference
   autocorrelation (`normSq_objectFT_eq_pair_sum`). Continuous: `𝓕(A_η) = |𝓕η|²` for every
   integrable `η : ℝ³ → ℂ` (`fourier_autocorr`) and `A_η = 𝓕⁻|𝓕η|²` under continuity and
   integrability (`autocorr_eq_fourierInv_normSq`).
4. **Bispectrum phase recovery.** `B(a,b) = F(a)F(b)conj F(a+b)` is translation invariant
   (`bispec_translateFT`, `bispec_objectFT_translate`); a closed-form recursion recovers `F(mξ)`
   from `F(0)`, `F(ξ)` and `B` when `F` does not vanish on the ray (`bispecRecon_eq`); seeding
   with `c F(ξ)`, `|c| = 1`, gives `c^m F(mξ)` (`bispecRecon_gauge`): one linear phase per ray.
   Globally, equal bispectra of Hermitian data with `F` nowhere zero force `G = u F` with `u` a
   unimodular character (`bispec_eq_imp_character`), and on every sampling lattice `hℤ³` such a
   character is a linear phase `e^{-2πi⟪t,·⟫}`, i.e. a translation
   (`character_eq_linearPhase_on_lattice`).
5. **Twin-image witness.** A reflected three-emitter object has identical HBT correlations for all
   `q, Δ` but a different bispectrum (`B = 15 + 36i` vs `15 − 36i`), so it is not a translate:
   intensity correlations fix `|η̂|` only, the bispectrum fixes the phase (`twin_image_witness`).

Scope notes. The random-phase model is the exact finite-ensemble law; a circular complex Gaussian
field gives the same formulas without the `Σ w_j²` term (not formalised as a Gaussian measure
here). The bispectrum is taken as given Fourier data: deriving it from triple intensity
correlations (which yield only `Re B` in the HBT setting) is not attempted. Continuous characters
of `ℝ³` (`u = e^{-2πi⟪t,·⟫}` on all of `ℝ³`) are not proved; the lattice statement is.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D

open MeasureTheory FourierTransform
open scoped ComplexConjugate RealInnerProductSpace Convolution

/-! ## Random phases -/

instance factOnePos : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The phase space of `n` independent emitters: one phase in `ℝ / ℤ` per emitter. -/
abbrev Phases (n : ℕ) : Type := Fin n → AddCircle (1 : ℝ)

/-- Independent uniformly distributed phases: the product of normalised Haar measures. -/
def phaseMeasure (n : ℕ) : Measure (Phases n) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance (n : ℕ) : IsProbabilityMeasure (phaseMeasure n) := by
  unfold phaseMeasure; infer_instance

/-- The unit phasor `e^{2πiφ_j}` of emitter `j`. -/
def phasor {n : ℕ} (j : Fin n) (φ : Phases n) : ℂ := fourier 1 (φ j)

theorem integral_fourier_haar (k : ℤ) :
    ∫ t, fourier k t ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [fourier_zero]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hk one_pos)

/-- Averaging a multi-character `∏_p e^{2πi c_p φ_p}` over independent uniform phases. -/
theorem integral_prod_fourier {n : ℕ} (c : Fin n → ℤ) :
    ∫ φ, ∏ p, fourier (c p) (φ p) ∂phaseMeasure n = if c = 0 then 1 else 0 := by
  rw [phaseMeasure, integral_fintype_prod_eq_prod (fun p t => fourier (c p) t)]
  simp_rw [integral_fourier_haar]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem prod_fourier_add {n : ℕ} (c d : Fin n → ℤ) (φ : Phases n) :
    ∏ p, fourier (c p + d p) (φ p) = (∏ p, fourier (c p) (φ p)) * ∏ p, fourier (d p) (φ p) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => fourier_add

theorem prod_fourier_neg {n : ℕ} (c : Fin n → ℤ) (φ : Phases n) :
    ∏ p, fourier (-c p) (φ p) = conj (∏ p, fourier (c p) (φ p)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun p _ => fourier_neg

theorem prod_fourier_single {n : ℕ} (j : Fin n) (φ : Phases n) :
    ∏ p, fourier ((Pi.single j (1 : ℤ) : Fin n → ℤ) p) (φ p) = phasor j φ := by
  rw [Finset.prod_eq_single j]
  · simp [phasor]
  · intro p _ hp; simp [hp, fourier_zero]
  · simp

/-- The frequency vector of the four-phasor product `χ_j χ̄_k χ_l χ̄_m`. -/
def charVec {n : ℕ} (j k l m : Fin n) : Fin n → ℤ :=
  Pi.single j 1 - Pi.single k 1 + Pi.single l 1 - Pi.single m 1

theorem prod_fourier_charVec {n : ℕ} (j k l m : Fin n) (φ : Phases n) :
    ∏ p, fourier (charVec j k l m p) (φ p) =
      phasor j φ * conj (phasor k φ) * phasor l φ * conj (phasor m φ) := by
  have h : ∀ p, charVec j k l m p =
      (Pi.single j (1 : ℤ) : Fin n → ℤ) p + -(Pi.single k (1 : ℤ) : Fin n → ℤ) p +
        (Pi.single l (1 : ℤ) : Fin n → ℤ) p + -(Pi.single m (1 : ℤ) : Fin n → ℤ) p := by
    intro p; simp [charVec, sub_eq_add_neg]
  simp_rw [h, prod_fourier_add, prod_fourier_neg, prod_fourier_single]

/-- The frequency vector vanishes exactly on the two Wick pairings `(j,k)(l,m)` and `(j,m)(l,k)`. -/
theorem charVec_eq_zero_iff {n : ℕ} (j k l m : Fin n) :
    charVec j k l m = 0 ↔ (j = k ∧ l = m) ∨ (j = m ∧ l = k) := by
  constructor
  · intro h
    have hj := congrFun h j
    have hl := congrFun h l
    simp only [charVec, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Pi.zero_apply] at hj hl
    split_ifs at hj hl <;> subst_vars <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext p <;> simp [charVec]

/-- **Four-phasor average (Wick pairing with exact non-Gaussian correction).** For independent
uniform phases, `E[χ_j χ̄_k χ_l χ̄_m] = δ_jk δ_lm + δ_jm δ_lk − δ_jk δ_lm δ_jl`. -/
theorem integral_four_phasor {n : ℕ} (j k l m : Fin n) :
    ∫ φ, phasor j φ * conj (phasor k φ) * phasor l φ * conj (phasor m φ) ∂phaseMeasure n =
      (if j = k ∧ l = m then 1 else 0) + (if j = m ∧ l = k then 1 else 0) -
        (if j = k ∧ l = m ∧ j = l then 1 else 0) := by
  simp_rw [← prod_fourier_charVec, integral_prod_fourier, charVec_eq_zero_iff]
  split_ifs <;> grind

/-- Two-phasor average `E[χ_j χ̄_k] = δ_jk`. -/
theorem integral_two_phasor {n : ℕ} (j k : Fin n) :
    ∫ φ, phasor j φ * conj (phasor k φ) ∂phaseMeasure n = if j = k then 1 else 0 := by
  have h : ∀ φ, phasor j φ * conj (phasor k φ) =
      ∏ p, fourier ((Pi.single j (1 : ℤ) - Pi.single k (1 : ℤ) : Fin n → ℤ) p) (φ p) := by
    intro φ
    simp_rw [Pi.sub_apply, sub_eq_add_neg, prod_fourier_add, prod_fourier_neg,
      prod_fourier_single]
  simp_rw [h, integral_prod_fourier, sub_eq_zero]
  by_cases hjk : j = k
  · simp [hjk]
  · have : (Pi.single j (1 : ℤ) : Fin n → ℤ) ≠ Pi.single k 1 := by
      intro e; have := congrFun e j; simp [Ne.symm hjk] at this
    simp [hjk, this]

/-! ## The random-phase speckle field and its intensity -/

@[fun_prop]
theorem continuous_phasor {n : ℕ} (j : Fin n) : Continuous (phasor j) :=
  (_root_.fourier 1).continuous.comp (continuous_apply j)

theorem integrable_of_continuous {n : ℕ} {f : Phases n → ℂ} (hf : Continuous f) :
    Integrable f (phaseMeasure n) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

/-- The speckle field `E(φ) = Σ_j a_j e^{2πiφ_j}`: emitter `j` contributes the complex amplitude
`a_j` (which carries its propagation phase) times an independent uniformly random phasor. -/
def field {n : ℕ} (a : Fin n → ℂ) (φ : Phases n) : ℂ := ∑ j, a j * phasor j φ

/-- The speckle intensity `I = |E|²`. -/
def intensity {n : ℕ} (a : Fin n → ℂ) (φ : Phases n) : ℝ := Complex.normSq (field a φ)

@[fun_prop]
theorem continuous_field {n : ℕ} (a : Fin n → ℂ) : Continuous (field a) := by
  unfold field; fun_prop

theorem field_mul_conj {n : ℕ} (a b : Fin n → ℂ) (φ : Phases n) :
    field a φ * conj (field b φ) =
      ∑ j, ∑ k, (a j * conj (b k)) * (phasor j φ * conj (phasor k φ)) := by
  rw [field, field, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]; ring

theorem intensity_ofReal {n : ℕ} (a : Fin n → ℂ) (φ : Phases n) :
    (intensity a φ : ℂ) = field a φ * conj (field a φ) := by
  rw [intensity, Complex.mul_conj]

/-- **Mean speckle intensity**: `E[I] = Σ_j |a_j|²` (incoherent addition). -/
theorem integral_intensity {n : ℕ} (a : Fin n → ℂ) :
    ∫ φ, intensity a φ ∂phaseMeasure n = ∑ j, Complex.normSq (a j) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [intensity_ofReal, field_mul_conj]
  rw [integral_finsetSum _ fun j _ => integrable_of_continuous (by fun_prop)]
  rw [Finset.sum_congr rfl fun j _ =>
    integral_finsetSum _ fun k _ => integrable_of_continuous (by fun_prop)]
  simp_rw [integral_const_mul, integral_two_phasor]
  simp [Complex.mul_conj]

/-- The four-index expansion of `I_a · I_b`. -/
theorem intensity_mul_ofReal {n : ℕ} (a b : Fin n → ℂ) (φ : Phases n) :
    ((intensity a φ * intensity b φ : ℝ) : ℂ) =
      ∑ j, ∑ k, ∑ l, ∑ m, (a j * conj (a k) * b l * conj (b m)) *
        (phasor j φ * conj (phasor k φ) * phasor l φ * conj (phasor m φ)) := by
  push_cast
  rw [intensity_ofReal, intensity_ofReal, field_mul_conj, field_mul_conj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **Fourth-order moment of random-phase speckle (exact).** For any two amplitude vectors,
`E[I_a I_b] = (Σ|a_j|²)(Σ|b_j|²) + |Σ_j a_j b̄_j|² − Σ_j |a_j|²|b_j|²`.
The first two terms are the Gaussian (Isserlis/Wick) pairings; the last is the exact
non-Gaussian correction of a finite emitter ensemble. -/
theorem integral_intensity_mul {n : ℕ} (a b : Fin n → ℂ) :
    ∫ φ, intensity a φ * intensity b φ ∂phaseMeasure n =
      (∑ j, Complex.normSq (a j)) * (∑ j, Complex.normSq (b j)) +
        Complex.normSq (∑ j, a j * conj (b j)) -
          ∑ j, Complex.normSq (a j) * Complex.normSq (b j) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [intensity_mul_ofReal]
  rw [integral_finsetSum _ fun j _ => integrable_of_continuous (by fun_prop)]
  rw [Finset.sum_congr rfl fun j _ =>
    integral_finsetSum _ fun k _ => integrable_of_continuous (by fun_prop)]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    integral_finsetSum _ fun l _ => integrable_of_continuous (by fun_prop)]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ =>
    integral_finsetSum _ fun m _ => integrable_of_continuous (by fun_prop)]
  simp_rw [integral_const_mul, integral_four_phasor]
  push_cast
  simp_rw [← Complex.mul_conj, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul,
    Finset.mul_sum]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Hanbury Brown–Twiss correlations of 3D incoherent speckle -/

/-- Three-dimensional Euclidean space (positions and wavevectors). -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Emitter intensities `w_j = |α_j|²`. -/
def weight {n : ℕ} (α : Fin n → ℂ) (j : Fin n) : ℝ := Complex.normSq (α j)

/-- The total intensity `W = Σ_j w_j`. -/
def totalWeight {n : ℕ} (α : Fin n → ℂ) : ℝ := ∑ j, weight α j

/-- The Fourier transform of the incoherent object `η = Σ_j w_j δ_{x_j}`:
`η̂(ξ) = Σ_j w_j e^{-2πi⟪x_j, ξ⟫}` (the convention of Mathlib's `𝓕`). -/
def objectFT {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (ξ : R3) : ℂ :=
  ∑ j, (weight α j : ℂ) * 𝐞 (-⟪x j, ξ⟫)

/-- The far-field amplitude of emitter `j` at detector wavevector `q` (before its random phase). -/
def speckleAmp {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q : R3) (j : Fin n) : ℂ :=
  α j * 𝐞 (-⟪x j, q⟫)

/-- The speckle intensity `I(q) = |Σ_j α_j e^{-2πi⟪x_j,q⟫} e^{2πiφ_j}|²`. -/
def speckleIntensity {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q : R3) (φ : Phases n) : ℝ :=
  intensity (speckleAmp α x q) φ

theorem normSq_speckleAmp {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q : R3) (j : Fin n) :
    Complex.normSq (speckleAmp α x q j) = weight α j := by
  simp [speckleAmp, weight]

theorem fourierChar_mul_conj (u v : ℝ) :
    (𝐞 (u + v) : ℂ) * conj (𝐞 v : ℂ) = 𝐞 u := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc, Complex.mul_conj, Circle.normSq_coe]
  simp

theorem sum_speckleAmp_mul_conj {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q Δ : R3) :
    ∑ j, speckleAmp α x (q + Δ) j * conj (speckleAmp α x q j) = objectFT α x Δ := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := fourierChar_mul_conj (-⟪x j, Δ⟫) (-⟪x j, q⟫)
  rw [show -⟪x j, Δ⟫ + -⟪x j, q⟫ = -⟪x j, q + Δ⟫ by rw [inner_add_right]; ring] at h
  rw [speckleAmp, speckleAmp, map_mul, weight, ← Complex.mul_conj, ← h]
  ring

/-- **Mean speckle intensity**: `E[I(q)] = W` for every detector wavevector `q`. -/
theorem integral_speckleIntensity {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q : R3) :
    ∫ φ, speckleIntensity α x q φ ∂phaseMeasure n = totalWeight α := by
  simp only [speckleIntensity, integral_intensity, normSq_speckleAmp, totalWeight]

/-- **Hanbury Brown–Twiss law for random-phase speckle (exact).**
`E[I(q+Δ) I(q)] = W² + |η̂(Δ)|² − Σ_j w_j²` for every `q` and `Δ`. -/
theorem hbt_correlation {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q Δ : R3) :
    ∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n =
      totalWeight α ^ 2 + Complex.normSq (objectFT α x Δ) - ∑ j, weight α j ^ 2 := by
  simp only [speckleIntensity, integral_intensity_mul, normSq_speckleAmp,
    sum_speckleAmp_mul_conj, totalWeight]
  ring_nf

/-- The intensity correlation is stationary: it depends on `Δ` only, not on `q`. -/
theorem hbt_correlation_stationary {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q q' Δ : R3) :
    ∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n =
      ∫ φ, speckleIntensity α x (q' + Δ) φ * speckleIntensity α x q' φ ∂phaseMeasure n := by
  rw [hbt_correlation, hbt_correlation]

/-- **Closed-form `|η̂|²` from intensity data.** With `C(Δ) = E[I(q+Δ)I(q)]`,
`|η̂(Δ)|² = C(Δ) − C(0) + E[I(q)]²`: the non-Gaussian correction cancels against the zero-lag
correlation, so the Fourier modulus of the object is fixed by first and second intensity moments. -/
theorem normSq_objectFT_eq_of_intensity {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q Δ : R3) :
    Complex.normSq (objectFT α x Δ) =
      (∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n) -
        (∫ φ, speckleIntensity α x q φ * speckleIntensity α x q φ ∂phaseMeasure n) +
          (∫ φ, speckleIntensity α x q φ ∂phaseMeasure n) ^ 2 := by
  have h0 := hbt_correlation α x q 0
  rw [add_zero] at h0
  rw [hbt_correlation, h0, integral_speckleIntensity]
  have : objectFT α x 0 = (totalWeight α : ℂ) := by simp [objectFT, totalWeight]
  rw [this, Complex.normSq_ofReal]
  ring

/-- The Gaussian (Wick) value `W² + |η̂(Δ)|²` and the exact random-phase value differ by
`Σ_j w_j² ≤ (max_j w_j) · W`: the Gaussian law is reached when no emitter dominates. -/
theorem abs_hbt_sub_gaussian_le {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q Δ : R3) (M : ℝ)
    (hM : ∀ j, weight α j ≤ M) :
    |(∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n) -
        (totalWeight α ^ 2 + Complex.normSq (objectFT α x Δ))| ≤ M * totalWeight α := by
  rw [hbt_correlation]
  have hw : ∀ j, 0 ≤ weight α j := fun j => Complex.normSq_nonneg _
  have hs : 0 ≤ ∑ j, weight α j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [show totalWeight α ^ 2 + Complex.normSq (objectFT α x Δ) - ∑ j, weight α j ^ 2 -
      (totalWeight α ^ 2 + Complex.normSq (objectFT α x Δ)) = -∑ j, weight α j ^ 2 by ring,
    abs_neg, abs_of_nonneg hs, totalWeight, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hM j) (hw j)

/-! ## Wiener–Khinchin -/

/-- **Wiener–Khinchin, discrete form**: `|η̂(Δ)|²` is the Fourier transform of the pair-difference
autocorrelation `Σ_{j,k} w_j w_k δ_{x_j − x_k}`. -/
theorem normSq_objectFT_eq_pair_sum {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (Δ : R3) :
    (Complex.normSq (objectFT α x Δ) : ℂ) =
      ∑ j, ∑ k, ((weight α j * weight α k : ℝ) : ℂ) * 𝐞 (-⟪x j - x k, Δ⟫) := by
  rw [← Complex.mul_conj, objectFT, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h := fourierChar_mul_conj (-⟪x j - x k, Δ⟫) (-⟪x k, Δ⟫)
  rw [show -⟪x j - x k, Δ⟫ + -⟪x k, Δ⟫ = -⟪x j, Δ⟫ by rw [inner_sub_left]; ring] at h
  rw [map_mul, Complex.conj_ofReal, ← h]
  push_cast
  ring

/-- The autocorrelation `A_η(x) = ∫ η(t) conj(η(t − x)) dt` of a (complex) contrast `η`. -/
def autocorr (η : R3 → ℂ) (x : R3) : ℂ := ∫ t, η t * conj (η (t - x))

/-- The conjugate reflection `η̃(x) = conj(η(−x))`. -/
def reflConj (η : R3 → ℂ) (x : R3) : ℂ := conj (η (-x))

theorem autocorr_eq_convolution (η : R3 → ℂ) :
    autocorr η = η ⋆[ContinuousLinearMap.mul ℂ ℂ] reflConj η := by
  ext x
  simp [autocorr, convolution, reflConj, neg_sub]

theorem integrable_reflConj {η : R3 → ℂ} (hη : Integrable η) : Integrable (reflConj η) := by
  have h := hη.comp_neg
  refine h.norm.mono' (continuous_star.comp_aestronglyMeasurable h.1) ?_
  filter_upwards with v using by simp [reflConj]

theorem fourier_reflConj (η : R3 → ℂ) (ξ : R3) : 𝓕 (reflConj η) ξ = conj (𝓕 η ξ) := by
  simp only [Real.fourier_eq, reflConj]
  rw [← integral_conj, ← integral_neg_eq_self]
  congr 1
  ext v
  simp [Circle.smul_def, inner_neg_left, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

/-- **Wiener–Khinchin, continuous form**: `𝓕(A_η) = |𝓕η|²` for every integrable `η`. -/
theorem fourier_autocorr {η : R3 → ℂ} (hη : Integrable η) (ξ : R3) :
    𝓕 (autocorr η) ξ = (Complex.normSq (𝓕 η ξ) : ℂ) := by
  rw [autocorr_eq_convolution, Real.fourier_mul_convolution_eq hη (integrable_reflConj hη),
    fourier_reflConj, Complex.mul_conj]

theorem integrable_autocorr {η : R3 → ℂ} (hη : Integrable η) : Integrable (autocorr η) := by
  rw [autocorr_eq_convolution]
  exact hη.integrable_convolution _ (integrable_reflConj hη)

/-- **Autocorrelation recovery**: when `A_η` is continuous and `|𝓕η|²` is integrable, the
autocorrelation is the inverse Fourier transform of the measured Fourier modulus squared. -/
theorem autocorr_eq_fourierInv_normSq {η : R3 → ℂ} (hη : Integrable η)
    (hc : Continuous (autocorr η))
    (hF : Integrable fun ξ => (Complex.normSq (𝓕 η ξ) : ℂ)) :
    autocorr η = 𝓕⁻ (fun ξ => (Complex.normSq (𝓕 η ξ) : ℂ)) := by
  have h : 𝓕 (autocorr η) = fun ξ => (Complex.normSq (𝓕 η ξ) : ℂ) :=
    funext (fourier_autocorr hη)
  rw [← h]
  exact (hc.fourierInv_fourier_eq (integrable_autocorr hη) (h ▸ hF)).symm

/-! ## Bispectrum phase retrieval -/

/-- The bispectrum `B(a,b) = F(a) F(b) conj(F(a+b))` of Fourier data `F`. -/
def bispec (F : R3 → ℂ) (a b : R3) : ℂ := F a * F b * conj (F (a + b))

/-- Fourier data of the object translated by `t`: `F_t(ξ) = e^{-2πi⟪t,ξ⟫} F(ξ)`. -/
def translateFT (F : R3 → ℂ) (t ξ : R3) : ℂ := 𝐞 (-⟪t, ξ⟫) * F ξ

theorem fourierChar_mul_conj_self (u : ℝ) : (𝐞 u : ℂ) * conj (𝐞 u : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

/-- **The bispectrum is translation invariant.** -/
theorem bispec_translateFT (F : R3 → ℂ) (t : R3) : bispec (translateFT F t) = bispec F := by
  ext a b
  have hab : (𝐞 (-⟪t, a + b⟫) : ℂ) = 𝐞 (-⟪t, a⟫) * 𝐞 (-⟪t, b⟫) := by
    rw [inner_add_right, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  have ha := fourierChar_mul_conj_self (-⟪t, a⟫)
  have hb := fourierChar_mul_conj_self (-⟪t, b⟫)
  simp only [bispec, translateFT, map_mul, hab]
  linear_combination (F a * F b * conj (F (a + b))) *
    ((𝐞 (-⟪t, b⟫) : ℂ) * conj (𝐞 (-⟪t, b⟫) : ℂ) * ha + hb)

/-- Translating every emitter by `t` multiplies `η̂` by the linear phase `e^{-2πi⟪t,ξ⟫}`. -/
theorem objectFT_translate {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (t : R3) :
    objectFT α (fun j => x j + t) = translateFT (objectFT α x) t := by
  ext ξ
  simp only [objectFT, translateFT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The bispectrum of the emitter object does not see translations. -/
theorem bispec_objectFT_translate {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (t : R3) :
    bispec (objectFT α fun j => x j + t) = bispec (objectFT α x) := by
  rw [objectFT_translate, bispec_translateFT]

/-- Closed-form bispectrum recursion along the ray `ℕ • ξ`: from `F(0)`, `F(ξ)` and
`B(mξ, ξ)`, set `R(m+2) = conj(B((m+1)ξ, ξ)) / (conj R(m+1) · conj F(ξ))`. -/
def bispecRecon (F0 F1 : ℂ) (B : ℕ → ℂ) : ℕ → ℂ
  | 0 => F0
  | 1 => F1
  | n + 2 => conj (B (n + 1)) / (conj (bispecRecon F0 F1 B (n + 1)) * conj F1)

/-- **Closed-form bispectrum phase recovery along a ray.** If `F` does not vanish on
`{mξ : m ≥ 1}`, the recursion reproduces `F(mξ)` exactly from `F(0)`, `F(ξ)` and the bispectrum. -/
theorem bispecRecon_eq (F : R3 → ℂ) (ξ : R3) (hF : ∀ m : ℕ, 1 ≤ m → F (m • ξ) ≠ 0) :
    ∀ m : ℕ, bispecRecon (F 0) (F ξ) (fun k => bispec F (k • ξ) ξ) m = F (m • ξ)
  | 0 => by simp [bispecRecon]
  | 1 => by simp [bispecRecon]
  | n + 2 => by
    rw [bispecRecon, bispecRecon_eq F ξ hF (n + 1)]
    have h1 : conj (F ((n + 1) • ξ)) ≠ 0 := (map_ne_zero _).2 (hF (n + 1) (by omega))
    have hξ : conj (F ξ) ≠ 0 := (map_ne_zero _).2 (by simpa using hF 1 le_rfl)
    have hs : (n + 2) • ξ = (n + 1) • ξ + ξ := succ_nsmul ξ (n + 1)
    rw [div_eq_iff (mul_ne_zero h1 hξ), bispec, hs]
    simp only [map_mul, Complex.conj_conj]
    ring

/-- **The linear-phase (translation) ambiguity is exactly one unimodular constant per ray.**
Seeding the recursion with `c · F(ξ)`, `|c| = 1`, returns `c^m · F(mξ)`. -/
theorem bispecRecon_gauge (F : R3 → ℂ) (ξ : R3) (hF : ∀ m : ℕ, 1 ≤ m → F (m • ξ) ≠ 0)
    (c : ℂ) (hc : Complex.normSq c = 1) :
    ∀ m : ℕ, bispecRecon (F 0) (c * F ξ) (fun k => bispec F (k • ξ) ξ) m = c ^ m * F (m • ξ)
  | 0 => by simp [bispecRecon]
  | 1 => by simp [bispecRecon]
  | n + 2 => by
    rw [bispecRecon, bispecRecon_gauge F ξ hF c hc (n + 1)]
    have h1 : conj (F ((n + 1) • ξ)) ≠ 0 := (map_ne_zero _).2 (hF (n + 1) (by omega))
    have hξ : conj (F ξ) ≠ 0 := (map_ne_zero _).2 (by simpa using hF 1 le_rfl)
    have hc' : c * conj c = 1 := by rw [Complex.mul_conj, hc, Complex.ofReal_one]
    have hc0 : conj c ≠ 0 := by
      intro h; rw [h, mul_zero] at hc'; exact zero_ne_one hc'
    have hs : (n + 2) • ξ = (n + 1) • ξ + ξ := succ_nsmul ξ (n + 1)
    rw [div_eq_iff (by simp only [map_mul, map_pow]; exact mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ hc0) h1) (mul_ne_zero hc0 hξ)), bispec, hs]
    simp only [map_mul, map_pow, Complex.conj_conj]
    have hp : c ^ (n + 2) * conj c ^ (n + 2) = 1 := by rw [← mul_pow, hc', one_pow]
    linear_combination (-(conj (F ((n + 1) • ξ)) * conj (F ξ) * F ((n + 1) • ξ + ξ))) * hp

/-- **Global uniqueness up to a unimodular character.** If two Hermitian (real-object) Fourier
data `F, G` have the same bispectrum and `F` never vanishes, then `G = u · F` with `|u| = 1`
and `u(a + b) = u(a) u(b)`: the only freedom is a multiplicative phase character. -/
theorem bispec_eq_imp_character (F G : R3 → ℂ) (hF : ∀ ξ, F ξ ≠ 0)
    (hFs : ∀ ξ, F (-ξ) = conj (F ξ)) (hGs : ∀ ξ, G (-ξ) = conj (G ξ))
    (hB : bispec G = bispec F) :
    ∃ u : R3 → ℂ, (∀ ξ, Complex.normSq (u ξ) = 1) ∧ (∀ a b, u (a + b) = u a * u b) ∧
      ∀ ξ, G ξ = u ξ * F ξ := by
  set u : R3 → ℂ := fun ξ => G ξ / F ξ with hu
  have hG : ∀ ξ, G ξ = u ξ * F ξ := fun ξ => by simp [u, div_mul_cancel₀ _ (hF ξ)]
  have key : ∀ a b, u a * u b * conj (u (a + b)) = 1 := by
    intro a b
    have h := congrFun (congrFun hB a) b
    simp only [bispec] at h
    rw [hG a, hG b, hG (a + b), map_mul] at h
    have hne : F a * F b * conj (F (a + b)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hF a) (hF b)) ((map_ne_zero _).2 (hF _))
    apply mul_right_cancel₀ hne
    linear_combination h
  have hneg : ∀ ξ, u (-ξ) = conj (u ξ) := by
    intro ξ; simp only [u, hFs, hGs, map_div₀]
  have hn : ∀ ξ, (Complex.normSq (u ξ) : ℂ) * conj (u 0) = 1 := by
    intro ξ
    have := key ξ (-ξ)
    rwa [add_neg_cancel, hneg, Complex.mul_conj] at this
  have hu0 : conj (u 0) = 1 := by
    set r := Complex.normSq (u 0) with hr
    have h0 := hn 0
    have hr0 : r ≠ 0 := by
      rintro h; rw [← hr, h, Complex.ofReal_zero, zero_mul] at h0; exact zero_ne_one h0
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
    have hc : conj (u 0) = ((r⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]; field_simp; linear_combination h0
    have hu : u 0 = ((r⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.conj_conj (u 0), hc, Complex.conj_ofReal]
    have hrr : r = r⁻¹ * r⁻¹ := by
      have := congrArg Complex.normSq hu
      rwa [Complex.normSq_ofReal] at this
    have hr3 : r ^ 3 = 1 := by
      field_simp at hrr; linear_combination hrr
    have hr1 : r = 1 := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) (by norm_num)).1 hr3
    rw [hc, hr1, inv_one, Complex.ofReal_one]
  have hnorm : ∀ ξ, Complex.normSq (u ξ) = 1 := by
    intro ξ
    have := hn ξ
    rw [hu0, mul_one] at this
    exact_mod_cast this
  refine ⟨u, hnorm, fun a b => ?_, hG⟩
  have hk := key a b
  have hab : u (a + b) * conj (u (a + b)) = 1 := by
    rw [Complex.mul_conj, hnorm, Complex.ofReal_one]
  linear_combination (-u (a + b)) * hk + (u a * u b) * hab

/-- A unimodular multiplicative `u` packaged as an additive character of `ℝ³`. -/
def charOf (u : R3 → ℂ) (h0 : u 0 = 1) (hmul : ∀ a b, u (a + b) = u a * u b) : AddChar R3 ℂ where
  toFun := u
  map_zero_eq_one' := h0
  map_add_eq_mul' := hmul

theorem char_zero_eq_one (u : R3 → ℂ) (hn : ∀ ξ, Complex.normSq (u ξ) = 1)
    (hmul : ∀ a b, u (a + b) = u a * u b) : u 0 = 1 := by
  have h := hmul 0 0
  rw [add_zero] at h
  have hne : u 0 ≠ 0 := by
    intro h'; have := hn 0; rw [h', map_zero] at this; exact zero_ne_one this
  exact (mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm))

/-- The cubic sampling lattice `h ℤ³` (generators `h e_i`). -/
def latticePt (h : ℝ) (m : Fin 3 → ℤ) : R3 := ∑ i, m i • EuclideanSpace.single i h

/-- **On a sampling lattice, the character ambiguity is exactly a linear phase (a translation).**
For every unimodular character `u` and spacing `h ≠ 0` there is `t ∈ ℝ³` with
`u(p) = e^{-2πi⟪t, p⟫}` at every lattice point `p ∈ hℤ³`. -/
theorem character_eq_linearPhase_on_lattice (u : R3 → ℂ) (hn : ∀ ξ, Complex.normSq (u ξ) = 1)
    (hmul : ∀ a b, u (a + b) = u a * u b) (h : ℝ) (hh : h ≠ 0) :
    ∃ t : R3, ∀ m : Fin 3 → ℤ, u (latticePt h m) = 𝐞 (-⟪t, latticePt h m⟫) := by
  set ψ := charOf u (char_zero_eq_one u hn hmul) hmul
  set θ : Fin 3 → ℝ := fun i => Complex.arg (u (EuclideanSpace.single i h))
  refine ⟨WithLp.toLp 2 fun i => -θ i / (2 * Real.pi * h), fun m => ?_⟩
  have hu : ∀ i, u (EuclideanSpace.single i h) = Complex.exp (θ i * Complex.I) := by
    intro i
    have h1 := Complex.norm_mul_exp_arg_mul_I (u (EuclideanSpace.single i h))
    have hn1 : ‖u (EuclideanSpace.single i h)‖ = 1 := by
      rw [Complex.norm_def, hn, Real.sqrt_one]
    rw [hn1, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  have lhs : u (latticePt h m) = ∏ i, Complex.exp (θ i * Complex.I) ^ m i := by
    change ψ (latticePt h m) = _
    rw [latticePt, Fin.sum_univ_three, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      Fin.prod_univ_three]
    simp only [AddChar.map_zsmul_eq_zpow]
    simp only [ψ, charOf, AddChar.coe_mk, hu]
  rw [lhs, Real.fourierChar_apply]
  simp_rw [← Complex.exp_int_mul]
  rw [← Complex.exp_sum]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [latticePt, inner_sum, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
    EuclideanSpace.inner_single_right, conj_trivial]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  field_simp

/-! ## Twin-image witness: intensity correlations alone do not fix the phase -/

/-- Reflecting the object (`x_j ↦ −x_j`) conjugates its Fourier data. -/
theorem objectFT_reflect {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (ξ : R3) :
    objectFT α (fun j => -x j) ξ = conj (objectFT α x ξ) := by
  simp only [objectFT, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_left]

/-- A reflected object produces exactly the same HBT intensity correlations. -/
theorem hbt_correlation_reflect {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q Δ : R3) :
    ∫ φ, speckleIntensity α (fun j => -x j) (q + Δ) φ *
        speckleIntensity α (fun j => -x j) q φ ∂phaseMeasure n =
      ∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n := by
  rw [hbt_correlation, hbt_correlation, objectFT_reflect, Complex.normSq_conj]

/-- ... but its bispectrum is the complex conjugate. -/
theorem bispec_objectFT_reflect {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (a b : R3) :
    bispec (objectFT α fun j => -x j) a b = conj (bispec (objectFT α x) a b) := by
  simp only [bispec, objectFT_reflect, map_mul]

/-- Witness amplitudes: emitter intensities `1, 2, 4`. -/
def twinAmp : Fin 3 → ℂ := ![1, 1 + Complex.I, 2]

/-- Witness positions: `0, e₁, 2e₁` on a line. -/
def twinPos (j : Fin 3) : R3 := EuclideanSpace.single 0 (j : ℝ)

/-- Witness frequency `ξ₀ = e₁ / 4`. -/
def twinFreq : R3 := EuclideanSpace.single 0 (1 / 4 : ℝ)

theorem fourierChar_neg_quarter : (𝐞 (-(1 / 4 : ℝ)) : ℂ) = -Complex.I := by
  rw [Real.fourierChar_apply, ← Complex.exp_neg_pi_div_two_mul_I]
  congr 1; push_cast; ring

theorem fourierChar_neg_half : (𝐞 (-(1 / 2 : ℝ)) : ℂ) = -1 := by
  rw [Real.fourierChar_apply, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

theorem fourierChar_neg_one : (𝐞 (-(1 : ℝ)) : ℂ) = 1 := by
  rw [Real.fourierChar_apply, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

theorem twin_objectFT_freq : objectFT twinAmp twinPos twinFreq = -3 - 2 * Complex.I := by
  simp only [objectFT, Fin.sum_univ_three, twinPos, twinFreq, weight, twinAmp,
    EuclideanSpace.inner_single_left, PiLp.single_eq_same]
  norm_num [Complex.normSq_apply, fourierChar_neg_quarter, fourierChar_neg_half]
  ring

theorem twin_objectFT_double : objectFT twinAmp twinPos (twinFreq + twinFreq) = 3 := by
  have h : twinFreq + twinFreq = EuclideanSpace.single 0 (1 / 2 : ℝ) := by
    rw [twinFreq, ← PiLp.single_add]; norm_num
  rw [h]
  simp only [objectFT, Fin.sum_univ_three, twinPos, weight, twinAmp,
    EuclideanSpace.inner_single_left, PiLp.single_eq_same]
  norm_num [Complex.normSq_apply, fourierChar_neg_half, fourierChar_neg_one]

/-- The witness bispectrum value `B(ξ₀, ξ₀) = 15 + 36i` is not real. -/
theorem twin_bispec : bispec (objectFT twinAmp twinPos) twinFreq twinFreq =
    15 + 36 * Complex.I := by
  rw [bispec, twin_objectFT_freq, twin_objectFT_double, Complex.conj_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Twin-image witness.** The reflected witness object has the same HBT intensity correlations
for every `q, Δ`, yet no translate of the witness has its bispectrum: the Fourier modulus
`|η̂|²` alone does not determine the object up to translation, the bispectrum does. -/
theorem twin_image_witness :
    (∀ q Δ : R3,
      ∫ φ, speckleIntensity twinAmp (fun j => -twinPos j) (q + Δ) φ *
          speckleIntensity twinAmp (fun j => -twinPos j) q φ ∂phaseMeasure 3 =
        ∫ φ, speckleIntensity twinAmp twinPos (q + Δ) φ *
          speckleIntensity twinAmp twinPos q φ ∂phaseMeasure 3) ∧
    ∀ t : R3, bispec (objectFT twinAmp fun j => twinPos j + t) ≠
      bispec (objectFT twinAmp fun j => -twinPos j) := by
  refine ⟨fun q Δ => hbt_correlation_reflect _ _ q Δ, fun t h => ?_⟩
  have h1 := congrFun (congrFun h twinFreq) twinFreq
  rw [bispec_objectFT_translate, bispec_objectFT_reflect, twin_bispec] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-! ## Capstone -/

/-- **Speckle intensity-correlation tomography, end to end.** For every incoherent emitter object:
the mean speckle intensity is `W`; the HBT correlation is `W² + |η̂(Δ)|² − Σ w²`; `|η̂(Δ)|²` is a
closed form in the first two intensity moments and equals the pair-difference (Wiener–Khinchin)
sum; the bispectrum is translation invariant; and when `η̂` has no zero on the ray `ℕ≥1 • ξ` the
bispectrum recursion returns `η̂(mξ)` exactly. -/
theorem speckle_tomography_capstone {n : ℕ} (α : Fin n → ℂ) (x : Fin n → R3) (q Δ ξ t : R3)
    (hF : ∀ m : ℕ, 1 ≤ m → objectFT α x (m • ξ) ≠ 0) :
    (∫ φ, speckleIntensity α x q φ ∂phaseMeasure n = totalWeight α) ∧
    (∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n =
      totalWeight α ^ 2 + Complex.normSq (objectFT α x Δ) - ∑ j, weight α j ^ 2) ∧
    (Complex.normSq (objectFT α x Δ) =
      (∫ φ, speckleIntensity α x (q + Δ) φ * speckleIntensity α x q φ ∂phaseMeasure n) -
        (∫ φ, speckleIntensity α x q φ * speckleIntensity α x q φ ∂phaseMeasure n) +
          (∫ φ, speckleIntensity α x q φ ∂phaseMeasure n) ^ 2) ∧
    ((Complex.normSq (objectFT α x Δ) : ℂ) =
      ∑ j, ∑ k, ((weight α j * weight α k : ℝ) : ℂ) * 𝐞 (-⟪x j - x k, Δ⟫)) ∧
    bispec (objectFT α fun j => x j + t) = bispec (objectFT α x) ∧
    ∀ m : ℕ, bispecRecon (objectFT α x 0) (objectFT α x ξ)
      (fun k => bispec (objectFT α x) (k • ξ) ξ) m = objectFT α x (m • ξ) :=
  ⟨integral_speckleIntensity α x q, hbt_correlation α x q Δ,
    normSq_objectFT_eq_of_intensity α x q Δ, normSq_objectFT_eq_pair_sum α x Δ,
    bispec_objectFT_translate α x t, bispecRecon_eq _ ξ hF⟩

end MathlibExt.Analysis.Scattering.SpeckleIntensityCorrelationTomography3D
