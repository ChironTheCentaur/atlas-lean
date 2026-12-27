/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Crystallographic Phase Retrieval: Obstructions, Bispectrum Stability & Sparse Recovery (AH40)

This module formalizes core theorems of the mathematical theory of **crystallographic phase
retrieval** on the cyclic group `ℤ / N ℤ` (following Bendory–Edidin 2020/2022, Patterson
homometry, and Sadler–Giannakis / Kakarala bispectrum theory):

## Main Results

1. **Cyclic / Dihedral Crystallographic Group, DFT, Wiener–Khinchin & Patterson Homometry
   (`Section 1`):**
   - `dft_inversion` & `idft_dft`: exact forward/inverse DFT on `ZMod N` for every `N ≥ 1`.
   - `dft_parseval`: exact Parseval identity `∑ k, ‖dft x k‖² = N * ∑ n, ‖x n‖²`.
   - `dft_autocorr_eq_powerSpec` & `powerSpec_eq_iff_autocorr_eq`: exact Wiener–Khinchin duality
     between cyclic autocorrelation `autocorr x` and power spectrum `powerSpec x k = ‖dft x k‖²`.
   - `powerSpec_eq_of_sameCrystOrbit`: exact invariance of the power spectrum under the full
     crystallographic symmetry group `S¹ × D_N` (global phase, cyclic shifts, conjugate
     reflection / enantiomorphs).
   - `powerSpec_cyclicConv_homometric`: exact **Patterson homometric convolution theorem**:
     `a ⋆ b` and `a ⋆ reflectConj b` have identical power spectrum.

2. **Universal Non-Uniqueness Obstructions from the Power Spectrum (`Section 2`):**
   - `powerSpec_nonuniqueness_complex`: for every `N ≥ 3`, constructs explicit signals
     `u, v : ZMod N → ℂ` with identical power spectrum that do NOT lie in the same
     crystallographic orbit `SameCrystOrbit u v`.
   - `powerSpec_nonuniqueness_real`: for every `N ≥ 5`, constructs explicit **purely real**
     signals `u, v : ZMod N → ℝ` with identical power spectrum and `¬ SameCrystOrbit u v`.

3. **Bispectrum (Triple-Correlation) Global Orbit Uniqueness & Explicit Lipschitz Stability
   (`Section 3`):**
   - `bispectrum_cyclicShift` & `dft2_tripleCorr_eq_bispectrum`: exact cyclic shift invariance
     and 2D Fourier duality of the cyclic triple correlation.
   - `bispectrum_global_orbit_uniqueness`: for EVERY `N ≥ 1` and ANY signal `x` on the
     Zariski-open generic set `∀ k, dft x k ≠ 0`, `bispectrum x = bispectrum y ↔
     SameCyclicOrbit x y` (recovering even the global phase!).
   - `unitCircle_pow_close_one_approx_dftRoot`: sharp root-of-unity approximation on `S¹`:
     `∃ s : ZMod N, ‖w - dftRoot N s‖ ≤ (π / (2 N)) * ‖w ^ N - 1‖`.
   - `bispectrum_quantitative_orbit_stability`: for ANY `N ≥ 1`, `0 < m ≤ M`, and signals with
     `m ≤ ‖dft x k‖ ≤ M` and bispectrum perturbation `≤ ε` (below an explicit threshold),
     proves **explicit Lipschitz `O(ε)` cyclic-orbit stability**:
     `√(∑_n ‖y n - cyclicShift s x n‖²) ≤ bispectrumStabilityConst N m M * ε`.

4. **Bendory–Edidin Sparse Crystallographic Phase Retrieval from Power Spectrum Alone
   (`Section 4`):**
   - `autocorr_eq_of_isSidonMod` & `sidon_known_support_phase_uniqueness`: for any collision-free
     (Sidon) support `S ⊆ ZMod N` with `|S| ≥ 3`, matching power spectra determine `y` up to a
     global phase `y = phaseMod θ x`.
   - `sidon_dihedral_support_cryst_uniqueness`: matching power spectra with shifted/reflected
     Sidon support forces `SameCrystOrbit x y`.
   - `lacunary_isSidonMod` & `lacunary_blind_support_recovery`: for ANY sparsity `K ≥ 3` and ANY
     lacunary lattice `0 = a₀ < a₁ < ... < a_{K-1} = L` (`3 a_j < a_{j+1}`, dilute regime
     `2 L < N`), the positive difference set uniquely determines the support `T ⊆ [0, L]` as
     either `S` or its exact reflection `L - S` (without assuming `T` is Sidon!).
   - `lacunary_blind_nonneg_crystallographic_uniqueness`: **blind crystallographic phase
     retrieval for arbitrary sparsity `K ≥ 3`!** For ANY nonnegative real electron density `x`
     on a `K`-point lacunary lattice and ANY nonnegative real `y` supported in `[0, L]` (with NO
     prior knowledge of `supp y` or its cardinality!), `powerSpec y = powerSpec x` implies
     `y = x` or `y` is the exact reflection `y (L - n) = x n`!
   - `lacunary_blind_complex_sidon_crystallographic_uniqueness`: blind recovery for arbitrary
     complex signals with unknown Sidon support in a shifted dilute window `[s, s + L]`.

5. **Unified Capstone (`Section 5`):** `crystallographic_phase_retrieval_capstone`.

### Honest Mathematical Scope
- This module formalizes discrete 1D crystallographic phase retrieval on `ZMod N`, covering
  power-spectrum non-uniqueness, exact bispectrum uniqueness & explicit Lipschitz orbit
  stability on the generic nonvanishing-DFT locus, Sidon-support uniqueness, and arbitrary-
  sparsity `K ≥ 3` lacunary blind recovery in the dilute regime `2 L < N`.
- Full algebraic-geometric classification of the generic uniqueness threshold `K < N / 2` for
  arbitrary non-lacunary supports (Bendory–Edidin 2020 conjecture / Edidin 2019 invariant-ring
  degree bounds via Groebner bases / Hilbert series) and 3D space-group crystallographic orbit
  classification are beyond the scope of this self-contained analytic/combinatorial module.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval

open scoped BigOperators ComplexConjugate

/-! ## Section 1: Cyclic / Dihedral Crystallographic Action, DFT, Parseval & Wiener–Khinchin -/

section DFTAndSymmetries

/-- Primitive-root character `e^{-2 π i m.val / N}` on `ZMod N`. -/
noncomputable def dftRoot (N : ℕ) (m : ZMod N) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℝ) / (N : ℝ)))

/-- Discrete Fourier Transform `x̂[k] = ∑_{n ∈ ZMod N} x[n] e^{-2 π i k n / N}`. -/
noncomputable def dft {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ n : ZMod N, x n * dftRoot N (k * n)

/-- Inverse Discrete Fourier Transform `x[n] = (1/N) ∑_{k ∈ ZMod N} y[k] e^{+2 π i k n / N}`. -/
noncomputable def idft {N : ℕ} [NeZero N] (y : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k : ZMod N, y k * star (dftRoot N (k * n))

/-- Cyclic shift `(S_s x)[n] = x[n - s]` on `ZMod N`. -/
def cyclicShift {N : ℕ} (s : ZMod N) (x : ZMod N → ℂ) : ZMod N → ℂ :=
  fun n => x (n - s)

/-- Conjugate reflection / enantiomorph `(R x)[n] = conj(x[-n])` on `ZMod N`. -/
def reflectConj {N : ℕ} (x : ZMod N → ℂ) : ZMod N → ℂ :=
  fun n => star (x (-n))

/-- Global phase modulation `(M_θ x)[n] = e^{i θ} x[n]`. -/
noncomputable def phaseMod {N : ℕ} (θ : ℝ) (x : ZMod N → ℂ) : ZMod N → ℂ :=
  fun n => Complex.exp (Complex.I * (θ : ℂ)) * x n

/-- Cyclic-shift orbit equivalence `y = S_s x`. -/
def SameCyclicOrbit {N : ℕ} (x y : ZMod N → ℂ) : Prop :=
  ∃ s : ZMod N, y = cyclicShift s x

/-- Full crystallographic (`S¹ × D_N`) orbit equivalence (phase, shift, conjugate reflection). -/
def SameCrystOrbit {N : ℕ} (x y : ZMod N → ℂ) : Prop :=
  ∃ (θ : ℝ) (s : ZMod N),
    y = phaseMod θ (cyclicShift s x) ∨ y = phaseMod θ (reflectConj (cyclicShift s x))

/-- Cyclic autocorrelation `a_x[m] = ∑_{n ∈ ZMod N} x[n + m] conj(x[n])`. -/
def autocorr {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (m : ZMod N) : ℂ :=
  ∑ n : ZMod N, x (n + m) * star (x n)

/-- DFT power spectrum `P_x[k] = ‖x̂[k]‖²`. -/
noncomputable def powerSpec {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  ‖dft x k‖ ^ 2

/-- Cyclic convolution `(a ⋆ b)[n] = ∑_{m ∈ ZMod N} a[m] b[n - m]`. -/
def cyclicConv {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  ∑ m : ZMod N, a m * b (n - m)

/-- Cyclic bispectrum `B_x(k₁, k₂) = x̂[k₁] x̂[k₂] conj(x̂[k₁ + k₂])`. -/
noncomputable def bispectrum {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k₁ k₂ : ZMod N) : ℂ :=
  dft x k₁ * dft x k₂ * star (dft x (k₁ + k₂))

/-- Cyclic triple correlation `T_x(m₁, m₂) = ∑_n x[n + m₁] x[n + m₂] conj(x[n])`?
Note: to match `B_x(k₁, k₂) = x̂[k₁] x̂[k₂] conj(x̂[k₁ + k₂])`, the exact dual is
`T_x(m₁, m₂) = ∑_{n ∈ ZMod N} x[n + m₁] x[n + m₂] conj(x[n])` with forward transform
`∑_{m₁, m₂} T_x(m₁, m₂) dftRoot N (k₁ * m₁) dftRoot N (k₂ * m₂)`. -/
def tripleCorr {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (m₁ m₂ : ZMod N) : ℂ :=
  ∑ n : ZMod N, x (n + m₁) * x (n + m₂) * star (x n)

/-- Squared `ℓ²` norm `∑_{n ∈ ZMod N} ‖x[n]‖²`. -/
noncomputable def signalNormSq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) : ℝ :=
  ∑ n : ZMod N, ‖x n‖ ^ 2

/-! ### Private root-of-unity and elementary DFT helpers -/

private lemma dftRoot_zero (N : ℕ) [NeZero N] : dftRoot N 0 = 1 := by
  unfold dftRoot
  simp

private lemma dftRoot_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    dftRoot N (a + b) = dftRoot N a * dftRoot N b := by
  unfold dftRoot
  rw [← Complex.exp_add]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : a.val + b.val = N * ((a.val + b.val) / N) + (a + b).val := by
    rw [ZMod.val_add]
    exact (Nat.div_add_mod (a.val + b.val) N).symm
  set q : ℕ := (a.val + b.val) / N
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) = (N : ℂ) * (q : ℂ) + ((a + b).val : ℂ) := by
    exact_mod_cast hdiv
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℝ) : ℂ) / ((N : ℝ) : ℂ)) +
      -2 * (Real.pi : ℂ) * Complex.I * (((b.val : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
      -2 * (Real.pi : ℂ) * Complex.I * ((((a + b).val : ℝ) : ℂ) / ((N : ℝ) : ℂ)) +
      ((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hfrac : ((a.val : ℂ) + (b.val : ℂ)) / (N : ℂ) =
        (q : ℂ) + ((a + b).val : ℂ) / (N : ℂ) := by
      rw [hcast, add_div, mul_div_cancel_left₀ _ hNne]
    linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * hfrac
  have hpi : Complex.exp (((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (-q : ℤ)
  rw [harg, Complex.exp_add, hpi, mul_one]

private lemma dftRoot_of_int_cast (N : ℕ) [NeZero N] (m : ℤ) :
    dftRoot N (m : ZMod N) = Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) / (N : ℝ))) := by
  unfold dftRoot
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdvd : (N : ℤ) ∣ (((m : ZMod N).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hdvd
  have hcast : (((m : ZMod N).val : ℂ)) = (m : ℂ) + (N : ℂ) * (k : ℂ) := by
    have h1 : (((m : ZMod N).val : ℤ)) = m + (N : ℤ) * k := by linarith
    exact_mod_cast h1
  have harg : -2 * (Real.pi : ℂ) * Complex.I * ((((m : ZMod N).val : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
      -2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) : ℂ) / ((N : ℝ) : ℂ)) +
      ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hfrac : (((m : ZMod N).val : ℂ)) / (N : ℂ) = (m : ℂ) / (N : ℂ) + (k : ℂ) := by
      rw [hcast, add_div, mul_div_cancel_left₀ _ hNne]
    linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * hfrac
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]

private lemma dftRoot_star (N : ℕ) [NeZero N] (m : ZMod N) :
    star (dftRoot N m) = dftRoot N (-m) := by
  have h1 : star (dftRoot N m) * dftRoot N m = 1 := by
    unfold dftRoot
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : (starRingEnd ℂ) (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℝ) : ℂ) / ((N : ℝ) : ℂ))) +
        -2 * ↑Real.pi * Complex.I * (((m.val : ℝ) : ℂ) / ((N : ℝ) : ℂ)) = 0 := by
      simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [h0, Complex.exp_zero]
  have h2 : dftRoot N (-m) * dftRoot N m = 1 := by
    rw [← dftRoot_add, neg_add_cancel, dftRoot_zero]
  have hne : dftRoot N m ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma norm_dftRoot (N : ℕ) [NeZero N] (m : ZMod N) : ‖dftRoot N m‖ = 1 := by
  unfold dftRoot
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (((m.val : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
      ((-2 * Real.pi * ((m.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma dftRoot_pow_nat (N : ℕ) [NeZero N] (m : ZMod N) (n : ℕ) :
    (dftRoot N m) ^ n = dftRoot N ((n : ZMod N) * m) := by
  induction n with
  | zero => simp [dftRoot_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← dftRoot_add]
    congr 1; push_cast; ring

private lemma dftRoot_eq_one_iff (N : ℕ) [NeZero N] (m : ZMod N) :
    dftRoot N m = 1 ↔ m = 0 := by
  constructor
  · intro h
    unfold dftRoot at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have h2pi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have heqC : (-((m.val : ℝ) / (N : ℝ) : ℂ)) = (k : ℂ) := by
      apply mul_right_cancel₀ h2pi
      linear_combination hk
    have heqR : -((m.val : ℝ) / (N : ℝ)) = (k : ℝ) := by
      exact_mod_cast heqC
    have hmul : -((m.val : ℝ)) = (k : ℝ) * (N : ℝ) := by
      have := (div_eq_iff hNpos.ne').mp (by linarith : (m.val : ℝ) / (N : ℝ) = -(k : ℝ))
      linarith
    have hm_lt : (m.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt m)
    have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    subst hk0
    have hm0 : m.val = 0 := by
      have h0 : (m.val : ℝ) = 0 := by
        rw [Int.cast_zero, zero_mul] at hmul
        linarith
      exact_mod_cast h0
    exact (ZMod.val_eq_zero m).mp hm0
  · rintro rfl; exact dftRoot_zero N

private lemma sum_dftRoot_eq (N : ℕ) [NeZero N] (k : ZMod N) :
    ∑ n : ZMod N, dftRoot N (k * n) = if k = 0 then (N : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [dftRoot_zero]
  · simp only [hk, ↓reduceIte]
    set S : ℂ := ∑ n : ZMod N, dftRoot N (k * n)
    have hshift : S = dftRoot N k * S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun n => dftRoot N (k * n))]
      refine Finset.sum_congr rfl fun n _ => ?_
      change dftRoot N (k * (n + 1)) = dftRoot N k * dftRoot N (k * n)
      rw [mul_add, mul_one, dftRoot_add, mul_comm]
    have hmul : (1 - dftRoot N k) * S = 0 := by linear_combination hshift
    have hne : 1 - dftRoot N k ≠ 0 := by
      intro h0
      have h1 : dftRoot N k = 1 := by linear_combination -h0
      exact hk ((dftRoot_eq_one_iff N k).mp h1)
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- **Exact DFT Inversion (`idft (dft x) = x` and `dft (idft y) = y`):**
for every `N ≥ 1` and every `x, y : ZMod N → ℂ`. -/
theorem dft_inversion {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    idft (dft x) = x ∧ dft (idft x) = x := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · funext n
    unfold idft dft
    simp_rw [Finset.sum_mul, dftRoot_star]
    rw [Finset.sum_comm]
    have hterm : ∀ m : ZMod N,
        (∑ k : ZMod N, x m * dftRoot N (k * m) * dftRoot N (-(k * n))) =
          x m * if (m - n) = 0 then (N : ℂ) else 0 := fun m => by
      have h1 : ∀ k : ZMod N, x m * dftRoot N (k * m) * dftRoot N (-(k * n)) =
          x m * dftRoot N ((m - n) * k) := fun k => by
        rw [mul_assoc, ← dftRoot_add]
        congr 2; ring
      simp_rw [h1, ← Finset.mul_sum, sum_dftRoot_eq]
    simp_rw [hterm]
    have hsum : (∑ m : ZMod N, x m * if m - n = 0 then (N : ℂ) else 0) = x n * (N : ℂ) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have hne : m - n ≠ 0 := sub_ne_zero.mpr hmn
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ n) h
    rw [hsum]; field_simp [hNne]
  · funext k
    unfold dft idft
    simp_rw [Finset.mul_sum, Finset.sum_mul, dftRoot_star]
    rw [Finset.sum_comm]
    have hterm : ∀ j : ZMod N,
        (∑ n : ZMod N, (N : ℂ)⁻¹ * (x j * dftRoot N (-(j * n))) * dftRoot N (k * n)) =
          (N : ℂ)⁻¹ * x j * if (k - j) = 0 then (N : ℂ) else 0 := fun j => by
      have h1 : ∀ n : ZMod N,
          (N : ℂ)⁻¹ * (x j * dftRoot N (-(j * n))) * dftRoot N (k * n) =
            (N : ℂ)⁻¹ * x j * dftRoot N ((k - j) * n) := fun n => by
        rw [mul_assoc, mul_assoc, ← dftRoot_add, ← mul_assoc]
        congr 2; ring
      simp_rw [h1, ← Finset.mul_sum, sum_dftRoot_eq]
    simp_rw [hterm]
    have hsum : (∑ j : ZMod N, (N : ℂ)⁻¹ * x j * if k - j = 0 then (N : ℂ) else 0) =
        (N : ℂ)⁻¹ * x k * (N : ℂ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum]; field_simp [hNne]

/-- **Exact Parseval / Plancherel Identity on `ZMod N`:**
`∑ k, ‖dft x k‖² = N * ∑ n, ‖x n‖²`. -/
theorem dft_parseval {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖dft x k‖ ^ 2 = (N : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 := by
  suffices hC : (∑ k : ZMod N, ((‖dft x k‖ ^ 2 : ℝ) : ℂ)) =
      (N : ℂ) * ∑ n : ZMod N, ((‖x n‖ ^ 2 : ℝ) : ℂ) by
    exact_mod_cast hC
  have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnormC]
  unfold dft
  simp_rw [Complex.star_def, map_sum, map_mul, ← Complex.star_def, dftRoot_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ n : ZMod N,
      (∑ k : ZMod N, ∑ m : ZMod N, x n * dftRoot N (k * n) * (star (x m) * dftRoot N (-(k * m)))) =
        (N : ℂ) * (x n * star (x n)) := fun n => by
    rw [Finset.sum_comm]
    have hterm : ∀ m : ZMod N,
        (∑ k : ZMod N, x n * dftRoot N (k * n) * (star (x m) * dftRoot N (-(k * m)))) =
          x n * star (x m) * if (n - m) = 0 then (N : ℂ) else 0 := fun m => by
      have h1 : ∀ k : ZMod N,
          x n * dftRoot N (k * n) * (star (x m) * dftRoot N (-(k * m))) =
            x n * star (x m) * dftRoot N ((n - m) * k) := fun k => by
        calc x n * dftRoot N (k * n) * (star (x m) * dftRoot N (-(k * m)))
            = x n * star (x m) * (dftRoot N (k * n) * dftRoot N (-(k * m))) := by ring
          _ = x n * star (x m) * dftRoot N ((n - m) * k) := by
              rw [← dftRoot_add]; congr 2; ring
      simp_rw [h1, ← Finset.mul_sum, sum_dftRoot_eq]
    simp_rw [hterm]
    rw [Finset.sum_eq_single n]
    · simp [mul_comm]
    · intro m _ hmn
      have hne : n - m ≠ 0 := sub_ne_zero.mpr hmn.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ n) h
  simp_rw [hinner]

/-- **Exact Wiener–Khinchin Theorem on `ZMod N`:**
the DFT of the cyclic autocorrelation equals the power spectrum:
`dft (autocorr x) k = (powerSpec x k : ℂ)`. -/
theorem dft_autocorr_eq_powerSpec {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) :
    dft (autocorr x) k = (powerSpec x k : ℂ) := by
  unfold powerSpec
  unfold dft autocorr
  rw [Complex.ofReal_pow, show ((‖∑ n : ZMod N, x n * dftRoot N (k * n)‖ : ℝ) : ℂ) ^ 2 =
      (∑ n : ZMod N, x n * dftRoot N (k * n)) * star (∑ n : ZMod N, x n * dftRoot N (k * n)) by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hreidx : ∀ n : ZMod N,
      (∑ m : ZMod N, x (n + m) * star (x n) * dftRoot N (k * m)) =
        (∑ r : ZMod N, x r * dftRoot N (k * r)) * (star (x n) * star (dftRoot N (k * n))) :=
    fun n => by
      rw [Finset.sum_mul]
      rw [← Equiv.sum_comp (Equiv.addLeft n) (fun r => x r * dftRoot N (k * r) *
        (star (x n) * star (dftRoot N (k * n))))]
      refine Finset.sum_congr rfl fun m _ => ?_
      change x (n + m) * star (x n) * dftRoot N (k * m) =
        x (n + m) * dftRoot N (k * (n + m)) * (star (x n) * star (dftRoot N (k * n)))
      rw [dftRoot_star]
      calc x (n + m) * star (x n) * dftRoot N (k * m)
          = x (n + m) * star (x n) * dftRoot N (k * (n + m) + -(k * n)) := by
              congr 2; ring
        _ = x (n + m) * star (x n) * (dftRoot N (k * (n + m)) * dftRoot N (-(k * n))) := by
              rw [dftRoot_add]
        _ = x (n + m) * dftRoot N (k * (n + m)) * (star (x n) * dftRoot N (-(k * n))) := by ring
  simp_rw [hreidx, ← Finset.mul_sum, Complex.star_def, ← map_mul, ← map_sum, ← Finset.sum_mul]

/-- **Wiener–Khinchin Equivalence:** two signals on `ZMod N` have the same power spectrum
if and only if they have the same cyclic autocorrelation. -/
theorem powerSpec_eq_iff_autocorr_eq {N : ℕ} [NeZero N] (x y : ZMod N → ℂ) :
    powerSpec x = powerSpec y ↔ autocorr x = autocorr y := by
  constructor
  · intro h
    have hdft : dft (autocorr x) = dft (autocorr y) := funext fun k => by
      rw [dft_autocorr_eq_powerSpec, dft_autocorr_eq_powerSpec, h]
    calc autocorr x = idft (dft (autocorr x)) := (dft_inversion (autocorr x)).1.symm
      _ = idft (dft (autocorr y)) := by rw [hdft]
      _ = autocorr y := (dft_inversion (autocorr y)).1
  · intro h
    funext k
    have hc : (powerSpec x k : ℂ) = (powerSpec y k : ℂ) := by
      rw [← dft_autocorr_eq_powerSpec, ← dft_autocorr_eq_powerSpec, h]
    exact Complex.ofReal_injective hc

private lemma dft_cyclicShift {N : ℕ} [NeZero N] (s : ZMod N) (x : ZMod N → ℂ) (k : ZMod N) :
    dft (cyclicShift s x) k = dftRoot N (k * s) * dft x k := by
  unfold dft cyclicShift
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun n => x (n - s) * dftRoot N (k * n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  change x (n + s - s) * dftRoot N (k * (n + s)) = dftRoot N (k * s) * (x n * dftRoot N (k * n))
  rw [add_sub_cancel_right, mul_add, dftRoot_add]
  ring

private lemma dft_reflectConj {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) :
    dft (reflectConj x) k = star (dft x k) := by
  unfold dft reflectConj
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) (fun n => star (x (-n)) * dftRoot N (k * n))]
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  change star (x (-(-n))) * dftRoot N (k * (-n)) = (starRingEnd ℂ) (x n * dftRoot N (k * n))
  rw [neg_neg, map_mul, ← Complex.star_def, dftRoot_star, mul_neg]

private lemma dft_phaseMod {N : ℕ} [NeZero N] (θ : ℝ) (x : ZMod N → ℂ) (k : ZMod N) :
    dft (phaseMod θ x) k = Complex.exp (Complex.I * (θ : ℂ)) * dft x k := by
  unfold dft phaseMod
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- **Crystallographic Symmetry Invariance of the Power Spectrum:**
any two signals in the same `S¹ × D_N` crystallographic orbit (`SameCrystOrbit x y`) have
identical power spectra. -/
theorem powerSpec_eq_of_sameCrystOrbit {N : ℕ} [NeZero N] {x y : ZMod N → ℂ}
    (h : SameCrystOrbit x y) : powerSpec x = powerSpec y := by
  obtain ⟨θ, s, rfl | rfl⟩ := h
  · funext k
    unfold powerSpec
    rw [dft_phaseMod, dft_cyclicShift, norm_mul, norm_mul,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, norm_dftRoot, one_mul, one_mul]
  · funext k
    unfold powerSpec
    rw [dft_phaseMod, dft_reflectConj, dft_cyclicShift, norm_mul, norm_star, norm_mul,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, norm_dftRoot, one_mul, one_mul]

private lemma dft_cyclicConv {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (k : ZMod N) :
    dft (cyclicConv a b) k = dft a k * dft b k := by
  unfold dft cyclicConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m : ZMod N,
      (∑ n : ZMod N, a m * b (n - m) * dftRoot N (k * n)) =
        a m * dftRoot N (k * m) * ∑ r : ZMod N, b r * dftRoot N (k * r) := fun m => by
    rw [Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight m) (fun n => a m * b (n - m) * dftRoot N (k * n))]
    refine Finset.sum_congr rfl fun r _ => ?_
    change a m * b (r + m - m) * dftRoot N (k * (r + m)) =
      a m * dftRoot N (k * m) * (b r * dftRoot N (k * r))
    rw [add_sub_cancel_right, mul_add, dftRoot_add]
    ring
  simp_rw [hinner]

/-- **Patterson Homometric Convolution Theorem:**
for ANY two signals `a, b : ZMod N → ℂ`, the cyclic convolutions `a ⋆ b` and `a ⋆ reflectConj b`
have identical power spectra (the fundamental algebraic mechanism behind crystallographic
homometric non-uniqueness). -/
theorem powerSpec_cyclicConv_homometric {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) :
    powerSpec (cyclicConv a b) = powerSpec (cyclicConv a (reflectConj b)) := by
  funext k
  unfold powerSpec
  rw [dft_cyclicConv, dft_cyclicConv, dft_reflectConj, norm_mul, norm_mul, norm_star]

end DFTAndSymmetries

/-! ## Section 2: Universal Non-Uniqueness Obstructions from the Power Spectrum -/

section NonUniquenessObstructions

/-- **Universal Complex Power-Spectrum Non-Uniqueness (`∀ N ≥ 3`):**
for EVERY dimension `N ≥ 3`, there exist explicit signals `u, v : ZMod N → ℂ` having the
exact same power spectrum (`powerSpec u = powerSpec v`) yet NOT lying in the same
crystallographic orbit (`¬ SameCrystOrbit u v`). -/
theorem powerSpec_nonuniqueness_complex {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ∃ u v : ZMod N → ℂ, powerSpec u = powerSpec v ∧ ¬ SameCrystOrbit u v := by
  have h10 : (1 : ZMod N) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega : N ≠ 1), ZMod.val_zero] at hval
    exact one_ne_zero hval
  have h20 : (2 : ZMod N) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have h2v : (2 : ZMod N).val = 2 := by
      change ((2 : ℕ) : ZMod N).val = 2
      exact ZMod.val_natCast_of_lt (by omega)
    rw [h2v, ZMod.val_zero] at hval
    omega
  have h21 : (2 : ZMod N) ≠ 1 := by
    intro h
    have h1 : (1 : ZMod N) = 0 := by linear_combination h
    exact h10 h1
  let U : ZMod N → ℂ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 then 1 else 0
  let V : ZMod N → ℂ := fun k => if k = 0 ∨ k = 1 then 1 else if k = 2 then -1 else 0
  refine ⟨idft U, idft V, ?_, ?_⟩
  · funext k
    unfold powerSpec
    rw [(dft_inversion U).2, (dft_inversion V).2]
    dsimp only [U, V]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : k = 1
      · simp [h1]
      · by_cases h2 : k = 2
        · simp [h2, h20, h21]
        · simp [h0, h1, h2]
  · rintro ⟨θ, s, h | h⟩
    · have hd := fun k => congrFun (congrArg dft h) k
      have hd' : ∀ k, V k = Complex.exp (Complex.I * (θ : ℂ)) * dftRoot N (k * s) * U k :=
        fun k => by
          have hk := hd k
          rw [(dft_inversion V).2, dft_phaseMod, dft_cyclicShift, (dft_inversion U).2] at hk
          rwa [← mul_assoc] at hk
      have hθ : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        have h0 := hd' 0
        simp [U, V, dftRoot_zero] at h0
        exact h0.symm
      have hs : s = 0 := by
        have h1 := hd' 1
        simp [U, V, hθ] at h1
        exact (dftRoot_eq_one_iff N s).mp h1.symm
      have h2 := hd' 2
      simp [U, V, h20, h21, hθ, hs, dftRoot_zero] at h2
      norm_num at h2
    · have hd := fun k => congrFun (congrArg dft h) k
      have hd' : ∀ k,
          V k = Complex.exp (Complex.I * (θ : ℂ)) * star (dftRoot N (k * s)) * star (U k) :=
        fun k => by
          have hk := hd k
          rw [(dft_inversion V).2, dft_phaseMod, dft_reflectConj, dft_cyclicShift,
            (dft_inversion U).2, star_mul, mul_comm (star (U k))] at hk
          rwa [← mul_assoc] at hk
      have hθ : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        have h0 := hd' 0
        simp [U, V, dftRoot_zero] at h0
        exact h0.symm
      have hs : s = 0 := by
        have h1 := hd' 1
        simp [U, V, hθ, dftRoot_star] at h1
        exact neg_eq_zero.mp ((dftRoot_eq_one_iff N (-s)).mp h1.symm)
      have h2 := hd' 2
      simp [U, V, h20, h21, hθ, hs, dftRoot_zero] at h2
      norm_num at h2

/-- **Universal Real Power-Spectrum Non-Uniqueness (`∀ N ≥ 5`):**
for EVERY dimension `N ≥ 5`, there exist explicit **purely real** signals `u, v : ZMod N → ℝ`
whose complex embeddings have identical power spectra yet do NOT lie in the same crystallographic
orbit `SameCrystOrbit`. -/
theorem powerSpec_nonuniqueness_real {N : ℕ} [NeZero N] (hN : 5 ≤ N) :
    ∃ u v : ZMod N → ℝ,
      powerSpec (fun n => (u n : ℂ)) = powerSpec (fun n => (v n : ℂ)) ∧
      ¬ SameCrystOrbit (fun n => (u n : ℂ)) (fun n => (v n : ℂ)) := by
  have hval_lt : ∀ m : ℕ, m < N → ((m : ZMod N).val) = m :=
    fun m hm => ZMod.val_natCast_of_lt hm
  have hne_of_lt : ∀ a b : ℕ, a < N → b < N → a ≠ b → (a : ZMod N) ≠ (b : ZMod N) :=
    fun a b ha hb hab heq => hab (by
      have := congrArg ZMod.val heq
      rwa [hval_lt a ha, hval_lt b hb] at this)
  have h20 : (2 : ZMod N) ≠ 0 := by simpa using hne_of_lt 2 0 (by omega) (by omega) (by omega)
  have h21 : (2 : ZMod N) ≠ 1 := by simpa using hne_of_lt 2 1 (by omega) (by omega) (by omega)
  have h2n1 : (2 : ZMod N) ≠ -1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by push_cast; linear_combination h
    exact hne_of_lt 3 0 (by omega) (by omega) (by omega) h3
  have hn20 : (-2 : ZMod N) ≠ 0 := by
    intro h; exact h20 (neg_eq_zero.mp h)
  have hn21 : (-2 : ZMod N) ≠ 1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by push_cast; linear_combination -h
    exact hne_of_lt 3 0 (by omega) (by omega) (by omega) h3
  have hn2n1 : (-2 : ZMod N) ≠ -1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by push_cast; linear_combination -h
    exact hne_of_lt 1 0 (by omega) (by omega) (by omega) h1
  let U : ZMod N → ℂ := fun k =>
    if k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 then 1 else 0
  let V : ZMod N → ℂ := fun k =>
    if k = 0 ∨ k = 1 ∨ k = -1 then 1 else if k = 2 ∨ k = -2 then -1 else 0
  have hsym_real : ∀ (W : ZMod N → ℂ), (∀ k, star (W k) = W (-k)) →
      ∀ n : ZMod N, star (idft W n) = idft W n := fun W hW n => by
    unfold idft
    rw [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N))
      (fun k => W k * (starRingEnd ℂ) (dftRoot N (k * n)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (starRingEnd ℂ) (W k * (starRingEnd ℂ) (dftRoot N (k * n))) =
      W (-k) * (starRingEnd ℂ) (dftRoot N ((-k) * n))
    rw [map_mul, ← Complex.star_def, star_star, hW k, dftRoot_star, neg_mul, neg_neg]
  have hU_sym : ∀ k : ZMod N, star (U k) = U (-k) := fun k => by
    dsimp only [U]
    have hiff : (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) ↔
        (-k = 0 ∨ -k = 1 ∨ -k = -1 ∨ -k = 2 ∨ -k = -2) := by
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (h | h | h | h | h) <;> (rw [← neg_neg k, h]; simp)
    by_cases h : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2
    · simp only [h, hiff.mp h, ↓reduceIte, star_one]
    · simp only [h, mt hiff.mpr h, ↓reduceIte, star_zero]
  have hV_sym : ∀ k : ZMod N, star (V k) = V (-k) := fun k => by
    dsimp only [V]
    have hiff1 : (k = 0 ∨ k = 1 ∨ k = -1) ↔ (-k = 0 ∨ -k = 1 ∨ -k = -1) := by
      constructor
      · rintro (rfl | rfl | rfl) <;> simp
      · rintro (h | h | h) <;> (rw [← neg_neg k, h]; simp)
    have hiff2 : (k = 2 ∨ k = -2) ↔ (-k = 2 ∨ -k = -2) := by
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (h | h) <;> (rw [← neg_neg k, h]; simp)
    by_cases h1 : k = 0 ∨ k = 1 ∨ k = -1
    · simp only [h1, hiff1.mp h1, ↓reduceIte, star_one]
    · simp only [h1, mt hiff1.mpr h1, ↓reduceIte]
      by_cases h2 : k = 2 ∨ k = -2
      · simp only [h2, hiff2.mp h2, ↓reduceIte, star_neg, star_one]
      · simp only [h2, mt hiff2.mpr h2, ↓reduceIte, star_zero]
  let u : ZMod N → ℝ := fun n => (idft U n).re
  let v : ZMod N → ℝ := fun n => (idft V n).re
  have hu_eq : (fun n => (u n : ℂ)) = idft U := funext fun n => by
    have h := hsym_real U hU_sym n
    rw [Complex.star_def, Complex.conj_eq_iff_im] at h
    exact Complex.ext rfl (by simp [h])
  have hv_eq : (fun n => (v n : ℂ)) = idft V := funext fun n => by
    have h := hsym_real V hV_sym n
    rw [Complex.star_def, Complex.conj_eq_iff_im] at h
    exact Complex.ext rfl (by simp [h])
  refine ⟨u, v, ?_, ?_⟩
  · rw [hu_eq, hv_eq]
    funext k
    unfold powerSpec
    rw [(dft_inversion U).2, (dft_inversion V).2]
    dsimp only [U, V]
    by_cases h1 : k = 0 ∨ k = 1 ∨ k = -1
    · have h1' : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by tauto
      simp [h1, h1']
    · by_cases h2 : k = 2 ∨ k = -2
      · simp [h1, h2]
      · simp [h1, h2]
  · rw [hu_eq, hv_eq]
    rintro ⟨θ, s, h | h⟩
    · have hd' : ∀ k, V k = Complex.exp (Complex.I * (θ : ℂ)) * dftRoot N (k * s) * U k :=
        fun k => by
          have hk := congrFun (congrArg dft h) k
          rw [(dft_inversion V).2, dft_phaseMod, dft_cyclicShift, (dft_inversion U).2] at hk
          rwa [← mul_assoc] at hk
      have hθ : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        have h0 := hd' 0; simp [U, V, dftRoot_zero] at h0; exact h0.symm
      have hs : s = 0 := by
        have h1 := hd' 1; simp [U, V, hθ] at h1
        exact (dftRoot_eq_one_iff N s).mp h1.symm
      have h2 := hd' 2
      simp [U, V, h20, h21, h2n1, hθ, hs, dftRoot_zero] at h2
      norm_num at h2
    · have hd' : ∀ k,
          V k = Complex.exp (Complex.I * (θ : ℂ)) * star (dftRoot N (k * s)) * star (U k) :=
        fun k => by
          have hk := congrFun (congrArg dft h) k
          rw [(dft_inversion V).2, dft_phaseMod, dft_reflectConj, dft_cyclicShift,
            (dft_inversion U).2, star_mul, mul_comm (star (U k))] at hk
          rwa [← mul_assoc] at hk
      have hθ : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        have h0 := hd' 0; simp [U, V, dftRoot_zero] at h0; exact h0.symm
      have hs : s = 0 := by
        have h1 := hd' 1; simp [U, V, hθ, dftRoot_star] at h1
        exact neg_eq_zero.mp ((dftRoot_eq_one_iff N (-s)).mp h1.symm)
      have h2 := hd' 2
      simp [U, V, h20, h21, h2n1, hθ, hs, dftRoot_zero] at h2
      norm_num at h2

end NonUniquenessObstructions

/-! ## Section 3: Bispectrum Global Orbit Uniqueness & Explicit Lipschitz Stability -/

section BispectrumRecovery

/-- **Exact Cyclic Shift Invariance of the Bispectrum:**
`bispectrum (cyclicShift s x) = bispectrum x` for every shift `s : ZMod N`. -/
theorem bispectrum_cyclicShift {N : ℕ} [NeZero N] (s : ZMod N) (x : ZMod N → ℂ) :
    bispectrum (cyclicShift s x) = bispectrum x := by
  funext k₁ k₂
  unfold bispectrum
  rw [dft_cyclicShift, dft_cyclicShift, dft_cyclicShift, star_mul,
    mul_comm (star (dft x (k₁ + k₂))), dftRoot_star]
  have h1 : dftRoot N (k₁ * s) * dftRoot N (k₂ * s) * dftRoot N (-((k₁ + k₂) * s)) = 1 := by
    rw [← dftRoot_add, ← dftRoot_add]
    have h0 : k₁ * s + k₂ * s + -((k₁ + k₂) * s) = 0 := by ring
    rw [h0, dftRoot_zero]
  calc dftRoot N (k₁ * s) * dft x k₁ * (dftRoot N (k₂ * s) * dft x k₂) *
        (dftRoot N (-((k₁ + k₂) * s)) * star (dft x (k₁ + k₂)))
      = (dftRoot N (k₁ * s) * dftRoot N (k₂ * s) * dftRoot N (-((k₁ + k₂) * s))) *
          (dft x k₁ * dft x k₂ * star (dft x (k₁ + k₂))) := by ring
    _ = dft x k₁ * dft x k₂ * star (dft x (k₁ + k₂)) := by rw [h1, one_mul]

/-- **Exact 2D Fourier Duality of Triple Correlation and Bispectrum:**
`∑_{m₁, m₂} tripleCorr x m₁ m₂ * dftRoot N (k₁ * m₁) * dftRoot N (k₂ * m₂) = bispectrum x k₁ k₂`.
-/
theorem dft2_tripleCorr_eq_bispectrum {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k₁ k₂ : ZMod N) :
    ∑ m₁ : ZMod N, ∑ m₂ : ZMod N,
        tripleCorr x m₁ m₂ * dftRoot N (k₁ * m₁) * dftRoot N (k₂ * m₂) =
      bispectrum x k₁ k₂ := by
  unfold tripleCorr bispectrum dft
  conv_lhs => simp only [Finset.sum_mul]
  have hswap : ∀ m₁ : ZMod N,
      (∑ m₂ : ZMod N, ∑ n : ZMod N,
        x (n + m₁) * x (n + m₂) * star (x n) * dftRoot N (k₁ * m₁) * dftRoot N (k₂ * m₂)) =
      ∑ n : ZMod N, ∑ m₂ : ZMod N,
        x (n + m₁) * x (n + m₂) * star (x n) * dftRoot N (k₁ * m₁) * dftRoot N (k₂ * m₂) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hinner : ∀ n : ZMod N,
      (∑ m₁ : ZMod N, ∑ m₂ : ZMod N,
        x (n + m₁) * x (n + m₂) * star (x n) * dftRoot N (k₁ * m₁) * dftRoot N (k₂ * m₂)) =
      (∑ r₁ : ZMod N, x r₁ * dftRoot N (k₁ * r₁)) *
        (∑ r₂ : ZMod N, x r₂ * dftRoot N (k₂ * r₂)) *
        (star (x n) * star (dftRoot N ((k₁ + k₂) * n))) := fun n => by
    have hfac : ∀ m₁ : ZMod N,
        (∑ m₂ : ZMod N,
          x (n + m₁) * x (n + m₂) * star (x n) * dftRoot N (k₁ * m₁) * dftRoot N (k₂ * m₂)) =
        (x (n + m₁) * dftRoot N (k₁ * m₁) * star (x n)) *
          ∑ m₂ : ZMod N, x (n + m₂) * dftRoot N (k₂ * m₂) := fun m₁ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => by ring
    simp_rw [hfac, ← Finset.sum_mul]
    have hshift : ∀ k : ZMod N,
        (∑ m : ZMod N, x (n + m) * dftRoot N (k * m)) =
          (∑ r : ZMod N, x r * dftRoot N (k * r)) * star (dftRoot N (k * n)) := fun k => by
      rw [Finset.sum_mul]
      rw [← Equiv.sum_comp (Equiv.addLeft n) (fun r => x r * dftRoot N (k * r) *
        star (dftRoot N (k * n)))]
      refine Finset.sum_congr rfl fun m _ => ?_
      change x (n + m) * dftRoot N (k * m) =
        x (n + m) * dftRoot N (k * (n + m)) * star (dftRoot N (k * n))
      rw [dftRoot_star, mul_assoc, ← dftRoot_add]
      congr 2; ring
    rw [hshift k₁, hshift k₂]
    have hstar : star (dftRoot N (k₁ * n)) * star (dftRoot N (k₂ * n)) =
        star (dftRoot N ((k₁ + k₂) * n)) := by
      rw [dftRoot_star, dftRoot_star, dftRoot_star, ← dftRoot_add]
      congr 1; ring
    calc (∑ r₁ : ZMod N, x r₁ * dftRoot N (k₁ * r₁)) * star (dftRoot N (k₁ * n)) * star (x n) *
          ((∑ r₂ : ZMod N, x r₂ * dftRoot N (k₂ * r₂)) * star (dftRoot N (k₂ * n)))
        = (∑ r₁ : ZMod N, x r₁ * dftRoot N (k₁ * r₁)) *
            (∑ r₂ : ZMod N, x r₂ * dftRoot N (k₂ * r₂)) *
            (star (x n) * (star (dftRoot N (k₁ * n)) * star (dftRoot N (k₂ * n)))) := by ring
      _ = _ := by rw [hstar]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← Complex.star_def]

/-- **Sharp Root-of-Unity Stability on `S¹`:**
for EVERY `N ≥ 1` and ANY unit complex number `w` (`‖w‖ = 1`), there exists `s : ZMod N` with
`‖w - dftRoot N s‖ ≤ (π / (2 N)) * ‖w ^ N - 1‖`. -/
theorem unitCircle_pow_close_one_approx_dftRoot {N : ℕ} [NeZero N] {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ s : ZMod N, ‖w - dftRoot N s‖ ≤ (Real.pi / (2 * (N : ℝ))) * ‖w ^ N - 1‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set θ : ℝ := Complex.arg w
  have hw_exp : w = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set m : ℤ := ⌊(N : ℝ) * θ / (2 * Real.pi) + 1 / 2⌋
  set φ : ℝ := (N : ℝ) * θ - 2 * Real.pi * (m : ℝ)
  have hφ_abs : |φ| ≤ Real.pi := by
    have hlo : (m : ℝ) ≤ (N : ℝ) * θ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hhi : (N : ℝ) * θ / (2 * Real.pi) + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : (m : ℝ) * (2 * Real.pi) ≤ (N : ℝ) * θ + Real.pi := by
      have := mul_le_mul_of_nonneg_right hlo h2pi.le
      have hsimp : ((N : ℝ) * θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) =
          (N : ℝ) * θ + Real.pi := by field_simp [Real.pi_ne_zero]
      linarith
    have h2 : (N : ℝ) * θ + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := by
      have := mul_lt_mul_of_pos_right hhi h2pi
      have hsimp : ((N : ℝ) * θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) =
          (N : ℝ) * θ + Real.pi := by field_simp [Real.pi_ne_zero]
      linarith
    exact abs_le.mpr ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩
  -- Norm identity: ‖exp(i t) - 1‖ = 2 * |sin(t / 2)|
  have hexp_sub_norm : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| :=
    fun t => by
      have hfac : Complex.exp ((t : ℂ) * Complex.I) - 1 =
          Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : ((t / 2 : ℝ) : ℂ) * Complex.I + ((t / 2 : ℝ) : ℂ) * Complex.I =
            (t : ℂ) * Complex.I := by push_cast; ring
        have h2 : ((t / 2 : ℝ) : ℂ) * Complex.I + ((-(t / 2) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [h1, h2, Complex.exp_zero]
      have hsin : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.sin (t / 2) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hwN_eq : w ^ N = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [hw_exp, ← Complex.exp_nat_mul]
    have harg : (N : ℂ) * ((θ : ℂ) * Complex.I) =
        (φ : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [φ]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one]
  have hφ_lb : (2 / Real.pi) * |φ| ≤ ‖w ^ N - 1‖ := by
    rw [hwN_eq, hexp_sub_norm]
    have habs2_val : |(2 : ℝ)| = 2 := by norm_num
    have hhalf_le : |φ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, habs2_val]; linarith
    have hsin_lb : (2 / Real.pi) * |φ / 2| ≤ |Real.sin (φ / 2)| := by
      have h1 := Real.mul_le_sin (abs_nonneg (φ / 2)) hhalf_le
      rcases le_total 0 (φ / 2) with hnn | hnp
      · rw [abs_of_nonneg hnn] at h1 ⊢
        exact h1.trans (le_abs_self _)
      · have hneg_nn : 0 ≤ -(φ / 2) := by linarith
        rw [abs_of_nonpos hnp] at h1 ⊢
        have h2 : Real.sin (-(φ / 2)) = -Real.sin (φ / 2) := Real.sin_neg _
        rw [h2] at h1
        exact h1.trans (neg_le_abs _)
    have habs2 : 2 * |φ / 2| = |φ| := by
      rw [abs_div, habs2_val]; ring
    calc 2 / Real.pi * |φ| = 2 * (2 / Real.pi * |φ / 2|) := by rw [← habs2]; ring
      _ ≤ 2 * |Real.sin (φ / 2)| := mul_le_mul_of_nonneg_left hsin_lb (by norm_num)
  -- Pick s = (-m : ZMod N) so dftRoot N s = exp(i * 2π m / N)!
  refine ⟨((-m : ℤ) : ZMod N), ?_⟩
  have hroot : dftRoot N ((-m : ℤ) : ZMod N) =
      Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [dftRoot_of_int_cast N (-m)]
    congr 1; push_cast; ring
  have hdist : ‖w - dftRoot N ((-m : ℤ) : ZMod N)‖ ≤ |φ| / (N : ℝ) := by
    rw [hw_exp, hroot]
    have hfac : Complex.exp ((θ : ℂ) * Complex.I) -
          Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((φ / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      dsimp only [φ]; push_cast
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp [hNne]; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hexp_sub_norm]
    have hs := Real.abs_sin_le_abs (x := (φ / (N : ℝ)) / 2)
    have hsimp : 2 * |φ / (N : ℝ) / 2| = |φ| / (N : ℝ) := by
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      have hNa : |(N : ℝ)| = (N : ℝ) := abs_of_pos hNpos
      rw [abs_div, h2, abs_div, hNa]; ring
    linarith
  have hφ_ub : |φ| ≤ (Real.pi / 2) * ‖w ^ N - 1‖ := by
    have hmul := mul_le_mul_of_nonneg_left hφ_lb (by positivity : 0 ≤ Real.pi / 2)
    have hsimp : Real.pi / 2 * (2 / Real.pi * |φ|) = |φ| := by
      field_simp [Real.pi_ne_zero]
    linarith
  calc ‖w - dftRoot N ((-m : ℤ) : ZMod N)‖
      ≤ |φ| / (N : ℝ) := hdist
    _ ≤ ((Real.pi / 2) * ‖w ^ N - 1‖) / (N : ℝ) := div_le_div_of_nonneg_right hφ_ub hNpos.le
    _ = (Real.pi / (2 * (N : ℝ))) * ‖w ^ N - 1‖ := by ring

/-- **Generic Global Cyclic-Orbit Uniqueness from the Bispectrum (`∀ N ≥ 1`):**
on the Zariski-open generic set `∀ k, dft x k ≠ 0`, two signals `x, y : ZMod N → ℂ` have the same
bispectrum if and only if they lie in the same **exact cyclic-shift orbit** (`y = cyclicShift s x`),
with NO remaining global phase or reflection ambiguity! -/
theorem bispectrum_global_orbit_uniqueness {N : ℕ} [NeZero N] {x y : ZMod N → ℂ}
    (hx_nz : ∀ k : ZMod N, dft x k ≠ 0) :
    bispectrum x = bispectrum y ↔ SameCyclicOrbit x y := by
  constructor
  · intro hB
    have hBeq : ∀ k₁ k₂ : ZMod N, bispectrum y k₁ k₂ = bispectrum x k₁ k₂ :=
      fun k₁ k₂ => (congrFun (congrFun hB k₁) k₂).symm
    -- Step 1: B(0, 0) = ‖x̂[0]‖² x̂[0] forces ŷ[0] = x̂[0]
    have h00 : dft y 0 * ((‖dft y 0‖ ^ 2 : ℝ) : ℂ) = dft x 0 * ((‖dft x 0‖ ^ 2 : ℝ) : ℂ) := by
      have h := hBeq 0 0
      unfold bispectrum at h
      rw [add_zero] at h
      have hconj : ∀ z : ℂ, z * z * star z = z * ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rwa [hconj, hconj] at h
    have hn0 : ‖dft y 0‖ = ‖dft x 0‖ := by
      have hnm := congrArg norm h00
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hnm
      have hy3 : ‖dft y 0‖ ^ 3 = ‖dft y 0‖ * ‖dft y 0‖ ^ 2 := by ring
      have hx3 : ‖dft x 0‖ ^ 3 = ‖dft x 0‖ * ‖dft x 0‖ ^ 2 := by ring
      have hcube : ‖dft y 0‖ ^ 3 = ‖dft x 0‖ ^ 3 := by rw [hy3, hx3, hnm]
      have hfac : (‖dft y 0‖ - ‖dft x 0‖) *
          (‖dft y 0‖ ^ 2 + ‖dft y 0‖ * ‖dft x 0‖ + ‖dft x 0‖ ^ 2) = 0 := by linarith
      have hpos : 0 < ‖dft y 0‖ ^ 2 + ‖dft y 0‖ * ‖dft x 0‖ + ‖dft x 0‖ ^ 2 := by
        have hx0 : 0 < ‖dft x 0‖ := norm_pos_iff.mpr (hx_nz 0)
        nlinarith [sq_nonneg ‖dft y 0‖, norm_nonneg (dft y 0)]
      have hsub0 : ‖dft y 0‖ - ‖dft x 0‖ = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      linarith
    have hy0_eq : dft y 0 = dft x 0 := by
      rw [hn0] at h00
      have hne : ((‖dft x 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (hx_nz 0))
      exact mul_right_cancel₀ hne h00
    -- Step 2: B(k, 0) = ‖x̂[k]‖² x̂[0] forces ‖ŷ[k]‖ = ‖x̂[k]‖ and ŷ[k] ≠ 0 for all k
    have hnk : ∀ k : ZMod N, ‖dft y k‖ = ‖dft x k‖ := fun k => by
      have hk0 := hBeq k 0
      unfold bispectrum at hk0
      rw [add_zero] at hk0
      have hconj : ∀ z w : ℂ, z * w * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) * w := fun z w => by
        have : z * w * star z = (z * star z) * w := by ring
        rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hconj, hconj, hy0_eq] at hk0
      have hsqC := mul_right_cancel₀ (hx_nz 0) hk0
      have hsqR : ‖dft y k‖ ^ 2 = ‖dft x k‖ ^ 2 := Complex.ofReal_injective hsqC
      nlinarith [norm_nonneg (dft y k), norm_nonneg (dft x k)]
    have hy_nz : ∀ k : ZMod N, dft y k ≠ 0 := fun k => by
      intro h0
      have := hnk k
      rw [h0, norm_zero] at this
      exact hx_nz k (norm_eq_zero.mp this.symm)
    -- Step 3: Unit ratio u(k) = ŷ[k] / x̂[k] is a group homomorphism (ZMod N, +) → S¹!
    let u : ZMod N → ℂ := fun k => dft y k / dft x k
    have hu_norm : ∀ k : ZMod N, ‖u k‖ = 1 := fun k => by
      dsimp only [u]; rw [norm_div, hnk k, div_self (norm_ne_zero_iff.mpr (hx_nz k))]
    have hu_zero : u 0 = 1 := by dsimp only [u]; rw [hy0_eq, div_self (hx_nz 0)]
    have hu_add : ∀ k₁ k₂ : ZMod N, u (k₁ + k₂) = u k₁ * u k₂ := fun k₁ k₂ => by
      have h := hBeq k₁ k₂
      unfold bispectrum at h
      have h1 : dft y k₁ = u k₁ * dft x k₁ := (div_mul_cancel₀ _ (hx_nz k₁)).symm
      have h2 : dft y k₂ = u k₂ * dft x k₂ := (div_mul_cancel₀ _ (hx_nz k₂)).symm
      have h3 : dft y (k₁ + k₂) = u (k₁ + k₂) * dft x (k₁ + k₂) :=
        (div_mul_cancel₀ _ (hx_nz (k₁ + k₂))).symm
      rw [h1, h2, h3, star_mul] at h
      have hprod_ne : dft x k₁ * dft x k₂ * star (dft x (k₁ + k₂)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hx_nz k₁) (hx_nz k₂)) (star_ne_zero.mpr (hx_nz (k₁ + k₂)))
      have hu_prod : u k₁ * u k₂ * star (u (k₁ + k₂)) = 1 := by
        apply mul_right_cancel₀ hprod_ne
        linear_combination h
      have hstar_mul : u (k₁ + k₂) * star (u (k₁ + k₂)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        simp
      have hstar_ne : star (u (k₁ + k₂)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hstar_mul; exact zero_ne_one hstar_mul
      exact mul_right_cancel₀ hstar_ne (hstar_mul.trans hu_prod.symm)
    have hu_nat : ∀ n : ℕ, u (n : ZMod N) = (u 1) ^ n := fun n => by
      induction n with
      | zero => simpa using hu_zero
      | succ n ih => rw [Nat.cast_succ, hu_add, ih, pow_succ]
    have hu1_pow : (u 1) ^ N = 1 := by
      rw [← hu_nat N, ZMod.natCast_self, hu_zero]
    -- Step 4: Since (u 1)^N = 1, u 1 = dftRoot N s for some s : ZMod N!
    obtain ⟨s, hs⟩ := unitCircle_pow_close_one_approx_dftRoot (N := N) (hu_norm 1)
    rw [hu1_pow, sub_self, norm_zero, mul_zero] at hs
    have hu1_eq : u 1 = dftRoot N s :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hs (norm_nonneg _)))
    refine ⟨s, ?_⟩
    have hdft_eq : dft y = dft (cyclicShift s x) := funext fun k => by
      rw [dft_cyclicShift]
      have huk : u k = dftRoot N (k * s) := by
        have hkval : (k.val : ZMod N) = k := ZMod.natCast_zmod_val k
        rw [← hkval, hu_nat k.val, hu1_eq, dftRoot_pow_nat, hkval]
      have hmul := div_mul_cancel₀ (dft y k) (hx_nz k)
      change u k * dft x k = dft y k at hmul
      rw [← hmul, huk]
    calc y = idft (dft y) := (dft_inversion y).1.symm
      _ = idft (dft (cyclicShift s x)) := by rw [hdft_eq]
      _ = cyclicShift s x := (dft_inversion (cyclicShift s x)).1
  · rintro ⟨s, rfl⟩
    exact (bispectrum_cyclicShift s x).symm

/-- Explicit elementary Lipschitz stability constant for cyclic-orbit recovery from noisy
bispectrum measurements on `ZMod N`:
`bispectrumStabilityConst N m M = 2 (m² + 2 M²) / m⁴ + M ((2 + π) N + 4) / m³`. -/
noncomputable def bispectrumStabilityConst (N : ℕ) (m M : ℝ) : ℝ :=
  2 * (m ^ 2 + 2 * M ^ 2) / m ^ 4 + M * ((2 + Real.pi) * (N : ℝ) + 4) / m ^ 3

/-- **Explicit Quantitative Lipschitz Stability of Bispectrum Phase Retrieval (`∀ N ≥ 1`):**
for ANY `N ≥ 1`, spectral bounds `0 < m ≤ ‖dft x k‖ ≤ M`, and ANY signal `y : ZMod N → ℂ`
whose bispectrum agrees with `x` within `ε` (`‖bispectrum y k₁ k₂ - bispectrum x k₁ k₂‖ ≤ ε`
for all `k₁, k₂ : ZMod N`) below the explicit elementary threshold
`ε ≤ m⁵ / (4 (m² + 2 M²))`, there exists an explicit shift `s : ZMod N` such that
`√(signalNormSq (y - cyclicShift s x)) ≤ bispectrumStabilityConst N m M * ε`! -/
theorem bispectrum_quantitative_orbit_stability {N : ℕ} [NeZero N] {m M ε : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (hε : 0 ≤ ε)
    (hε_small : ε ≤ m ^ 5 / (4 * (m ^ 2 + 2 * M ^ 2)))
    {x y : ZMod N → ℂ}
    (hx_bd : ∀ k : ZMod N, m ≤ ‖dft x k‖ ∧ ‖dft x k‖ ≤ M)
    (hB : ∀ k₁ k₂ : ZMod N, ‖bispectrum y k₁ k₂ - bispectrum x k₁ k₂‖ ≤ ε) :
    ∃ s : ZMod N,
      Real.sqrt (signalNormSq (fun n => y n - cyclicShift s x n)) ≤
        bispectrumStabilityConst N m M * ε := by
  have hMpos : 0 < M := lt_of_lt_of_le hm hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx_nz : ∀ k : ZMod N, dft x k ≠ 0 := fun k =>
    norm_ne_zero_iff.mp (lt_of_lt_of_le hm (hx_bd k).1).ne'
  -- Helper: normalizing perturbation bound ‖b/‖b‖ - a/‖a‖‖ ≤ (2 / r) * ‖b - a‖
  have hnorm_unit : ∀ {a b : ℂ} {r : ℝ}, 0 < r → r ≤ ‖a‖ → b ≠ 0 →
      ‖b / (‖b‖ : ℂ) - a / (‖a‖ : ℂ)‖ ≤ (2 / r) * ‖b - a‖ := fun {a b r} hr hra hb => by
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hr hra
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hdecomp : b / (‖b‖ : ℂ) - a / (‖a‖ : ℂ) =
        (b - a) / (‖a‖ : ℂ) + (b / (‖b‖ : ℂ)) * (((‖a‖ - ‖b‖ : ℝ) : ℂ) / (‖a‖ : ℂ)) := by
      have haC : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hbC : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
      push_cast; field_simp [haC, hbC]; ring
    rw [hdecomp]
    calc ‖(b - a) / (‖a‖ : ℂ) + (b / (‖b‖ : ℂ)) * (((‖a‖ - ‖b‖ : ℝ) : ℂ) / (‖a‖ : ℂ))‖
        ≤ ‖(b - a) / (‖a‖ : ℂ)‖ +
            ‖(b / (‖b‖ : ℂ)) * (((‖a‖ - ‖b‖ : ℝ) : ℂ) / (‖a‖ : ℂ))‖ := norm_add_le _ _
      _ = ‖b - a‖ / ‖a‖ + (‖b‖ / ‖b‖) * (|‖a‖ - ‖b‖| / ‖a‖) := by
            rw [norm_div, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le,
              Real.norm_eq_abs]
      _ = ‖b - a‖ / ‖a‖ + |‖a‖ - ‖b‖| / ‖a‖ := by rw [div_self hb_pos.ne', one_mul]
      _ ≤ ‖b - a‖ / ‖a‖ + ‖b - a‖ / ‖a‖ := by
            gcongr
            rw [abs_sub_comm]
            exact abs_norm_sub_norm_le b a
      _ = (2 / ‖a‖) * ‖b - a‖ := by ring
      _ ≤ (2 / r) * ‖b - a‖ := by
            gcongr
  -- Step 1: DC mode ŷ[0] bound: ‖ŷ[0] - x̂[0]‖ ≤ 2 ε / m² and ‖ŷ[0]‖ ≥ m / 2
  have h00_diff : ‖dft y 0 * ((‖dft y 0‖ ^ 2 : ℝ) : ℂ) -
      dft x 0 * ((‖dft x 0‖ ^ 2 : ℝ) : ℂ)‖ ≤ ε := by
    have h := hB 0 0
    unfold bispectrum at h
    rw [add_zero] at h
    have hconj : ∀ z : ℂ, z * z * star z = z * ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rwa [hconj, hconj] at h
  have hy0_diff : ‖dft y 0 - dft x 0‖ ≤ 2 * ε / m ^ 2 := by
    set a := dft x 0
    set b := dft y 0
    have ha_ge : m ≤ ‖a‖ := (hx_bd 0).1
    have hcube : |‖b‖ ^ 3 - ‖a‖ ^ 3| ≤ ε := by
      have h1 := abs_norm_sub_norm_le (b * ((‖b‖ ^ 2 : ℝ) : ℂ)) (a * ((‖a‖ ^ 2 : ℝ) : ℂ))
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
      have hb3 : ‖b‖ * ‖b‖ ^ 2 = ‖b‖ ^ 3 := by ring
      have ha3 : ‖a‖ * ‖a‖ ^ 2 = ‖a‖ ^ 3 := by ring
      rw [hb3, ha3] at h1
      exact h1.trans h00_diff
    have hmid : ‖b‖ * |‖b‖ ^ 2 - ‖a‖ ^ 2| ≤ |‖b‖ ^ 3 - ‖a‖ ^ 3| := by
      have h2 : |‖b‖ ^ 2 - ‖a‖ ^ 2| = |‖b‖ - ‖a‖| * (‖b‖ + ‖a‖) := by
        rw [show ‖b‖ ^ 2 - ‖a‖ ^ 2 = (‖b‖ - ‖a‖) * (‖b‖ + ‖a‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg b) (norm_nonneg a))]
      have h3 : |‖b‖ ^ 3 - ‖a‖ ^ 3| = |‖b‖ - ‖a‖| * (‖b‖ ^ 2 + ‖b‖ * ‖a‖ + ‖a‖ ^ 2) := by
        have hq_nn : 0 ≤ ‖b‖ ^ 2 + ‖b‖ * ‖a‖ + ‖a‖ ^ 2 := by
          nlinarith [norm_nonneg a, norm_nonneg b]
        rw [show ‖b‖ ^ 3 - ‖a‖ ^ 3 = (‖b‖ - ‖a‖) * (‖b‖ ^ 2 + ‖b‖ * ‖a‖ + ‖a‖ ^ 2) by ring,
          abs_mul, abs_of_nonneg hq_nn]
      rw [h2, h3]
      have hle : ‖b‖ * (‖b‖ + ‖a‖) ≤ ‖b‖ ^ 2 + ‖b‖ * ‖a‖ + ‖a‖ ^ 2 := by
        nlinarith [sq_nonneg ‖a‖]
      calc ‖b‖ * (|‖b‖ - ‖a‖| * (‖b‖ + ‖a‖))
          = |‖b‖ - ‖a‖| * (‖b‖ * (‖b‖ + ‖a‖)) := by ring
        _ ≤ |‖b‖ - ‖a‖| * (‖b‖ ^ 2 + ‖b‖ * ‖a‖ + ‖a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * (b - a) =
        (b * ((‖b‖ ^ 2 : ℝ) : ℂ) - a * ((‖a‖ ^ 2 : ℝ) : ℂ)) -
        b * (((‖b‖ ^ 2 - ‖a‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    have hba : ‖a‖ ^ 2 * ‖b - a‖ ≤ 2 * ε := by
      have h1 : ‖a‖ ^ 2 * ‖b - a‖ = ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (b - a)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [h1, hid]
      calc ‖(b * ((‖b‖ ^ 2 : ℝ) : ℂ) - a * ((‖a‖ ^ 2 : ℝ) : ℂ)) -
              b * (((‖b‖ ^ 2 - ‖a‖ ^ 2 : ℝ) : ℂ))‖
          ≤ ‖b * ((‖b‖ ^ 2 : ℝ) : ℂ) - a * ((‖a‖ ^ 2 : ℝ) : ℂ)‖ +
              ‖b * (((‖b‖ ^ 2 - ‖a‖ ^ 2 : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = ‖b * ((‖b‖ ^ 2 : ℝ) : ℂ) - a * ((‖a‖ ^ 2 : ℝ) : ℂ)‖ +
              ‖b‖ * |‖b‖ ^ 2 - ‖a‖ ^ 2| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ε + ε := add_le_add h00_diff (hmid.trans hcube)
        _ = 2 * ε := by ring
    have hm2 : m ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hm.le ha_ge 2
    have hmul : m ^ 2 * ‖b - a‖ ≤ 2 * ε :=
      (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)).trans hba
    exact (le_div_iff₀' (by positivity : 0 < m ^ 2)).mpr hmul
  have hy0_ge : m / 2 ≤ ‖dft y 0‖ := by
    have hε_m : 2 * ε / m ^ 2 ≤ m / 2 := by
      have h1 : ε ≤ m ^ 3 / 4 := by
        refine hε_small.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg M, pow_pos hm 3]
      rw [div_le_iff₀ (by positivity : 0 < m ^ 2)]
      linarith
    have htri := abs_norm_sub_norm_le (dft x 0) (dft y 0)
    have hle : ‖dft x 0‖ - ‖dft y 0‖ ≤ 2 * ε / m ^ 2 := by
      calc ‖dft x 0‖ - ‖dft y 0‖ ≤ |‖dft x 0‖ - ‖dft y 0‖| := le_abs_self _
        _ ≤ ‖dft x 0 - dft y 0‖ := htri
        _ = ‖dft y 0 - dft x 0‖ := norm_sub_rev _ _
        _ ≤ 2 * ε / m ^ 2 := hy0_diff
    linarith [(hx_bd 0).1]
  -- Step 2: Amplitude bound |‖ŷ[k]‖ - ‖x̂[k]‖| ≤ A * ε and ‖ŷ[k]‖ ≥ m / 2 for ALL k!
  set A : ℝ := 2 * (m ^ 2 + 2 * M ^ 2) / m ^ 4
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hamp_diff : ∀ k : ZMod N, |‖dft y k‖ - ‖dft x k‖| ≤ A * ε := fun k => by
    have hk0 := hB k 0
    unfold bispectrum at hk0
    rw [add_zero] at hk0
    have hconj : ∀ z w : ℂ, z * w * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) * w := fun z w => by
      have : z * w * star z = (z * star z) * w := by ring
      rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj, hconj] at hk0
    have hid : (((‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2 : ℝ) : ℂ)) * dft y 0 =
        (((‖dft y k‖ ^ 2 : ℝ) : ℂ) * dft y 0 - ((‖dft x k‖ ^ 2 : ℝ) : ℂ) * dft x 0) -
        ((‖dft x k‖ ^ 2 : ℝ) : ℂ) * (dft y 0 - dft x 0) := by push_cast; ring
    have hsq_bd : |‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2| * (m / 2) ≤ (1 + 2 * M ^ 2 / m ^ 2) * ε := by
      calc |‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2| * (m / 2)
          ≤ |‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2| * ‖dft y 0‖ :=
            mul_le_mul_of_nonneg_left hy0_ge (abs_nonneg _)
        _ = ‖(((‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2 : ℝ) : ℂ)) * dft y 0‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖((‖dft y k‖ ^ 2 : ℝ) : ℂ) * dft y 0 - ((‖dft x k‖ ^ 2 : ℝ) : ℂ) * dft x 0‖ +
              ‖((‖dft x k‖ ^ 2 : ℝ) : ℂ) * (dft y 0 - dft x 0)‖ := by
            rw [hid]; exact norm_sub_le _ _
        _ ≤ ε + M ^ 2 * (2 * ε / m ^ 2) := by
            refine add_le_add hk0 ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx_bd k).2 2) hy0_diff
              (norm_nonneg _) (sq_nonneg M)
        _ = (1 + 2 * M ^ 2 / m ^ 2) * ε := by ring
    have hfac : |‖dft y k‖ - ‖dft x k‖| * m ≤ |‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2| := by
      have h1 : |‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2| =
          |‖dft y k‖ - ‖dft x k‖| * (‖dft y k‖ + ‖dft x k‖) := by
        rw [show ‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2 = (‖dft y k‖ - ‖dft x k‖) * (‖dft y k‖ + ‖dft x k‖)
          by ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (dft y k), (hx_bd k).1])
        (abs_nonneg _)
    have hprod : |‖dft y k‖ - ‖dft x k‖| * (m ^ 2 / 2) ≤ (1 + 2 * M ^ 2 / m ^ 2) * ε := by
      calc |‖dft y k‖ - ‖dft x k‖| * (m ^ 2 / 2)
          = (|‖dft y k‖ - ‖dft x k‖| * m) * (m / 2) := by ring
        _ ≤ |‖dft y k‖ ^ 2 - ‖dft x k‖ ^ 2| * (m / 2) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ ≤ (1 + 2 * M ^ 2 / m ^ 2) * ε := hsq_bd
    have hA_eq : (1 + 2 * M ^ 2 / m ^ 2) * ε / (m ^ 2 / 2) = A * ε := by
      dsimp only [A]; field_simp [hm.ne']
    rw [← hA_eq]
    exact (le_div_iff₀ (by positivity : 0 < m ^ 2 / 2)).mpr hprod
  have hy_ge : ∀ k : ZMod N, m / 2 ≤ ‖dft y k‖ := fun k => by
    have hAε : A * ε ≤ m / 2 := by
      dsimp only [A]
      have h1 := mul_le_mul_of_nonneg_left hε_small
        (by positivity : 0 ≤ 2 * (m ^ 2 + 2 * M ^ 2) / m ^ 4)
      have hsimp : 2 * (m ^ 2 + 2 * M ^ 2) / m ^ 4 * (m ^ 5 / (4 * (m ^ 2 + 2 * M ^ 2))) =
          m / 2 := by
        have hpos : m ^ 2 + 2 * M ^ 2 ≠ 0 := by positivity
        field_simp [hm.ne', hpos]; ring
      linarith
    have hle := (abs_le.mp (hamp_diff k)).1
    linarith [(hx_bd k).1]
  have hy_nz : ∀ k : ZMod N, dft y k ≠ 0 := fun k =>
    norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hy_ge k)).ne'
  -- Step 3: Normalized phasors u_x, u_y and cocycle ratio w k = u_y k / u_x k!
  let ux : ZMod N → ℂ := fun k => dft x k / (‖dft x k‖ : ℂ)
  let uy : ZMod N → ℂ := fun k => dft y k / (‖dft y k‖ : ℂ)
  let w : ZMod N → ℂ := fun k => uy k / ux k
  have hux_n : ∀ k, ‖ux k‖ = 1 := fun k => by
    dsimp only [ux]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hx_nz k))]
  have huy_n : ∀ k, ‖uy k‖ = 1 := fun k => by
    dsimp only [uy]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hy_nz k))]
  have hw_n : ∀ k, ‖w k‖ = 1 := fun k => by dsimp only [w]; rw [norm_div, huy_n, hux_n, div_one]
  have hw0_diff : ‖w 0 - 1‖ ≤ (4 / m ^ 3) * ε := by
    have h1 : ‖w 0 - 1‖ = ‖uy 0 - ux 0‖ := by
      have hne : ux 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hux_n]; exact one_ne_zero)
      have heq : w 0 - 1 = (uy 0 - ux 0) / ux 0 := by dsimp only [w]; field_simp [hne]
      rw [heq, norm_div, hux_n, div_one]
    rw [h1]
    calc ‖uy 0 - ux 0‖ ≤ (2 / m) * ‖dft y 0 - dft x 0‖ := hnorm_unit hm (hx_bd 0).1 (hy_nz 0)
      _ ≤ (2 / m) * (2 * ε / m ^ 2) := mul_le_mul_of_nonneg_left hy0_diff (by positivity)
      _ = (4 / m ^ 3) * ε := by ring
  -- Cocycle defect: ‖w (k + 1) - w k * w 1‖ ≤ (2 / m³) * ε!
  have hcocycle : ∀ k : ZMod N, ‖w (k + 1) - w k * w 1‖ ≤ (2 / m ^ 3) * ε := fun k => by
    have hBx_ge : m ^ 3 ≤ ‖bispectrum x k 1‖ := by
      unfold bispectrum
      rw [norm_mul, norm_mul, norm_star]
      have h1 := mul_le_mul (hx_bd k).1 (hx_bd 1).1 hm.le (norm_nonneg _)
      have h2 := mul_le_mul h1 (hx_bd (k + 1)).1 hm.le (by positivity)
      linarith [show m * m * m = m ^ 3 by ring]
    have hBy_nz : bispectrum y k 1 ≠ 0 := by
      unfold bispectrum
      exact mul_ne_zero (mul_ne_zero (hy_nz k) (hy_nz 1)) (star_ne_zero.mpr (hy_nz (k + 1)))
    have hnorm_B : ∀ (z : ZMod N → ℂ),
        bispectrum z k 1 / (‖bispectrum z k 1‖ : ℂ) =
          (dft z k / (‖dft z k‖ : ℂ)) * (dft z 1 / (‖dft z 1‖ : ℂ)) *
            star (dft z (k + 1) / (‖dft z (k + 1)‖ : ℂ)) :=
      fun z => by
        unfold bispectrum
        rw [norm_mul, norm_mul, norm_star, Complex.star_def, map_div₀, Complex.conj_ofReal,
          ← Complex.star_def]
        push_cast; ring
    have hbd := hnorm_unit (by positivity : 0 < m ^ 3) hBx_ge hBy_nz
    rw [hnorm_B y, hnorm_B x] at hbd
    have heq_norm : ‖w (k + 1) - w k * w 1‖ =
        ‖uy k * uy 1 * star (uy (k + 1)) - ux k * ux 1 * star (ux (k + 1))‖ := by
      have hux_ne : ∀ j, ux j ≠ 0 := fun j =>
        norm_ne_zero_iff.mp (by rw [hux_n]; exact one_ne_zero)
      have huy_ne : ∀ j, uy j ≠ 0 := fun j =>
        norm_ne_zero_iff.mp (by rw [huy_n]; exact one_ne_zero)
      have hstar_inv : ∀ j, star (uy j) * uy j = 1 ∧ star (ux j) * ux j = 1 := fun j => by
        constructor
        · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, huy_n]
          simp
        · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hux_n]
          simp
      have hmul : (ux k * ux 1 * star (uy (k + 1))) * (w (k + 1) - w k * w 1) =
          -(uy k * uy 1 * star (uy (k + 1)) - ux k * ux 1 * star (ux (k + 1))) := by
        dsimp only [w]
        have h1 : star (uy (k + 1)) * uy (k + 1) = 1 := (hstar_inv (k + 1)).1
        have h2 : star (ux (k + 1)) * ux (k + 1) = 1 := (hstar_inv (k + 1)).2
        have h1' : star (uy (k + 1)) * (uy (k + 1) / ux (k + 1)) = star (ux (k + 1)) := by
          field_simp [hux_ne (k + 1)]
          calc star (uy (k + 1)) * uy (k + 1) = 1 := h1
            _ = star (ux (k + 1)) * ux (k + 1) := h2.symm
            _ = ux (k + 1) * star (ux (k + 1)) := mul_comm _ _
        calc (ux k * ux 1 * star (uy (k + 1))) * (uy (k + 1) / ux (k + 1) -
                uy k / ux k * (uy 1 / ux 1))
            = (ux k * ux 1) * (star (uy (k + 1)) * (uy (k + 1) / ux (k + 1))) -
                (ux k * (uy k / ux k)) * (ux 1 * (uy 1 / ux 1)) * star (uy (k + 1)) := by ring
          _ = ux k * ux 1 * star (ux (k + 1)) - uy k * uy 1 * star (uy (k + 1)) := by
              rw [h1', mul_div_cancel₀ _ (hux_ne k), mul_div_cancel₀ _ (hux_ne 1)]
          _ = -(uy k * uy 1 * star (uy (k + 1)) - ux k * ux 1 * star (ux (k + 1))) := by ring
      have hn_fac : ‖ux k * ux 1 * star (uy (k + 1))‖ = 1 := by
        rw [norm_mul, norm_mul, norm_star, hux_n, hux_n, huy_n, one_mul, one_mul]
      calc ‖w (k + 1) - w k * w 1‖
          = ‖ux k * ux 1 * star (uy (k + 1))‖ * ‖w (k + 1) - w k * w 1‖ := by rw [hn_fac, one_mul]
        _ = ‖(ux k * ux 1 * star (uy (k + 1))) * (w (k + 1) - w k * w 1)‖ := (norm_mul _ _).symm
        _ = ‖uy k * uy 1 * star (uy (k + 1)) - ux k * ux 1 * star (ux (k + 1))‖ := by
            rw [hmul, norm_neg]
    rw [heq_norm]
    exact hbd.trans (mul_le_mul_of_nonneg_left (hB k 1) (by positivity))
  -- Step 4: Telescoping induction on n : ℕ
  have htele : ∀ n : ℕ, ‖w (n : ZMod N) - w 0 * (w 1) ^ n‖ ≤ (n : ℝ) * ((2 / m ^ 3) * ε) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdecomp : w ((n + 1 : ℕ) : ZMod N) - w 0 * (w 1) ^ (n + 1) =
          (w ((n : ZMod N) + 1) - w (n : ZMod N) * w 1) +
          (w (n : ZMod N) - w 0 * (w 1) ^ n) * w 1 := by
        push_cast; ring
      rw [hdecomp]
      calc ‖(w ((n : ZMod N) + 1) - w (n : ZMod N) * w 1) +
              (w (n : ZMod N) - w 0 * (w 1) ^ n) * w 1‖
          ≤ ‖w ((n : ZMod N) + 1) - w (n : ZMod N) * w 1‖ +
              ‖(w (n : ZMod N) - w 0 * (w 1) ^ n) * w 1‖ := norm_add_le _ _
        _ = ‖w ((n : ZMod N) + 1) - w (n : ZMod N) * w 1‖ +
              ‖w (n : ZMod N) - w 0 * (w 1) ^ n‖ := by rw [norm_mul, hw_n 1, mul_one]
        _ ≤ (2 / m ^ 3) * ε + (n : ℝ) * ((2 / m ^ 3) * ε) := add_le_add (hcocycle _) ih
        _ = ((n + 1 : ℕ) : ℝ) * ((2 / m ^ 3) * ε) := by push_cast; ring
  have hw1N : ‖(w 1) ^ N - 1‖ ≤ (N : ℝ) * ((2 / m ^ 3) * ε) := by
    have hN := htele N
    rw [ZMod.natCast_self] at hN
    have heq : ‖(w 1) ^ N - 1‖ = ‖w 0 - w 0 * (w 1) ^ N‖ := by
      calc ‖(w 1) ^ N - 1‖ = ‖w 0‖ * ‖(w 1) ^ N - 1‖ := by rw [hw_n 0, one_mul]
        _ = ‖w 0 * ((w 1) ^ N - 1)‖ := (norm_mul _ _).symm
        _ = ‖-(w 0 - w 0 * (w 1) ^ N)‖ := by congr 1; ring
        _ = ‖w 0 - w 0 * (w 1) ^ N‖ := norm_neg _
    rw [heq]; exact hN
  -- Step 5: Snap w 1 to exact N-th root dftRoot N s!
  obtain ⟨s, hs⟩ := unitCircle_pow_close_one_approx_dftRoot (N := N) (hw_n 1)
  have hs_bd : ‖w 1 - dftRoot N s‖ ≤ (Real.pi / m ^ 3) * ε := by
    calc ‖w 1 - dftRoot N s‖
        ≤ (Real.pi / (2 * (N : ℝ))) * ‖(w 1) ^ N - 1‖ := hs
      _ ≤ (Real.pi / (2 * (N : ℝ))) * ((N : ℝ) * ((2 / m ^ 3) * ε)) :=
          mul_le_mul_of_nonneg_left hw1N (by positivity)
      _ = (Real.pi / m ^ 3) * ε := by field_simp [hNpos.ne']
  have hpow_diff : ∀ n : ℕ, ‖(w 1) ^ n - (dftRoot N s) ^ n‖ ≤
      (n : ℝ) * ((Real.pi / m ^ 3) * ε) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hdecomp : (w 1) ^ (n + 1) - (dftRoot N s) ^ (n + 1) =
          (w 1 - dftRoot N s) * (w 1) ^ n + dftRoot N s * ((w 1) ^ n - (dftRoot N s) ^ n) := by
        ring
      rw [hdecomp]
      calc ‖(w 1 - dftRoot N s) * (w 1) ^ n + dftRoot N s * ((w 1) ^ n - (dftRoot N s) ^ n)‖
          ≤ ‖(w 1 - dftRoot N s) * (w 1) ^ n‖ +
              ‖dftRoot N s * ((w 1) ^ n - (dftRoot N s) ^ n)‖ := norm_add_le _ _
        _ = ‖w 1 - dftRoot N s‖ + ‖(w 1) ^ n - (dftRoot N s) ^ n‖ := by
            rw [norm_mul, norm_pow, hw_n 1, one_pow, mul_one, norm_mul, norm_dftRoot, one_mul]
        _ ≤ (Real.pi / m ^ 3) * ε + (n : ℝ) * ((Real.pi / m ^ 3) * ε) := add_le_add hs_bd ih
        _ = ((n + 1 : ℕ) : ℝ) * ((Real.pi / m ^ 3) * ε) := by push_cast; ring
  -- Step 6: Per-frequency DFT error and Parseval!
  have hfreq_err : ∀ k : ZMod N,
      ‖dft y k - dft (cyclicShift s x) k‖ ≤ bispectrumStabilityConst N m M * ε := fun k => by
    rw [dft_cyclicShift]
    have hwk : ‖w k - dftRoot N (k * s)‖ ≤ (((2 + Real.pi) * (N : ℝ) + 4) / m ^ 3) * ε := by
      have hkval : (k.val : ZMod N) = k := ZMod.natCast_zmod_val k
      have hklt : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (ZMod.val_lt k).le
      have hdecomp : w k - dftRoot N (k * s) =
          (w (k.val : ZMod N) - w 0 * (w 1) ^ k.val) +
          (w 0 - 1) * (w 1) ^ k.val +
          ((w 1) ^ k.val - (dftRoot N s) ^ k.val) := by
        rw [hkval, dftRoot_pow_nat, hkval]; ring
      rw [hdecomp]
      calc ‖(w (k.val : ZMod N) - w 0 * (w 1) ^ k.val) + (w 0 - 1) * (w 1) ^ k.val +
              ((w 1) ^ k.val - (dftRoot N s) ^ k.val)‖
          ≤ ‖(w (k.val : ZMod N) - w 0 * (w 1) ^ k.val) + (w 0 - 1) * (w 1) ^ k.val‖ +
              ‖(w 1) ^ k.val - (dftRoot N s) ^ k.val‖ := norm_add_le _ _
        _ ≤ (‖w (k.val : ZMod N) - w 0 * (w 1) ^ k.val‖ + ‖(w 0 - 1) * (w 1) ^ k.val‖) +
              ‖(w 1) ^ k.val - (dftRoot N s) ^ k.val‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖w (k.val : ZMod N) - w 0 * (w 1) ^ k.val‖ + ‖w 0 - 1‖ +
              ‖(w 1) ^ k.val - (dftRoot N s) ^ k.val‖ := by
            rw [norm_mul, norm_pow, hw_n 1, one_pow, mul_one]
        _ ≤ (k.val : ℝ) * ((2 / m ^ 3) * ε) + (4 / m ^ 3) * ε +
              (k.val : ℝ) * ((Real.pi / m ^ 3) * ε) :=
            add_le_add (add_le_add (htele k.val) hw0_diff) (hpow_diff k.val)
        _ = ((2 + Real.pi) * (k.val : ℝ) + 4) / m ^ 3 * ε := by ring
        _ ≤ (((2 + Real.pi) * (N : ℝ) + 4) / m ^ 3) * ε := by
            gcongr
    have hsplit : dft y k - dftRoot N (k * s) * dft x k =
        (((‖dft y k‖ - ‖dft x k‖ : ℝ) : ℂ)) * uy k +
        ((‖dft x k‖ : ℂ) * ux k) * (w k - dftRoot N (k * s)) := by
      have hx_rec : ((‖dft x k‖ : ℂ)) * ux k = dft x k := by
        dsimp only [ux]
        have hne : (‖dft x k‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hx_nz k))
        exact mul_div_cancel₀ _ hne
      have hy_rec : ((‖dft y k‖ : ℂ)) * uy k = dft y k := by
        dsimp only [uy]
        have hne : (‖dft y k‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hy_nz k))
        exact mul_div_cancel₀ _ hne
      have hux_ne : ux k ≠ 0 := norm_ne_zero_iff.mp (by rw [hux_n]; exact one_ne_zero)
      have hwx : ux k * w k = uy k := mul_div_cancel₀ _ hux_ne
      push_cast
      calc dft y k - dftRoot N (k * s) * dft x k
          = (‖dft y k‖ : ℂ) * uy k - dftRoot N (k * s) * ((‖dft x k‖ : ℂ) * ux k) := by
            rw [hx_rec, hy_rec]
        _ = ((‖dft y k‖ : ℂ) - (‖dft x k‖ : ℂ)) * uy k +
              ((‖dft x k‖ : ℂ) * ux k) * (w k - dftRoot N (k * s)) := by
            linear_combination -(‖dft x k‖ : ℂ) * hwx
    rw [hsplit]
    calc ‖(((‖dft y k‖ - ‖dft x k‖ : ℝ) : ℂ)) * uy k +
            ((‖dft x k‖ : ℂ) * ux k) * (w k - dftRoot N (k * s))‖
        ≤ ‖(((‖dft y k‖ - ‖dft x k‖ : ℝ) : ℂ)) * uy k‖ +
            ‖((‖dft x k‖ : ℂ) * ux k) * (w k - dftRoot N (k * s))‖ := norm_add_le _ _
      _ = |‖dft y k‖ - ‖dft x k‖| + ‖dft x k‖ * ‖w k - dftRoot N (k * s)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, huy_n, mul_one,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            hux_n, mul_one]
      _ ≤ A * ε + M * ((((2 + Real.pi) * (N : ℝ) + 4) / m ^ 3) * ε) :=
          add_le_add (hamp_diff k)
            (mul_le_mul (hx_bd k).2 hwk (norm_nonneg _) hMpos.le)
      _ = bispectrumStabilityConst N m M * ε := by
          unfold bispectrumStabilityConst; dsimp only [A]; ring
  refine ⟨s, ?_⟩
  have hdft_sub : ∀ k : ZMod N,
      dft (fun n => y n - cyclicShift s x n) k = dft y k - dft (cyclicShift s x) k := fun k => by
    unfold dft
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hpars := dft_parseval (fun n => y n - cyclicShift s x n)
  have hsum_le : ∑ k : ZMod N, ‖dft (fun n => y n - cyclicShift s x n) k‖ ^ 2 ≤
      (N : ℝ) * (bispectrumStabilityConst N m M * ε) ^ 2 := by
    calc ∑ k : ZMod N, ‖dft (fun n => y n - cyclicShift s x n) k‖ ^ 2
        ≤ ∑ _k : ZMod N, (bispectrumStabilityConst N m M * ε) ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            rw [hdft_sub k]
            exact pow_le_pow_left₀ (norm_nonneg _) (hfreq_err k) 2
      _ = (N : ℝ) * (bispectrumStabilityConst N m M * ε) ^ 2 := by
          simp
  have hnorm_sq_le : signalNormSq (fun n => y n - cyclicShift s x n) ≤
      (bispectrumStabilityConst N m M * ε) ^ 2 := by
    unfold signalNormSq
    have hmul : (N : ℝ) * ∑ n : ZMod N, ‖y n - cyclicShift s x n‖ ^ 2 ≤
        (N : ℝ) * (bispectrumStabilityConst N m M * ε) ^ 2 := by
      rw [← hpars]; exact hsum_le
    exact le_of_mul_le_mul_left hmul hNpos
  have hC_nn : 0 ≤ bispectrumStabilityConst N m M * ε := by
    unfold bispectrumStabilityConst; positivity
  calc Real.sqrt (signalNormSq (fun n => y n - cyclicShift s x n))
      ≤ Real.sqrt ((bispectrumStabilityConst N m M * ε) ^ 2) := Real.sqrt_le_sqrt hnorm_sq_le
    _ = bispectrumStabilityConst N m M * ε := Real.sqrt_sq hC_nn

end BispectrumRecovery

/-! ## Section 4: Bendory–Edidin Sparse Crystallographic Phase Retrieval from Power Spectrum -/

section SparseCrystallographicRecovery

/-- A subset `S ⊆ ZMod N` is a **Sidon / Golomb-ruler (collision-free difference) set** if every
nonzero difference `a - b` (`a, b ∈ S`, `a ≠ b`) has a unique representation in `S × S`. -/
def IsSidonMod {N : ℕ} (S : Finset (ZMod N)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a - b = c - d → a ≠ b → a = c ∧ b = d

/-- **Single-Term Autocorrelation Isolation on a Sidon Support:**
if `x : ZMod N → ℂ` is supported on a Sidon set `S`, then for every pair of distinct elements
`a, b ∈ S`, `autocorr x (a - b) = x a * star (x b)`. -/
theorem autocorr_eq_of_isSidonMod {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : IsSidonMod S) {x : ZMod N → ℂ} (hsupp : ∀ n : ZMod N, n ∉ S → x n = 0)
    {a b : ZMod N} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    autocorr x (a - b) = x a * star (x b) := by
  unfold autocorr
  rw [Finset.sum_eq_single b]
  · rw [add_sub_cancel]
  · intro n _ hnb
    by_cases hnS : n ∈ S
    · by_cases hnmS : n + (a - b) ∈ S
      · have hdiff : (n + (a - b)) - n = a - b := by ring
        have hne : n + (a - b) ≠ n := by
          intro h0; exact hab (sub_eq_zero.mp (by linear_combination h0))
        have hpair := hS (n + (a - b)) hnmS n hnS a ha b hb hdiff hne
        exact absurd hpair.2 hnb
      · rw [hsupp _ hnmS, zero_mul]
    · rw [hsupp n hnS, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- **Exact Known-Support Sidon Phase Retrieval Uniqueness (`|S| ≥ 3`):**
if `x, y : ZMod N → ℂ` are supported on a Sidon set `S` with `3 ≤ S.card`, `∀ a ∈ S, x a ≠ 0`,
and `powerSpec x = powerSpec y`, then `y` equals `x` up to a single global phase `e^{i θ}`! -/
theorem sidon_known_support_phase_uniqueness {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : IsSidonMod S) (hcard : 3 ≤ S.card) {x y : ZMod N → ℂ}
    (hx_supp : ∀ n, n ∉ S → x n = 0) (hy_supp : ∀ n, n ∉ S → y n = 0)
    (hx_nz : ∀ a ∈ S, x a ≠ 0) (hP : powerSpec x = powerSpec y) :
    ∃ θ : ℝ, y = phaseMod θ x := by
  have hA : autocorr y = autocorr x := ((powerSpec_eq_iff_autocorr_eq x y).mp hP).symm
  -- Extract 3 distinct elements a₀, a₁, a₂ ∈ S!
  have h1 : 0 < S.card := by omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (S.erase a₀).card := by rw [Finset.card_erase_of_mem ha₀]; omega
  obtain ⟨a₁, ha₁e⟩ := Finset.card_pos.mp h2
  have ha₁ : a₁ ∈ S := Finset.mem_of_mem_erase ha₁e
  have h10 : a₁ ≠ a₀ := Finset.ne_of_mem_erase ha₁e
  have h3 : 0 < ((S.erase a₀).erase a₁).card := by
    rw [Finset.card_erase_of_mem ha₁e, Finset.card_erase_of_mem ha₀]; omega
  obtain ⟨a₂, ha₂e⟩ := Finset.card_pos.mp h3
  have ha₂e' : a₂ ∈ S.erase a₀ := Finset.mem_of_mem_erase ha₂e
  have ha₂ : a₂ ∈ S := Finset.mem_of_mem_erase ha₂e'
  have h21 : a₂ ≠ a₁ := Finset.ne_of_mem_erase ha₂e
  have h20 : a₂ ≠ a₀ := Finset.ne_of_mem_erase ha₂e'
  have hpair : ∀ {a b : ZMod N}, a ∈ S → b ∈ S → a ≠ b → y a * star (y b) = x a * star (x b) :=
    fun {a b} ha hb hab => by
      rw [← autocorr_eq_of_isSidonMod hS hy_supp ha hb hab,
          ← autocorr_eq_of_isSidonMod hS hx_supp ha hb hab, hA]
  -- Triple product forces ‖y a₀‖² = ‖x a₀‖²!
  have h10_eq := hpair ha₁ ha₀ h10
  have h20_eq := hpair ha₂ ha₀ h20
  have h12_eq := hpair ha₁ ha₂ h21.symm
  have htriple : (y a₁ * star (y a₂)) * (y a₀ * star (y a₀)) =
      (x a₁ * star (x a₂)) * (x a₀ * star (x a₀)) := by
    calc (y a₁ * star (y a₂)) * (y a₀ * star (y a₀))
        = (y a₁ * star (y a₀)) * star (y a₂ * star (y a₀)) := by
            rw [star_mul, star_star]; ring
      _ = (x a₁ * star (x a₀)) * star (x a₂ * star (x a₀)) := by rw [h10_eq, h20_eq]
      _ = (x a₁ * star (x a₂)) * (x a₀ * star (x a₀)) := by
            rw [star_mul, star_star]; ring
  rw [h12_eq] at htriple
  have h12_ne : x a₁ * star (x a₂) ≠ 0 :=
    mul_ne_zero (hx_nz a₁ ha₁) (star_ne_zero.mpr (hx_nz a₂ ha₂))
  have hnorm0_eq : y a₀ * star (y a₀) = x a₀ * star (x a₀) := mul_left_cancel₀ h12_ne htriple
  have hnorm0R : ‖y a₀‖ = ‖x a₀‖ := by
    have hsq : ((‖y a₀‖ ^ 2 : ℝ) : ℂ) = ((‖x a₀‖ ^ 2 : ℝ) : ℂ) := by
      have hc : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rwa [hc, hc] at hnorm0_eq
    have hR : ‖y a₀‖ ^ 2 = ‖x a₀‖ ^ 2 := Complex.ofReal_injective hsq
    nlinarith [norm_nonneg (y a₀), norm_nonneg (x a₀)]
  set c : ℂ := y a₀ / x a₀
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]; rw [norm_div, hnorm0R, div_self (norm_ne_zero_iff.mpr (hx_nz a₀ ha₀))]
  set θ : ℝ := Complex.arg c
  have hc_exp : c = Complex.exp (Complex.I * (θ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm (θ : ℂ) Complex.I] at h
    exact h.symm
  refine ⟨θ, funext fun n => ?_⟩
  unfold phaseMod
  rw [← hc_exp]
  by_cases hnS : n ∈ S
  · by_cases hn0 : n = a₀
    · rw [hn0]; dsimp only [c]; exact (div_mul_cancel₀ _ (hx_nz a₀ ha₀)).symm
    · have hna := hpair hnS ha₀ hn0
      have hy0_eq : y a₀ = c * x a₀ := (div_mul_cancel₀ _ (hx_nz a₀ ha₀)).symm
      have hy0_ne : star (y a₀) ≠ 0 := by
        rw [hy0_eq, star_mul]
        have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
        exact mul_ne_zero (star_ne_zero.mpr (hx_nz a₀ ha₀)) (star_ne_zero.mpr hc_ne)
      have hc_star : c * star c = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; simp
      apply mul_right_cancel₀ hy0_ne
      calc y n * star (y a₀) = x n * star (x a₀) := hna
        _ = c * x n * (star c * star (x a₀)) := by
            calc x n * star (x a₀) = (c * star c) * (x n * star (x a₀)) := by rw [hc_star, one_mul]
              _ = c * x n * (star c * star (x a₀)) := by ring
        _ = c * x n * star (y a₀) := by rw [hy0_eq, star_mul, mul_comm (star (x a₀))]
  · rw [hy_supp n hnS, hx_supp n hnS, mul_zero]

/-- **Sidon Dihedral-Support Crystallographic Uniqueness:**
if `x` is supported on a Sidon set `S` (`|S| ≥ 3`, `∀ a ∈ S, x a ≠ 0`), `powerSpec x = powerSpec y`,
and `y` is supported on a cyclic shift `S + s` or reflection `s - S`, then `SameCrystOrbit x y`. -/
theorem sidon_dihedral_support_cryst_uniqueness {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : IsSidonMod S) (hcard : 3 ≤ S.card) {x y : ZMod N → ℂ}
    (hx_supp : ∀ n, n ∉ S → x n = 0) (hx_nz : ∀ a ∈ S, x a ≠ 0)
    (hP : powerSpec x = powerSpec y)
    (hT : ∃ s : ZMod N, (∀ n, n - s ∉ S → y n = 0) ∨ (∀ n, s - n ∉ S → y n = 0)) :
    SameCrystOrbit x y := by
  obtain ⟨s, hshift | hrefl⟩ := hT
  · let y' : ZMod N → ℂ := cyclicShift (-s) y
    have hy'_supp : ∀ n, n ∉ S → y' n = 0 := fun n hn => by
      dsimp only [y', cyclicShift]
      exact hshift (n - -s) (by simpa using hn)
    have hP' : powerSpec x = powerSpec y' := by
      rw [hP]
      exact powerSpec_eq_of_sameCrystOrbit ⟨0, -s, Or.inl (funext fun n => by
        simp [y', phaseMod])⟩
    obtain ⟨θ, hθ⟩ := sidon_known_support_phase_uniqueness hS hcard hx_supp hy'_supp hx_nz hP'
    refine ⟨θ, s, Or.inl (funext fun n => ?_)⟩
    have hn := congrFun hθ (n - s)
    dsimp only [y', cyclicShift, phaseMod] at hn ⊢
    simpa [sub_neg_eq_add, sub_add_cancel] using hn
  · let y' : ZMod N → ℂ := reflectConj (cyclicShift (-s) y)
    have hy'_supp : ∀ n, n ∉ S → y' n = 0 := fun n hn => by
      dsimp only [y', reflectConj, cyclicShift]
      have h0 : y (-n - -s) = 0 := hrefl (-n - -s) (by
        have heq : s - (-n - -s) = n := by ring
        rwa [heq])
      rw [h0, star_zero]
    have hP' : powerSpec x = powerSpec y' := by
      rw [hP]
      exact powerSpec_eq_of_sameCrystOrbit ⟨0, -s, Or.inr (funext fun n => by
        simp [y', phaseMod])⟩
    obtain ⟨θ, hθ⟩ := sidon_known_support_phase_uniqueness hS hcard hx_supp hy'_supp hx_nz hP'
    refine ⟨-θ, -s, Or.inr (funext fun n => ?_)⟩
    have hn := congrFun hθ (s - n)
    dsimp only [y', reflectConj, cyclicShift, phaseMod] at hn ⊢
    have hidx : -(s - n) - -s = n := by ring
    rw [hidx] at hn
    have hst := congrArg star hn
    rw [star_star, star_mul, mul_comm (star (x (s - n))), Complex.star_def,
      ← Complex.exp_conj] at hst
    have hexp : (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hexp] at hst
    have hidx2 : -n - -s = s - n := by ring
    rw [hidx2]
    exact hst

/-- Positive difference set of a finite set of naturals `A : Finset ℕ`. -/
def posDiffs (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).filter (fun p => p.2 < p.1) |>.image (fun p => p.1 - p.2)

/-- A strictly increasing sequence `a : Fin K → ℕ` (`a 0 = 0`, `0 < a 1`, `3 a_j < a_{j+1}`)
is **lacunary**. -/
def IsLacunary {K : ℕ} (a : Fin K → ℕ) : Prop :=
  (∀ h0 : 0 < K, a ⟨0, h0⟩ = 0) ∧
  (∀ h1 : 1 < K, 0 < a ⟨1, h1⟩) ∧
  (∀ (j : ℕ) (hj : j + 1 < K), 3 * a ⟨j, by omega⟩ < a ⟨j + 1, hj⟩)

private lemma lacunary_strictMono {K : ℕ} {a : Fin K → ℕ} (hlac : IsLacunary a) :
    StrictMono a := by
  intro i j hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i < j at hij
  have hstep : ∀ d : ℕ, ∀ (r : ℕ) (hr : r + d + 1 < K),
      a ⟨r, by omega⟩ < a ⟨r + d + 1, hr⟩ := by
    intro d
    induction d with
    | zero =>
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        have h0 := hlac.1 (by omega)
        have h1 := hlac.2.1 (by omega)
        simpa [h0] using h1
      · have hpos : 0 < a ⟨r, by omega⟩ := by
          have : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero hr0
          obtain ⟨m, rfl⟩ := this
          have h1 := hlac.2.1 (by omega)
          have hwalk : ∀ t : ℕ, ∀ (ht : t + 1 < K), 0 < a ⟨t + 1, ht⟩ := by
            intro t
            induction t with
            | zero => intro ht; exact hlac.2.1 ht
            | succ t iht =>
              intro ht
              have h3 := hlac.2.2 (t + 1) ht
              have hp := iht (by omega)
              omega
          exact hwalk m (by omega)
        have h3 := hlac.2.2 r hr
        have heq : (⟨r + 0 + 1, hr⟩ : Fin K) = ⟨r + 1, hr⟩ := Fin.ext (by dsimp)
        rw [heq]; omega
    | succ d ih =>
      intro r hr
      have h1 := ih r (by omega)
      have h3 := hlac.2.2 (r + d + 1) hr
      have heq : (⟨r + (d + 1) + 1, hr⟩ : Fin K) = ⟨r + d + 1 + 1, hr⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]; omega
  have hex : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨d, rfl⟩ := hex
  exact hstep d i hj

private lemma lacunary_three_mul_lt {K : ℕ} {a : Fin K → ℕ} (hlac : IsLacunary a)
    {i j : Fin K} (hij : i < j) : 3 * a i < a j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i < j at hij
  have hmono := lacunary_strictMono hlac
  have hle : a ⟨i + 1, by omega⟩ ≤ a ⟨j, hj⟩ := by
    by_cases heq : i + 1 = j
    · subst heq; exact le_rfl
    · exact (hmono (show (⟨i + 1, by omega⟩ : Fin K) < ⟨j, hj⟩ by
        change i + 1 < j; omega)).le
  have h3 := hlac.2.2 i (by omega)
  omega

/-- **Automatic Sidon Property for Lacunary Lattices (`∀ K ≥ 3`, dilute regime `2 a_{K-1} < N`):**
every lacunary sequence `a : Fin K → ℕ` embeds into `ZMod N` as a collision-free Sidon set
`S = Finset.univ.image (fun j => (a j : ZMod N))` of exact cardinality `K`. -/
theorem lacunary_isSidonMod {K N : ℕ} [NeZero N] (hK : 3 ≤ K) {a : Fin K → ℕ}
    (hlac : IsLacunary a) (hdilute : 2 * a ⟨K - 1, by omega⟩ < N) :
    let S : Finset (ZMod N) := Finset.univ.image (fun j : Fin K => (a j : ZMod N))
    IsSidonMod S ∧ S.card = K := by
  intro S
  have hmono := lacunary_strictMono hlac
  have hle_last : ∀ j : Fin K, a j ≤ a ⟨K - 1, by omega⟩ := fun j => by
    by_cases hj : j = ⟨K - 1, by omega⟩
    · subst hj; exact le_rfl
    · exact (hmono (show j < ⟨K - 1, by omega⟩ by
        change j.val < K - 1; have := j.2
        have hne : j.val ≠ K - 1 := fun h => hj (Fin.ext h); omega)).le
  have hlt_N : ∀ j : Fin K, a j < N := fun j => by have := hle_last j; omega
  have hinj : Function.Injective (fun j : Fin K => (a j : ZMod N)) := fun i j hij => by
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (hlt_N i), ZMod.val_natCast_of_lt (hlt_N j)] at hval
    exact hmono.injective hval
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz w hw hdiff hxy
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx hy hz hw
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := hw
    have hij_ne : i ≠ j := fun h => hxy (by rw [h])
    have hpq_ne : p ≠ q := fun h => hxy (sub_eq_zero.mp (hdiff.trans (by rw [h, sub_self])))
    -- Lift (a i - a j) ≡ (a p - a q) (mod N) to ℤ via dilute bound |a i - a j - (a p - a q)| < N!
    have hZ : (a i : ℤ) - (a j : ℤ) = (a p : ℤ) - (a q : ℤ) := by
      have hdvd : (N : ℤ) ∣ (((a i : ℤ) - (a j : ℤ)) - ((a p : ℤ) - (a q : ℤ))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hdiff
      obtain ⟨k, hk⟩ := hdvd
      have hiL := hle_last i; have hjL := hle_last j
      have hpL := hle_last p; have hqL := hle_last q
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have : k ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ k := by omega
          nlinarith
      subst hk0; omega
    -- Compare signs and apply lacunary separation 3 a_r < a_s!
    have hpos_uniq : ∀ {r s u v : Fin K}, s < r → v < u → a r - a s = a u - a v →
        r = u ∧ s = v := fun {r s u v} hsr hvu heq => by
      have hru : r = u := by
        rcases lt_trichotomy r u with hlt | he | hgt
        · have h3 := lacunary_three_mul_lt hlac hlt
          have h3v := lacunary_three_mul_lt hlac hvu
          have hle_v : a v ≤ a u := (hmono hvu).le
          have hle_r : a r ≤ a u := (hmono hlt).le
          have hle_s : a s ≤ a r := (hmono hsr).le
          -- If v < u and r < u, then a u - a v > 2 a v and if r ≤ v then a r ≤ a v < a u - a v;
          -- if v < r < u then a u > 3 a r, so a u - a v > 3 a r - a r = 2 a r > a r - a s!
          by_cases hvr : v ≤ r
          · have hvr_le : a v ≤ a r := by
              rcases eq_or_lt_of_le hvr with rfl | hlt'
              · exact le_rfl
              · exact (hmono hlt').le
            omega
          · have hrv : r < v := lt_of_not_ge hvr
            have h3rv := lacunary_three_mul_lt hlac hrv
            omega
        · exact he
        · have h3 := lacunary_three_mul_lt hlac hgt
          have h3s := lacunary_three_mul_lt hlac hsr
          have hle_s : a s ≤ a r := (hmono hsr).le
          have hle_v : a v ≤ a u := (hmono hvu).le
          by_cases hsu : s ≤ u
          · have hsu_le : a s ≤ a u := by
              rcases eq_or_lt_of_le hsu with rfl | hlt'
              · exact le_rfl
              · exact (hmono hlt').le
            omega
          · have hus : u < s := lt_of_not_ge hsu
            have h3us := lacunary_three_mul_lt hlac hus
            omega
      subst hru
      have hsr_le : a s ≤ a r := (hmono hsr).le
      have hvr_le : a v ≤ a r := (hmono hvu).le
      have hav : a s = a v := by omega
      exact ⟨rfl, hmono.injective hav⟩
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · have hpq : p < q := by
        by_contra hnot
        have hqp : q < p := lt_of_le_of_ne (not_lt.mp hnot) hpq_ne.symm
        have h1 := hmono hij; have h2 := hmono hqp; omega
      have hnat : a j - a i = a q - a p := by
        have h1 := (hmono hij).le; have h2 := (hmono hpq).le; omega
      obtain ⟨rfl, rfl⟩ := hpos_uniq hij hpq hnat
      exact ⟨rfl, rfl⟩
    · have hqp : q < p := by
        by_contra hnot
        have hpq : p < q := lt_of_le_of_ne (not_lt.mp hnot) hpq_ne
        have h1 := hmono hji; have h2 := hmono hpq; omega
      have hnat : a i - a j = a p - a q := by
        have h1 := (hmono hji).le; have h2 := (hmono hqp).le; omega
      obtain ⟨rfl, rfl⟩ := hpos_uniq hji hqp hnat
      exact ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Blind Support Recovery for Arbitrary-Sparsity Lacunary Lattices (`∀ K ≥ 3`):**
if `S = {a₀, ..., a_{K-1}}` is a lacunary set (`a₀ = 0`, `a_{K-1} = L`, `3 a_j < a_{j+1}`) and
`T ⊆ {0, ..., L}` is ANY subset containing `0` and `L` with `posDiffs T = posDiffs S` (NO Sidon
assumption on `T`!), then EITHER `T = S` OR `T = L - S`! -/
theorem lacunary_blind_support_recovery {K : ℕ} (hK : 3 ≤ K) {a : Fin K → ℕ}
    (hlac : IsLacunary a) {T : Finset ℕ}
    (hT_sub : ∀ t ∈ T, t ≤ a ⟨K - 1, by omega⟩)
    (h0T : 0 ∈ T) (hLT : a ⟨K - 1, by omega⟩ ∈ T)
    (hD : posDiffs T = posDiffs (Finset.univ.image a)) :
    T = Finset.univ.image a ∨
      T = (Finset.univ.image a).image (fun x => a ⟨K - 1, by omega⟩ - x) := by
  set L : ℕ := a ⟨K - 1, by omega⟩
  set S : Finset ℕ := Finset.univ.image a
  set SR : Finset ℕ := S.image (fun x => L - x)
  have hmono := lacunary_strictMono hlac
  have ha0 : a ⟨0, by omega⟩ = 0 := hlac.1 (by omega)
  have hlast : a ⟨K - 1, by omega⟩ = L := rfl
  have hle_L : ∀ j : Fin K, a j ≤ L := fun j => by
    by_cases hj : j = ⟨K - 1, by omega⟩
    · subst hj; exact le_rfl
    · exact (hmono (show j < ⟨K - 1, by omega⟩ by
        change j.val < K - 1; have := j.2
        have hne : j.val ≠ K - 1 := fun h => hj (Fin.ext h); omega)).le
  have hmem_posDiffs : ∀ (A : Finset ℕ) (d : ℕ),
      d ∈ posDiffs A ↔ ∃ x ∈ A, ∃ y ∈ A, y < x ∧ x - y = d := fun A d => by
    unfold posDiffs
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl⟩; exact ⟨x, hx, y, hy, hlt, rfl⟩
    · rintro ⟨x, hx, y, hy, hlt, rfl⟩; exact ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl⟩
  -- Step 1: Every interior t ∈ T \ {0, L} lies in S ∪ SR!
  have hsub_union : ∀ t ∈ T, t ∈ S ∨ t ∈ SR := fun t ht => by
    by_cases ht0 : t = 0
    · left; subst ht0; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩
    · by_cases htL : t = L
      · left; subst htL; exact Finset.mem_image.mpr ⟨⟨K - 1, by omega⟩, Finset.mem_univ _, rfl⟩
      · have ht_lt : t < L := lt_of_le_of_ne (hT_sub t ht) htL
        have hd1 : t ∈ posDiffs S := by
          rw [← hD, hmem_posDiffs]
          exact ⟨t, ht, 0, h0T, Nat.pos_of_ne_zero ht0, Nat.sub_zero t⟩
        have hd2 : L - t ∈ posDiffs S := by
          rw [← hD, hmem_posDiffs]
          exact ⟨L, hLT, t, ht, ht_lt, rfl⟩
        rw [hmem_posDiffs] at hd1 hd2
        obtain ⟨x₁, hx₁, y₁, hy₁, hlt₁, heq₁⟩ := hd1
        obtain ⟨x₂, hx₂, y₂, hy₂, hlt₂, heq₂⟩ := hd2
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hy₁ hx₂ hy₂
        obtain ⟨r, rfl⟩ := hx₁; obtain ⟨s, rfl⟩ := hy₁
        obtain ⟨p, rfl⟩ := hx₂; obtain ⟨q, rfl⟩ := hy₂
        by_cases hr : r.val = K - 1
        · right
          have hr_eq : r = ⟨K - 1, by omega⟩ := Fin.ext hr
          rw [hr_eq, hlast] at heq₁
          have ht_eq : t = L - a s := heq₁.symm
          rw [ht_eq]
          exact Finset.mem_image.mpr ⟨a s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, rfl⟩
        · by_cases hp : p.val = K - 1
          · left
            have hp_eq : p = ⟨K - 1, by omega⟩ := Fin.ext hp
            rw [hp_eq, hlast] at heq₂
            have hq_le : a q ≤ L := hle_L q
            have ht_eq : t = a q := by omega
            rw [ht_eq]
            exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
          · -- Both r, p < K - 1 ⇒ a r + a p ≤ 2 a_{K-2} < L, contradicting sum = L
            have hr_le : a r ≤ a ⟨K - 2, by omega⟩ := by
              by_cases hre : r.val = K - 2
              · have : r = ⟨K - 2, by omega⟩ := Fin.ext hre; rw [this]
              · exact (hmono (show r < ⟨K - 2, by omega⟩ by
                  change r.val < K - 2; omega)).le
            have hp_le : a p ≤ a ⟨K - 2, by omega⟩ := by
              by_cases hpe : p.val = K - 2
              · have : p = ⟨K - 2, by omega⟩ := Fin.ext hpe; rw [this]
              · exact (hmono (show p < ⟨K - 2, by omega⟩ by
                  change p.val < K - 2; omega)).le
            have h3 := lacunary_three_mul_lt hlac
              (show (⟨K - 2, by omega⟩ : Fin K) < ⟨K - 1, by omega⟩ by
                change K - 2 < K - 1; omega)
            omega
  -- Step 2: T cannot mix an interior element of S with an interior element of SR!
  have hno_mix : ¬ (∃ i j : Fin K, 0 < i.val ∧ i.val < K - 1 ∧ 0 < j.val ∧ j.val < K - 1 ∧
      a i ∈ T ∧ L - a j ∈ T) := by
    rintro ⟨i, j, hi0, hiL, hj0, hjL, hiT, hjT⟩
    have hi_le : a i ≤ a ⟨K - 2, by omega⟩ := by
      by_cases h : i.val = K - 2
      · rw [show i = ⟨K - 2, by omega⟩ from Fin.ext h]
      · exact (hmono (show i < ⟨K - 2, by omega⟩ by change i.val < K - 2; omega)).le
    have hj_le : a j ≤ a ⟨K - 2, by omega⟩ := by
      by_cases h : j.val = K - 2
      · rw [show j = ⟨K - 2, by omega⟩ from Fin.ext h]
      · exact (hmono (show j < ⟨K - 2, by omega⟩ by change j.val < K - 2; omega)).le
    have h3L := lacunary_three_mul_lt hlac
      (show (⟨K - 2, by omega⟩ : Fin K) < ⟨K - 1, by omega⟩ by change K - 2 < K - 1; omega)
    have hlt_ij : a i < L - a j := by omega
    have hdiff_in : (L - a j) - a i ∈ posDiffs S := by
      rw [← hD, hmem_posDiffs]
      exact ⟨L - a j, hjT, a i, hiT, hlt_ij, rfl⟩
    rw [hmem_posDiffs] at hdiff_in
    obtain ⟨x, hx, y, hy, hlt_xy, heq_xy⟩ := hdiff_in
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨r, rfl⟩ := hx; obtain ⟨s, rfl⟩ := hy
    have hr_last : r = ⟨K - 1, by omega⟩ := by
      by_contra hr_ne
      have hr_lt : r.val < K - 1 := by
        have := r.2; have : r.val ≠ K - 1 := fun h => hr_ne (Fin.ext h); omega
      have hr_le : a r ≤ a ⟨K - 2, by omega⟩ := by
        by_cases h : r.val = K - 2
        · rw [show r = ⟨K - 2, by omega⟩ from Fin.ext h]
        · exact (hmono (show r < ⟨K - 2, by omega⟩ by change r.val < K - 2; omega)).le
      omega
    rw [hr_last, hlast] at heq_xy
    have hs_le : a s ≤ L := hle_L s
    have hsum_eq : a s = a i + a j := by omega
    -- Impossible: let m = max i j (0 < m < K - 1), then a m < a i + a j ≤ 2 a m < 3 a m < a(m+1)!
    set m : Fin K := max i j
    have hm_gt0 : 0 < a m := by
      have hm_val : 0 < m.val := by
        dsimp only [m]
        rcases le_total i j with hij | hji
        · rw [max_eq_right hij]; exact hj0
        · rw [max_eq_left hji]; exact hi0
      have := hmono (show (⟨0, by omega⟩ : Fin K) < m by exact hm_val)
      omega
    have hia : 0 < a i := by
      have := hmono (show (⟨0, by omega⟩ : Fin K) < i by exact hi0); omega
    have hja : 0 < a j := by
      have := hmono (show (⟨0, by omega⟩ : Fin K) < j by exact hj0); omega
    have hm_ltL : m.val < K - 1 := by
      dsimp only [m]
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij]; exact hjL
      · rw [max_eq_left hji]; exact hiL
    have ham_le : a i + a j ≤ 2 * a m := by
      have h1 : a i ≤ a m := by
        rcases eq_or_lt_of_le (le_max_left i j) with he | hlt
        · rw [he]
        · exact (hmono hlt).le
      have h2 : a j ≤ a m := by
        rcases eq_or_lt_of_le (le_max_right i j) with he | hlt
        · rw [he]
        · exact (hmono hlt).le
      omega
    have ham_lt : a m < a i + a j := by
      dsimp only [m]
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij]; omega
      · rw [max_eq_left hji]; omega
    have h3m := hlac.2.2 m.val (by omega)
    have hm_eta : (⟨m.val, by omega⟩ : Fin K) = m := Fin.ext rfl
    rw [hm_eta] at h3m
    rcases le_or_gt s m with hsm | hms
    · have hs_le_m : a s ≤ a m := by
        rcases eq_or_lt_of_le hsm with rfl | hlt
        · exact le_rfl
        · exact (hmono hlt).le
      omega
    · have hm1_le_s : a ⟨m.val + 1, by omega⟩ ≤ a s := by
        by_cases h : m.val + 1 = s.val
        · exact le_of_eq (congrArg a (Fin.ext h))
        · exact (hmono (show (⟨m.val + 1, by omega⟩ : Fin K) < s by
            change m.val + 1 < s.val; exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hms) h)).le
      omega
  -- Step 3: Either T ⊆ S or T ⊆ SR!
  have hsub_either : T ⊆ S ∨ T ⊆ SR := by
    by_cases hexS : ∃ i : Fin K, 0 < i.val ∧ i.val < K - 1 ∧ a i ∈ T
    · left
      intro t ht
      rcases hsub_union t ht with hS | hSR
      · exact hS
      · simp only [SR, S, Finset.mem_image, Finset.mem_univ, true_and] at hSR
        obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hSR
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq, ha0, Nat.sub_zero]
          exact Finset.mem_image.mpr ⟨⟨K - 1, by omega⟩, Finset.mem_univ _, rfl⟩
        · by_cases hjL : j.val = K - 1
          · have hj_eq : j = ⟨K - 1, by omega⟩ := Fin.ext hjL
            rw [hj_eq, hlast, Nat.sub_self]
            exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩
          · obtain ⟨i, hi0, hiL, hiT⟩ := hexS
            exact absurd ⟨i, j, hi0, hiL, by omega, by omega, hiT, ht⟩ hno_mix
    · right
      intro t ht
      rcases hsub_union t ht with hS | hSR
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hS
        obtain ⟨i, rfl⟩ := hS
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq, ha0]
          exact Finset.mem_image.mpr ⟨L,
            Finset.mem_image.mpr ⟨⟨K - 1, by omega⟩, Finset.mem_univ _, rfl⟩, Nat.sub_self L⟩
        · by_cases hiL : i.val = K - 1
          · have hi_eq : i = ⟨K - 1, by omega⟩ := Fin.ext hiL
            rw [hi_eq, hlast]
            exact Finset.mem_image.mpr ⟨0,
              Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩, Nat.sub_zero L⟩
          · exact absurd ⟨i, by omega, by omega, ht⟩ hexS
      · exact hSR
  -- Helper: in a lacunary set S, the ONLY pair (x, y) in S with x - y = a m (m > 0) is (a m, 0)!
  have huniq_am : ∀ (m : Fin K), 0 < m.val → ∀ x ∈ S, ∀ y ∈ S, y < x → x - y = a m →
      x = a m ∧ y = 0 := fun m hm0 x hx y hy hlt heq => by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨r, rfl⟩ := hx; obtain ⟨s, rfl⟩ := hy
    have hsr : s < r := hmono.lt_iff_lt.mp hlt
    have hr_eq : r = m := by
      rcases lt_trichotomy r m with hrm | hrm | hmr
      · have := hmono hrm; omega
      · exact hrm
      · have h3 := lacunary_three_mul_lt hlac hmr
        have h3s := lacunary_three_mul_lt hlac hsr
        by_cases hsm : s ≤ m
        · have hs_le : a s ≤ a m := by
            rcases eq_or_lt_of_le hsm with rfl | hlt'
            · exact le_rfl
            · exact (hmono hlt').le
          omega
        · have hms : m < s := lt_of_not_ge hsm
          have h3ms := lacunary_three_mul_lt hlac hms
          omega
    subst hr_eq
    have hy0 : a s = 0 := by omega
    exact ⟨rfl, hy0⟩
  -- Step 4: Equality T = S or T = SR (strict subset misses a_m ∈ posDiffs S)!
  rcases hsub_either with hTS | hTSR
  · left
    refine Finset.Subset.antisymm hTS fun x hx => ?_
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨m, rfl⟩ := hx
    by_cases hm0 : m.val = 0
    · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0, ha0]; exact h0T
    · have hpos : 0 < a m := by
        have := hmono (show (⟨0, by omega⟩ : Fin K) < m by exact Nat.pos_of_ne_zero hm0)
        omega
      have ham_diff : a m ∈ posDiffs T := by
        rw [hD, hmem_posDiffs]
        exact ⟨a m, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩,
          0, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩, hpos, Nat.sub_zero _⟩
      rw [hmem_posDiffs] at ham_diff
      obtain ⟨x', hx', y', hy', hlt', heq'⟩ := ham_diff
      obtain ⟨hx_eq, _⟩ := huniq_am m (Nat.pos_of_ne_zero hm0) x' (hTS hx') y' (hTS hy') hlt' heq'
      rwa [← hx_eq]
  · right
    refine Finset.Subset.antisymm hTSR fun x hx => ?_
    simp only [SR, S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hx
    by_cases hm0 : m.val = 0
    · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0, ha0, Nat.sub_zero]; exact hLT
    · have hpos : 0 < a m := by
        have := hmono (show (⟨0, by omega⟩ : Fin K) < m by exact Nat.pos_of_ne_zero hm0)
        omega
      have ham_diff : a m ∈ posDiffs T := by
        rw [hD, hmem_posDiffs]
        exact ⟨a m, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩,
          0, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩, hpos, Nat.sub_zero _⟩
      rw [hmem_posDiffs] at ham_diff
      obtain ⟨x', hx', y', hy', hlt', heq'⟩ := ham_diff
      have hx'SR := hTSR hx'; have hy'SR := hTSR hy'
      simp only [SR, Finset.mem_image] at hx'SR hy'SR
      obtain ⟨u, huS, rfl⟩ := hx'SR; obtain ⟨v, hvS, rfl⟩ := hy'SR
      have hu_le : u ≤ L := by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at huS
        obtain ⟨r, rfl⟩ := huS; exact hle_L r
      have hv_le : v ≤ L := by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hvS
        obtain ⟨r, rfl⟩ := hvS; exact hle_L r
      have hlt_uv : u < v := by omega
      have heq_uv : v - u = a m := by omega
      obtain ⟨hv_eq, _⟩ := huniq_am m (Nat.pos_of_ne_zero hm0) v hvS u huS hlt_uv heq_uv
      rwa [← hv_eq]

/-- **BLIND CRYSTALLOGRAPHIC PHASE RETRIEVAL FOR ARBITRARY SPARSITY (`K ≥ 3`, NONNEGATIVE
ELECTRON DENSITY):**
for ANY `K ≥ 3`, ANY lacunary lattice `a : Fin K → ℕ` (`a₀ = 0`, `a_{K-1} = L`, `3 a_j < a_{j+1}`)
in the dilute regime `2 L < N`, ANY strictly positive electron density `x` on `a`, and ANY
nonnegative real signal `y` supported in `[0, L]` (with **ZERO** prior knowledge of `supp y` or
its sparsity!), if `powerSpec y = powerSpec x`, then EITHER `y = x` OR `y` is the exact
enantiomorph reflection `y[n] = x[L - n]`! -/
theorem lacunary_blind_nonneg_crystallographic_uniqueness {K N : ℕ} [NeZero N] (hK : 3 ≤ K)
    {a : Fin K → ℕ} (hlac : IsLacunary a) (hdilute : 2 * a ⟨K - 1, by omega⟩ < N)
    {x y : ZMod N → ℝ}
    (hx_pos : ∀ j : Fin K, 0 < x (a j : ZMod N))
    (hx_supp : ∀ n : ZMod N, n ∉ Finset.univ.image (fun j : Fin K => (a j : ZMod N)) → x n = 0)
    (hy_nn : ∀ n : ZMod N, 0 ≤ y n)
    (hy_win : ∀ n : ZMod N, a ⟨K - 1, by omega⟩ < n.val → y n = 0)
    (hP : powerSpec (fun n => (x n : ℂ)) = powerSpec (fun n => (y n : ℂ))) :
    y = x ∨ ∀ n : ZMod N, y n = x ((a ⟨K - 1, by omega⟩ : ZMod N) - n) := by
  set L : ℕ := a ⟨K - 1, by omega⟩
  set S_nat : Finset ℕ := Finset.univ.image a
  set S_mod : Finset (ZMod N) := Finset.univ.image (fun j : Fin K => (a j : ZMod N))
  have hS_sidon : IsSidonMod S_mod := (lacunary_isSidonMod hK hlac hdilute).1
  have hS_card : S_mod.card = K := (lacunary_isSidonMod hK hlac hdilute).2
  have hA := (powerSpec_eq_iff_autocorr_eq (fun n => (x n : ℂ)) (fun n => (y n : ℂ))).mp hP
  have hmono := lacunary_strictMono hlac
  have ha0 : a ⟨0, by omega⟩ = 0 := hlac.1 (by omega)
  have hle_L : ∀ j : Fin K, a j ≤ L := fun j => by
    by_cases hj : j = ⟨K - 1, by omega⟩
    · subst hj; exact le_rfl
    · exact (hmono (show j < ⟨K - 1, by omega⟩ by
        change j.val < K - 1; have := j.2
        have hne : j.val ≠ K - 1 := fun h => hj (Fin.ext h); omega)).le
  -- Real autocorrelation in the dilute window [0, L] equals linear autocorrelation!
  have hauto_real : ∀ (z : ZMod N → ℝ) (m : ℕ), m ≤ L → (∀ n : ZMod N, L < n.val → z n = 0) →
      (autocorr (fun n => (z n : ℂ)) (m : ZMod N)).re =
        ∑ k ∈ Finset.Icc 0 L, if k + m ≤ L then z ((k + m : ℕ) : ZMod N) * z (k : ZMod N) else 0 :=
    fun z m hm hwin => by
      unfold autocorr
      rw [Complex.re_sum]
      have hterm : ∀ n : ZMod N,
          ((z (n + (m : ZMod N)) : ℂ) * star (z n : ℂ)).re =
            z (n + (m : ZMod N)) * z n := fun n => by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hterm]
      have hsplit : (∑ n : ZMod N, z (n + (m : ZMod N)) * z n) =
          ∑ n ∈ (Finset.Icc 0 L).image (fun k : ℕ => (k : ZMod N)),
            z (n + (m : ZMod N)) * z n := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_
        have hgt : L < n.val := by
          by_contra hle
          push Not at hle
          exact hn (Finset.mem_image.mpr ⟨n.val, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩,
            ZMod.natCast_zmod_val n⟩)
        rw [hwin n hgt, mul_zero]
      rw [hsplit, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
        have hcast : (k : ZMod N) + (m : ZMod N) = ((k + m : ℕ) : ZMod N) := by push_cast; rfl
        rw [hcast]
        by_cases hkm : k + m ≤ L
        · simp [hkm]
        · simp only [hkm, ↓reduceIte]
          have hval : (((k + m : ℕ) : ZMod N)).val = k + m :=
            ZMod.val_natCast_of_lt (by omega)
          rw [hwin _ (by omega), zero_mul]
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁ < N := by have := (Finset.mem_Icc.mp hk₁).2; omega
        have h2 : k₂ < N := by have := (Finset.mem_Icc.mp hk₂).2; omega
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  -- Support of y as a Finset ℕ inside [0, L]
  let T : Finset ℕ := (Finset.Icc 0 L).filter (fun k => y (k : ZMod N) ≠ 0)
  have hT_sub : ∀ t ∈ T, t ≤ L := fun t ht => (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  have hx_win : ∀ n : ZMod N, L < n.val → x n = 0 := fun n hn => by
    refine hx_supp n fun hm => ?_
    simp only [S_mod, Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨j, rfl⟩ := hm
    have hv : ((a j : ZMod N)).val = a j := ZMod.val_natCast_of_lt (by have := hle_L j; omega)
    have hjL := hle_L j
    omega
  have hx_nn : ∀ n : ZMod N, 0 ≤ x n := fun n => by
    by_cases hn : n ∈ S_mod
    · simp only [S_mod, Finset.mem_image, Finset.mem_univ, true_and] at hn
      obtain ⟨j, rfl⟩ := hn; exact (hx_pos j).le
    · rw [hx_supp n hn]
  -- Nonnegativity ⇒ for 0 < m ≤ L, autocorr(m).re > 0 ↔ m ∈ posDiffs!
  have hpos_iff : ∀ (z : ZMod N → ℝ) (A : Finset ℕ),
      (∀ n, 0 ≤ z n) → (∀ n : ZMod N, L < n.val → z n = 0) →
      (∀ k ≤ L, k ∈ A ↔ z (k : ZMod N) ≠ 0) → (∀ k ∈ A, k ≤ L) →
      ∀ m : ℕ, 0 < m → m ≤ L →
        (0 < (autocorr (fun n => (z n : ℂ)) (m : ZMod N)).re ↔ m ∈ posDiffs A) :=
    fun z A hznn hzwin hAiff hAsub m hm0 hmL => by
      rw [hauto_real z m hmL hzwin]
      have hnonneg : ∀ k ∈ Finset.Icc 0 L,
          0 ≤ if k + m ≤ L then z ((k + m : ℕ) : ZMod N) * z (k : ZMod N) else 0 := fun k _ => by
        split_ifs
        · exact mul_nonneg (hznn _) (hznn _)
        · exact le_rfl
      constructor
      · intro hpos
        by_contra hnot
        have hall0 : ∀ k ∈ Finset.Icc 0 L,
            (if k + m ≤ L then z ((k + m : ℕ) : ZMod N) * z (k : ZMod N) else 0) = 0 := by
          intro k hk
          split_ifs with hkm
          · by_contra hmul
            have h1 : z ((k + m : ℕ) : ZMod N) ≠ 0 := left_ne_zero_of_mul hmul
            have h2 : z (k : ZMod N) ≠ 0 := right_ne_zero_of_mul hmul
            have hkmA : k + m ∈ A := (hAiff (k + m) hkm).mpr h1
            have hkA : k ∈ A := (hAiff k (Finset.mem_Icc.mp hk).2).mpr h2
            apply hnot
            unfold posDiffs
            refine Finset.mem_image.mpr ⟨(k + m, k),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hkmA, hkA⟩, by omega⟩, by omega⟩
          · rfl
        rw [Finset.sum_eq_zero hall0] at hpos
        exact lt_irrefl 0 hpos
      · intro hmD
        unfold posDiffs at hmD
        obtain ⟨⟨u, v⟩, huv, huv_eq⟩ := Finset.mem_image.mp hmD
        obtain ⟨huv_mem, hlt⟩ := Finset.mem_filter.mp huv
        obtain ⟨huA, hvA⟩ := Finset.mem_product.mp huv_mem
        have huL : u ≤ L := hAsub u huA
        have hvL : v ≤ L := hAsub v hvA
        have hu_eq : v + m = u := by omega
        have hpos_term : 0 < z ((v + m : ℕ) : ZMod N) * z (v : ZMod N) := by
          rw [hu_eq]
          exact mul_pos (lt_of_le_of_ne (hznn _) ((hAiff u huL).mp huA).symm)
            (lt_of_le_of_ne (hznn _) ((hAiff v hvL).mp hvA).symm)
        have hv_mem : v ∈ Finset.Icc 0 L := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hvL⟩
        have hle := Finset.single_le_sum hnonneg hv_mem
        have hvml : v + m ≤ L := by omega
        simp only [hvml, ↓reduceIte] at hle
        exact lt_of_lt_of_le hpos_term hle
  have hS_iff : ∀ k ≤ L, k ∈ S_nat ↔ x (k : ZMod N) ≠ 0 := fun k hkL => by
    constructor
    · intro hk
      simp only [S_nat, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨j, rfl⟩ := hk; exact (hx_pos j).ne'
    · intro hne
      by_contra hnot
      have hnot_mod : (k : ZMod N) ∉ S_mod := by
        intro hm
        simp only [S_mod, Finset.mem_image, Finset.mem_univ, true_and] at hm
        obtain ⟨j, hj⟩ := hm
        have hv := congrArg ZMod.val hj
        rw [ZMod.val_natCast_of_lt (by have := hle_L j; omega),
            ZMod.val_natCast_of_lt (by omega)] at hv
        exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hv⟩)
      exact hne (hx_supp _ hnot_mod)
  have hT_iff : ∀ k ≤ L, k ∈ T ↔ y (k : ZMod N) ≠ 0 := fun k hkL => by
    simp [T, hkL]
  -- Derive posDiffs T = posDiffs S_nat, and 0 ∈ T, L ∈ T!
  have hD_eq : posDiffs T = posDiffs S_nat := by
    ext m
    have hmem_le : ∀ (A : Finset ℕ), (∀ k ∈ A, k ≤ L) → m ∈ posDiffs A → 0 < m ∧ m ≤ L :=
      fun A hA hm => by
        unfold posDiffs at hm
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨huv_m, hlt⟩ := Finset.mem_filter.mp huv
        have hu := hA u (Finset.mem_product.mp huv_m).1
        omega
    by_cases hm : 0 < m ∧ m ≤ L
    · rw [← hpos_iff y T hy_nn hy_win hT_iff hT_sub m hm.1 hm.2,
          ← hpos_iff x S_nat hx_nn hx_win hS_iff
            (fun k hk => by
              simp only [S_nat, Finset.mem_image, Finset.mem_univ, true_and] at hk
              obtain ⟨j, rfl⟩ := hk; exact hle_L j) m hm.1 hm.2, hA]
    · constructor
      · intro h; exact absurd (hmem_le T hT_sub h) hm
      · intro h
        exact absurd (hmem_le S_nat (fun k hk => by
          simp only [S_nat, Finset.mem_image, Finset.mem_univ, true_and] at hk
          obtain ⟨j, rfl⟩ := hk; exact hle_L j) h) hm
  have hL_pos : 0 < L := by
    have h := hmono (show (⟨0, by omega⟩ : Fin K) < ⟨K - 1, by omega⟩ by
      change 0 < K - 1; omega)
    omega
  have hL_in_DT : L ∈ posDiffs T := by
    rw [hD_eq]
    unfold posDiffs
    refine Finset.mem_image.mpr ⟨(L, 0), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨⟨K - 1, by omega⟩, Finset.mem_univ _, rfl⟩,
         Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩⟩, hL_pos⟩, Nat.sub_zero L⟩
  have h0T_LT : 0 ∈ T ∧ L ∈ T := by
    unfold posDiffs at hL_in_DT
    obtain ⟨⟨u, v⟩, huv, huv_eq⟩ := Finset.mem_image.mp hL_in_DT
    obtain ⟨huv_m, hlt⟩ := Finset.mem_filter.mp huv
    obtain ⟨huT, hvT⟩ := Finset.mem_product.mp huv_m
    have huL := hT_sub u huT
    have hv0 : v = 0 := by omega
    have hu_eq : u = L := by omega
    subst hv0; subst hu_eq
    exact ⟨hvT, huT⟩
  -- Apply blind lacunary support recovery: T = S_nat OR T = L - S_nat!
  have hsupp_cases := lacunary_blind_support_recovery hK hlac hT_sub h0T_LT.1 h0T_LT.2 hD_eq
  have hxC_supp : ∀ n, n ∉ S_mod → (x n : ℂ) = 0 := fun n hn => by
    rw [hx_supp n hn, Complex.ofReal_zero]
  have hxC_nz : ∀ c ∈ S_mod, (x c : ℂ) ≠ 0 := fun c hc => by
    simp only [S_mod, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨j, rfl⟩ := hc
    exact Complex.ofReal_ne_zero.mpr (hx_pos j).ne'
  rcases hsupp_cases with hTS | hTSR
  · -- Case 1: T = S_nat ⇒ y = x!
    have hyC_supp : ∀ n, n ∉ S_mod → (y n : ℂ) = 0 := fun n hn => by
      by_cases hgt : L < n.val
      · rw [hy_win n hgt, Complex.ofReal_zero]
      · push Not at hgt
        have hnotT : n.val ∉ T := by
          rw [hTS]
          intro hm
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
          obtain ⟨j, hj⟩ := hm
          apply hn
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
          rw [hj, ZMod.natCast_zmod_val]
        have hy0 : y n = 0 := by
          by_contra hne
          exact hnotT (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hgt⟩, by simpa [ZMod.natCast_zmod_val] using hne⟩)
        rw [hy0, Complex.ofReal_zero]
    obtain ⟨θ, hθ⟩ := sidon_known_support_phase_uniqueness hS_sidon (by omega : 3 ≤ S_mod.card)
      hxC_supp hyC_supp hxC_nz hP
    -- Nonnegativity of x and y forces exp(i θ) = 1!
    have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      have h0 := congrFun hθ (0 : ZMod N)
      unfold phaseMod at h0
      have hx0_pos : 0 < x (0 : ZMod N) := by
        have := hx_pos ⟨0, by omega⟩; rwa [ha0, Nat.cast_zero] at this
      have hy0_nn : 0 ≤ y (0 : ZMod N) := hy_nn 0
      have hnorm := congrArg norm h0
      rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy0_nn,
        Real.norm_of_nonneg hx0_pos.le] at hnorm
      rw [hnorm] at h0
      have hx0C : (x (0 : ZMod N) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0_pos.ne'
      exact mul_right_cancel₀ hx0C (by linear_combination h0.symm)
    left
    funext n
    have hn := congrFun hθ n
    unfold phaseMod at hn
    rw [hexp1, one_mul] at hn
    exact Complex.ofReal_injective hn
  · -- Case 2: T = L - S_nat ⇒ y n = x (L - n)!
    let yR : ZMod N → ℝ := fun n => y ((L : ZMod N) - n)
    have hyRC_supp : ∀ n, n ∉ S_mod → (yR n : ℂ) = 0 := fun n hn => by
      dsimp only [yR]
      set m : ZMod N := (L : ZMod N) - n
      by_cases hgt : L < m.val
      · rw [hy_win m hgt, Complex.ofReal_zero]
      · push Not at hgt
        have hnotT : m.val ∉ T := by
          rw [hTSR]
          intro hm
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
          obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hm
          have hj_mod : ((L - a j : ℕ) : ZMod N) = m := by rw [hj, ZMod.natCast_zmod_val]
          have hn_eq : (a j : ZMod N) = n := by
            have hsub : ((L - a j : ℕ) : ZMod N) = (L : ZMod N) - (a j : ZMod N) :=
              Nat.cast_sub (hle_L j)
            rw [hsub] at hj_mod
            dsimp only [m] at hj_mod
            linear_combination -hj_mod
          exact hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hn_eq⟩)
        have hy0 : y m = 0 := by
          by_contra hne
          exact hnotT (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hgt⟩, by simpa [ZMod.natCast_zmod_val] using hne⟩)
        rw [hy0, Complex.ofReal_zero]
    have hPR : powerSpec (fun n => (x n : ℂ)) = powerSpec (fun n => (yR n : ℂ)) := by
      rw [hP]
      refine powerSpec_eq_of_sameCrystOrbit ⟨0, -(L : ZMod N), Or.inr (funext fun n => ?_)⟩
      dsimp only [yR, phaseMod, reflectConj, cyclicShift]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.star_def,
        Complex.conj_ofReal]
      congr 2; ring
    obtain ⟨θ, hθ⟩ := sidon_known_support_phase_uniqueness hS_sidon (by omega : 3 ≤ S_mod.card)
      hxC_supp hyRC_supp hxC_nz hPR
    have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      have h0 := congrFun hθ (0 : ZMod N)
      unfold phaseMod at h0
      have hx0_pos : 0 < x (0 : ZMod N) := by
        have := hx_pos ⟨0, by omega⟩; rwa [ha0, Nat.cast_zero] at this
      have hy0_nn : 0 ≤ yR (0 : ZMod N) := hy_nn _
      have hnorm := congrArg norm h0
      rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy0_nn,
        Real.norm_of_nonneg hx0_pos.le] at hnorm
      rw [hnorm] at h0
      have hx0C : (x (0 : ZMod N) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0_pos.ne'
      exact mul_right_cancel₀ hx0C (by linear_combination h0.symm)
    right
    intro n
    have hn := congrFun hθ ((L : ZMod N) - n)
    unfold phaseMod at hn
    rw [hexp1, one_mul] at hn
    have hR := Complex.ofReal_injective hn
    dsimp only [yR] at hR
    simpa [sub_sub_cancel] using hR

/-- **Blind Complex Crystallographic Phase Retrieval for Lacunary + Sidon Support (`∀ K ≥ 3`):**
if `x : ZMod N → ℂ` is supported on a `K`-point lacunary lattice (`a₀ = 0`, `a_{K-1} = L`,
`2 L < N`) with `x (a j) ≠ 0`, and `y : ZMod N → ℂ` has ANY unknown Sidon support contained in a
shifted dilute window `[s, s + L]` with `powerSpec x = powerSpec y`, then `SameCrystOrbit x y`! -/
theorem lacunary_blind_complex_sidon_crystallographic_uniqueness {K N : ℕ} [NeZero N] (hK : 3 ≤ K)
    {a : Fin K → ℕ} (hlac : IsLacunary a) (hdilute : 2 * a ⟨K - 1, by omega⟩ < N)
    {x y : ZMod N → ℂ}
    (hx_nz : ∀ j : Fin K, x (a j : ZMod N) ≠ 0)
    (hx_supp : ∀ n : ZMod N, n ∉ Finset.univ.image (fun j : Fin K => (a j : ZMod N)) → x n = 0)
    (s : ZMod N) {T : Finset ℕ} (hT_sub : ∀ t ∈ T, t ≤ a ⟨K - 1, by omega⟩)
    (hT_sidon : IsSidonMod (T.image (fun k : ℕ => (k : ZMod N) + s)))
    (hy_supp : ∀ n : ZMod N, n ∉ T.image (fun k : ℕ => (k : ZMod N) + s) → y n = 0)
    (hy_nz : ∀ t ∈ T, y ((t : ZMod N) + s) ≠ 0)
    (hP : powerSpec x = powerSpec y) :
    SameCrystOrbit x y := by
  set L : ℕ := a ⟨K - 1, by omega⟩
  set S_nat : Finset ℕ := Finset.univ.image a
  set S_mod : Finset (ZMod N) := Finset.univ.image (fun j : Fin K => (a j : ZMod N))
  have hS_sidon : IsSidonMod S_mod := (lacunary_isSidonMod hK hlac hdilute).1
  have hS_card : S_mod.card = K := (lacunary_isSidonMod hK hlac hdilute).2
  have hmono := lacunary_strictMono hlac
  have ha0 : a ⟨0, by omega⟩ = 0 := hlac.1 (by omega)
  have hle_L : ∀ j : Fin K, a j ≤ L := fun j => by
    by_cases hj : j = ⟨K - 1, by omega⟩
    · subst hj; exact le_rfl
    · exact (hmono (show j < ⟨K - 1, by omega⟩ by
        change j.val < K - 1; have := j.2
        have hne : j.val ≠ K - 1 := fun h => hj (Fin.ext h); omega)).le
  have hA := (powerSpec_eq_iff_autocorr_eq x y).mp hP
  -- Show posDiffs T = posDiffs S_nat via Sidon isolation!
  have hauto_zero_iff : ∀ (z : ZMod N → ℂ) (A : Finset ℕ) (shift : ZMod N),
      (∀ k ∈ A, k ≤ L) →
      IsSidonMod (A.image (fun k : ℕ => (k : ZMod N) + shift)) →
      (∀ n, n ∉ A.image (fun k : ℕ => (k : ZMod N) + shift) → z n = 0) →
      (∀ k ∈ A, z ((k : ZMod N) + shift) ≠ 0) →
      ∀ m : ℕ, 0 < m → m ≤ L →
        (autocorr z (m : ZMod N) ≠ 0 ↔ m ∈ posDiffs A) :=
    fun z A shift hAsub hAsid hzsupp hznz m hm0 hmL => by
      constructor
      · intro hne
        by_contra hnot
        apply hne
        unfold autocorr
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hnA : n ∈ A.image (fun k : ℕ => (k : ZMod N) + shift)
        · by_cases hnmA : n + (m : ZMod N) ∈ A.image (fun k : ℕ => (k : ZMod N) + shift)
          · obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hnA
            obtain ⟨u, huA, hu_eq⟩ := Finset.mem_image.mp hnmA
            have huv_mod : (u : ZMod N) = (v : ZMod N) + (m : ZMod N) := by
              linear_combination hu_eq
            have huN : u < N := by have := hAsub u huA; omega
            have hvmN : v + m < N := by have := hAsub v hvA; omega
            have huv : u = v + m := by
              have hv := congrArg ZMod.val huv_mod
              rw [show (v : ZMod N) + (m : ZMod N) = ((v + m : ℕ) : ZMod N) by push_cast; rfl,
                ZMod.val_natCast_of_lt huN, ZMod.val_natCast_of_lt hvmN] at hv
              exact hv
            exfalso; apply hnot
            unfold posDiffs
            exact Finset.mem_image.mpr ⟨(u, v),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, by omega⟩, by omega⟩
          · rw [hzsupp _ hnmA, zero_mul]
        · rw [hzsupp n hnA, star_zero, mul_zero]
      · intro hmD
        unfold posDiffs at hmD
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hmD
        obtain ⟨huv_m, hlt⟩ := Finset.mem_filter.mp huv
        obtain ⟨huA, hvA⟩ := Finset.mem_product.mp huv_m
        have hu_mem : (u : ZMod N) + shift ∈ A.image (fun k : ℕ => (k : ZMod N) + shift) :=
          Finset.mem_image.mpr ⟨u, huA, rfl⟩
        have hv_mem : (v : ZMod N) + shift ∈ A.image (fun k : ℕ => (k : ZMod N) + shift) :=
          Finset.mem_image.mpr ⟨v, hvA, rfl⟩
        have hdiff_eq :
            ((u : ZMod N) + shift) - ((v : ZMod N) + shift) = ((u - v : ℕ) : ZMod N) := by
          rw [Nat.cast_sub hlt.le]; ring
        have huv_ne : (u : ZMod N) + shift ≠ (v : ZMod N) + shift := by
          intro heq
          have h1 : (u : ZMod N) = (v : ZMod N) := by linear_combination heq
          have hv := congrArg ZMod.val h1
          have huN : u < N := by have := hAsub u huA; omega
          have hvN : v < N := by have := hAsub v hvA; omega
          rw [ZMod.val_natCast_of_lt huN, ZMod.val_natCast_of_lt hvN] at hv
          omega
        rw [← hdiff_eq, autocorr_eq_of_isSidonMod hAsid hzsupp hu_mem hv_mem huv_ne]
        exact mul_ne_zero (hznz u huA) (star_ne_zero.mpr (hznz v hvA))
  have hS_img_eq : S_nat.image (fun k : ℕ => (k : ZMod N) + 0) = S_mod := by
    ext z; simp [S_nat, S_mod]
  have hD_eq : posDiffs T = posDiffs S_nat := by
    ext m
    have hmem_le : ∀ (A : Finset ℕ), (∀ k ∈ A, k ≤ L) → m ∈ posDiffs A → 0 < m ∧ m ≤ L :=
      fun A hA hm => by
        unfold posDiffs at hm
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨huv_m, hlt⟩ := Finset.mem_filter.mp huv
        have hu := hA u (Finset.mem_product.mp huv_m).1
        omega
    by_cases hm : 0 < m ∧ m ≤ L
    · rw [← hauto_zero_iff y T s hT_sub hT_sidon hy_supp hy_nz m hm.1 hm.2,
          ← hauto_zero_iff x S_nat 0
            (fun k hk => by
              simp only [S_nat, Finset.mem_image, Finset.mem_univ, true_and] at hk
              obtain ⟨j, rfl⟩ := hk; exact hle_L j)
            (by rw [hS_img_eq]; exact hS_sidon)
            (by rw [hS_img_eq]; exact hx_supp)
            (fun k hk => by
              simp only [S_nat, Finset.mem_image, Finset.mem_univ, true_and] at hk
              obtain ⟨j, rfl⟩ := hk; simpa using hx_nz j)
            m hm.1 hm.2, hA]
    · constructor
      · intro h; exact absurd (hmem_le T hT_sub h) hm
      · intro h
        exact absurd (hmem_le S_nat (fun k hk => by
          simp only [S_nat, Finset.mem_image, Finset.mem_univ, true_and] at hk
          obtain ⟨j, rfl⟩ := hk; exact hle_L j) h) hm
  have hL_pos : 0 < L := by
    have h := hmono (show (⟨0, by omega⟩ : Fin K) < ⟨K - 1, by omega⟩ by
      change 0 < K - 1; omega)
    omega
  have hL_in_DT : L ∈ posDiffs T := by
    rw [hD_eq]; unfold posDiffs
    refine Finset.mem_image.mpr ⟨(L, 0), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨⟨K - 1, by omega⟩, Finset.mem_univ _, rfl⟩,
         Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ha0⟩⟩, hL_pos⟩, Nat.sub_zero L⟩
  have h0T_LT : 0 ∈ T ∧ L ∈ T := by
    unfold posDiffs at hL_in_DT
    obtain ⟨⟨u, v⟩, huv, huv_eq⟩ := Finset.mem_image.mp hL_in_DT
    obtain ⟨huv_m, hlt⟩ := Finset.mem_filter.mp huv
    obtain ⟨huT, hvT⟩ := Finset.mem_product.mp huv_m
    have huL := hT_sub u huT
    have hv0 : v = 0 := by omega
    have hu_eq : u = L := by omega
    subst hv0; subst hu_eq
    exact ⟨hvT, huT⟩
  have hsupp_cases := lacunary_blind_support_recovery hK hlac hT_sub h0T_LT.1 h0T_LT.2 hD_eq
  refine sidon_dihedral_support_cryst_uniqueness hS_sidon (by omega : 3 ≤ S_mod.card) hx_supp
    (fun c hc => by
      simp only [S_mod, Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨j, rfl⟩ := hc; exact hx_nz j) hP ?_
  rcases hsupp_cases with hTS | hTSR
  · refine ⟨s, Or.inl fun n hn => hy_supp n fun hm => ?_⟩
    rw [hTS] at hm
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hm
    exact hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by ring⟩)
  · refine ⟨(L : ZMod N) + s, Or.inr fun n hn => hy_supp n fun hm => ?_⟩
    rw [hTSR] at hm
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩ := hm
    have hsub : ((L - a j : ℕ) : ZMod N) = (L : ZMod N) - (a j : ZMod N) :=
      Nat.cast_sub (hle_L j)
    refine hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩)
    rw [hsub]; ring

end SparseCrystallographicRecovery

/-! ## Section 5: Unified Capstone — Crystallographic Phase Retrieval (AH40) -/

/-- **Capstone Theorem (`AH40`): Bendory–Edidin Crystallographic Phase Retrieval:**
packages all five pillars of crystallographic phase retrieval on `ZMod N`:
1. **Wiener–Khinchin Duality & Patterson Homometry:** `powerSpec x = powerSpec y ↔
   autocorr x = autocorr y`, and `a ⋆ b` vs `a ⋆ reflectConj b` have identical power spectra.
2. **Universal Non-Uniqueness Obstruction:** for EVERY `N ≥ 5`, explicit purely real signals
   with identical power spectra that do NOT lie in the same `S¹ × D_N` crystallographic orbit.
3. **Generic Global Bispectrum Orbit Uniqueness (`∀ N ≥ 1`):** for `∀ k, dft x k ≠ 0`,
   `bispectrum x = bispectrum y ↔ SameCyclicOrbit x y`.
4. **Explicit Lipschitz Bispectrum Stability (`∀ N ≥ 1`):**
   `√(signalNormSq (y - cyclicShift s x)) ≤ bispectrumStabilityConst N m M * ε`.
5. **Arbitrary-Sparsity (`K ≥ 3`) Blind Crystallographic Phase Retrieval (Power Spectrum Only):**
   nonnegative electron densities on any `K`-point lacunary lattice in the dilute regime
   `2 L < N` are uniquely recovered up to exact reflection `x(L - n)` with NO prior knowledge of
   `supp y`! -/
theorem crystallographic_phase_retrieval_capstone :
    -- 1. Wiener-Khinchin duality & Patterson homometry
    (∀ (N : ℕ) [NeZero N] (x y : ZMod N → ℂ),
      (powerSpec x = powerSpec y ↔ autocorr x = autocorr y) ∧
      powerSpec (cyclicConv x y) = powerSpec (cyclicConv x (reflectConj y))) ∧
    -- 2. Universal purely real power-spectrum non-uniqueness for all N ≥ 5
    (∀ (N : ℕ) [NeZero N], 5 ≤ N →
      ∃ u v : ZMod N → ℝ,
        powerSpec (fun n => (u n : ℂ)) = powerSpec (fun n => (v n : ℂ)) ∧
        ¬ SameCrystOrbit (fun n => (u n : ℂ)) (fun n => (v n : ℂ))) ∧
    -- 3. Generic global cyclic-orbit uniqueness from bispectrum
    (∀ (N : ℕ) [NeZero N] (x y : ZMod N → ℂ), (∀ k, dft x k ≠ 0) →
      (bispectrum x = bispectrum y ↔ SameCyclicOrbit x y)) ∧
    -- 4. Explicit quantitative Lipschitz bispectrum stability
    (∀ (N : ℕ) [NeZero N] (m M ε : ℝ), 0 < m → m ≤ M → 0 ≤ ε →
      ε ≤ m ^ 5 / (4 * (m ^ 2 + 2 * M ^ 2)) →
      ∀ (x y : ZMod N → ℂ), (∀ k, m ≤ ‖dft x k‖ ∧ ‖dft x k‖ ≤ M) →
      (∀ k₁ k₂, ‖bispectrum y k₁ k₂ - bispectrum x k₁ k₂‖ ≤ ε) →
      ∃ s : ZMod N,
        Real.sqrt (signalNormSq (fun n => y n - cyclicShift s x n)) ≤
          bispectrumStabilityConst N m M * ε) ∧
    -- 5. Arbitrary-sparsity (K ≥ 3) blind crystallographic phase retrieval from power spectrum
    (∀ (K N : ℕ) [NeZero N] (hK : 3 ≤ K) (a : Fin K → ℕ), IsLacunary a →
      2 * a ⟨K - 1, by omega⟩ < N → ∀ (x y : ZMod N → ℝ),
      (∀ j : Fin K, 0 < x (a j : ZMod N)) →
      (∀ n : ZMod N, n ∉ Finset.univ.image (fun j : Fin K => (a j : ZMod N)) → x n = 0) →
      (∀ n : ZMod N, 0 ≤ y n) →
      (∀ n : ZMod N, a ⟨K - 1, by omega⟩ < n.val → y n = 0) →
      powerSpec (fun n => (x n : ℂ)) = powerSpec (fun n => (y n : ℂ)) →
      y = x ∨ ∀ n : ZMod N, y n = x ((a ⟨K - 1, by omega⟩ : ZMod N) - n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N _ x y
    exact ⟨powerSpec_eq_iff_autocorr_eq x y, powerSpec_cyclicConv_homometric x y⟩
  · intro N _ hN
    exact powerSpec_nonuniqueness_real hN
  · intro N _ x y hx
    exact bispectrum_global_orbit_uniqueness hx
  · intro N _ m M ε hm hM hε hsm x y hx hB
    exact bispectrum_quantitative_orbit_stability hm hM hε hsm hx hB
  · intro K N _ hK a hlac hdil x y hxp hxs hyn hyw hP
    exact lacunary_blind_nonneg_crystallographic_uniqueness hK hlac hdil hxp hxs hyn hyw hP

end MathlibExt.Analysis.InnerProductSpace.CrystallographicPhaseRetrieval
