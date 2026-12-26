/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

/-!
# High-Frequency Increasing Stability for the 3D Polynomial Nonlinear Helmholtz / Kerr Problem

We prove **explicit wavenumber-increasing `H⁻¹(Q_L)` stability** and **simultaneous inductive
uniqueness** for the 3D polynomial nonlinear Helmholtz / scalar Kerr equation
$$-\Delta u - k^2 u + \sum_{j=2}^N a_j(x)\, u^j = 0 \quad \text{in } Q_L = (-L/2, L/2]^3,
\qquad u - g \in H^1_0(Q_L)$$
directly from the **realizable weak `H¹(Q_L) ∩ C(closedBox3 L)` nonlinear Dirichlet-to-Neumann
(DtN) map** `Λ_{a,k}` at any spectral-gap wavenumber `k > 0` satisfying
$$\forall n : \mathrm{Fin}\,3 \to \mathbb{N}, \qquad
\left|\left(\frac{\pi}{L}\right)^2\big((n_0+1)^2 + (n_1+1)^2 + (n_2+1)^2\big) - k^2\right|
\ge \frac{1}{2}\left(\frac{\pi}{L}\right)^2$$
(canonically realized by the unbounded sequence `halfIntWavenumber L M = (π / L) √(M + 1/2)`
for every `M : ℕ`).

## Main Results
1. **Polynomial-in-`k` Spectral-Gap Helmholtz Resolvent (`G_k = (-Δ - k²)⁻¹`):**
   `helmGreenC`, `helmGreenCB`, `helmGreenH10`, exact weak Helmholtz identity
   `helmGreenH10_weak_helmholtz`, and `O((1 + k)²)` sup-norm resolvent bound
   `norm_helmGreenCB_le` (zero `e^{c k}` blowup!).
2. **Realizable Nonlinear Forward Problem with Full Weak `H¹` Uniqueness & Weak DtN Map:**
   Strict Banach contraction solver `exists_unique_helmPoly_fixedPoint_CB`, `H¹` realization
   `weakHelmPolySolH1`, full weak-`H¹` small-solution uniqueness
   `weakHelmPolySolH1_unique_of_weak_pde`, and realizable boundary-trace-only nonlinear DtN
   pairing `weakHelmPolyDtN` (`weakHelmPolyDtN_congr_test`, `weakHelmPolyDtN_helmholtz_test_eq`).
3. **Real Plane-Wave Hölder Regime (`‖ξ‖ ≤ (m + 1) k`) + Evanescent Helmholtz CGO Regime
   (`‖ξ‖ > (m + 1) k`):**
   - `exists_sphere_sum_eq`: inductive decomposition of every `ξ` with `‖ξ‖ ≤ M k` (`M ≥ 2`) as
     a sum of `M` sphere vectors `‖v_j‖ = k`, giving unconditional Hölder Fourier stability
     `O((1 + k)² δ^{1/(m+1)})` on the ball `‖ξ‖ ≤ (m + 1) k`.
   - `helm_fourier_cgo_bound_high_freq`: exact evanescent Helmholtz CGOs paired with `m - 1`
     real plane waves for `‖ξ‖ > (m + 1) k`.
4. **Headline Theorem 1 (`nonlinear_helmholtz_increasing_stability_3D`):**
   Uniform-in-`k` hybrid increasing `H⁻¹(Q_L)` stability directly from `weakHelmPolyDtN`:
   $$\left|\int_{Q_L} (a_m - b_m)\,\varphi\right| \le
     \left(C_1\,(1 + k)^4\,\delta^{\frac{1}{m+1}} +
       \frac{C_2}{(m + 1) k + \log(1/\delta) / (8 m (m + 2) L)}\right) \|\varphi\|_{H^1(Q_L)},$$
   with `C_1, C_2` independent of BOTH `k` and `δ` — transitioning smoothly from logarithmic
   stability at fixed `k` to Hölder stability as `k → ∞` with ZERO `e^{c k}` blowup.
5. **Headline Theorem 2 (`nonlinear_helmholtz_simultaneous_uniqueness_3D`):**
   Simultaneous inductive uniqueness `a_m = b_m` on `closedBox3 L` for ALL `2 ≤ m ≤ N` at ANY
   single spectral-gap wavenumber `k`.
6. **Headline Theorem 3 (`concrete_nonlinear_helmholtz_kerr_witness_3D`):**
   Non-vacuous 3D scalar Kerr (`N = 3`, `a_3 = slBump3D`) witness across the entire unbounded
   spectral-gap sequence `k = halfIntWavenumber 1 M` (`M : ℕ`), verifying `cornerSqTrace 1`
   solvability, full weak-`H¹` uniqueness, and genuine nonlinear DtN separation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

namespace MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

/-! ### Section 1: Spectral-Gap Helmholtz Dirichlet Green's Operator `G_k = (-Δ - k²)⁻¹` -/

/-- Spectral-gap condition for the 3D Dirichlet Helmholtz operator `-Δ - k²` on `Q_L`:
`k > 0` and every Dirichlet Laplacian eigenvalue `λ_n` is separated from `k²` by at least
`(π / L)² / 2`. -/
def IsHelmholtzSpectralGap (L k : ℝ) : Prop :=
  0 < k ∧ ∀ n : Fin 3 → ℕ, (Real.pi / L) ^ 2 / 2 ≤ |dirEig3D L n - k ^ 2|

/-- Canonical unbounded discrete sequence of spectral-gap wavenumbers on `Q_L`:
`k_M = (π / L) * √(M + 1/2)`. -/
def halfIntWavenumber (L : ℝ) (M : ℕ) : ℝ :=
  (Real.pi / L) * Real.sqrt ((M : ℝ) + 1 / 2)

lemma halfIntWavenumber_sq {L : ℝ} (M : ℕ) :
    (halfIntWavenumber L M) ^ 2 = (Real.pi / L) ^ 2 * ((M : ℝ) + 1 / 2) := by
  unfold halfIntWavenumber
  rw [mul_pow, Real.sq_sqrt (by positivity)]

lemma halfIntWavenumber_ge_sqrt {L : ℝ} (hL : 0 < L) (M : ℕ) :
    (Real.pi / L) * Real.sqrt (M : ℝ) ≤ halfIntWavenumber L M := by
  unfold halfIntWavenumber
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ?_
  exact div_nonneg Real.pi_pos.le hL.le

/-- Every half-integer wavenumber `k_M = (π / L) √(M + 1/2)` satisfies the spectral-gap condition
`IsHelmholtzSpectralGap L k_M`! -/
theorem isHelmholtzSpectralGap_halfIntWavenumber {L : ℝ} (hL : 0 < L) (M : ℕ) :
    IsHelmholtzSpectralGap L (halfIntWavenumber L M) := by
  refine ⟨?_, fun n => ?_⟩
  · unfold halfIntWavenumber
    have hpi : 0 < Real.pi / L := div_pos Real.pi_pos hL
    have hrt : 0 < Real.sqrt ((M : ℝ) + 1 / 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos hpi hrt
  · rw [halfIntWavenumber_sq]
    unfold dirEig3D
    set S : ℕ := (n 0 + 1) ^ 2 + (n 1 + 1) ^ 2 + (n 2 + 1) ^ 2
    have hS_cast : (((n 0 : ℝ) + 1) ^ 2 + ((n 1 : ℝ) + 1) ^ 2 + ((n 2 : ℝ) + 1) ^ 2) =
        (S : ℝ) := by dsimp only [S]; push_cast; ring
    rw [hS_cast, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (Real.pi / L))]
    have hhalf : (1 / 2 : ℝ) ≤ |(S : ℝ) - ((M : ℝ) + 1 / 2)| := by
      by_cases hSM : S ≤ M
      · have hle : (S : ℝ) ≤ (M : ℝ) := by exact_mod_cast hSM
        rw [abs_of_neg (by linarith)]
        linarith
      · have hge : (M : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast (show M + 1 ≤ S by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (sq_nonneg (Real.pi / L))
    linarith

lemma helmEigDiff_ne_zero {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (n : Fin 3 → ℕ) : dirEig3D L n - k ^ 2 ≠ 0 := by
  have hpos : 0 < (Real.pi / L) ^ 2 / 2 := by
    have hpi : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  exact abs_pos.mp (lt_of_lt_of_le hpos (hk.2 n))

/-- Finite cube of low Dirichlet modes covering all `n` with `dirEig3D L n < 2 * k²`. -/
def helmLowModes (L k : ℝ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.range (Nat.floor (2 * L * k / Real.pi) + 1))

lemma helmLowModes_card_le {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) :
    ((helmLowModes L k).card : ℝ) ≤ (2 * L * k / Real.pi + 1) ^ 3 := by
  unfold helmLowModes
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_range, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have hfl : (Nat.floor (2 * L * k / Real.pi) : ℝ) ≤ 2 * L * k / Real.pi :=
    Nat.floor_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

/-- Pointwise mode-split bound for `(λ_n - k²)⁻²`: high modes (`λ_n ≥ 2 k²`) are bounded by
`4 λ_n⁻²` and the finitely many low modes (`n ∈ helmLowModes L k`) are bounded by
`4 (L / π)⁴`. -/
lemma inv_helmEig_sq_le_split {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (n : Fin 3 → ℕ) :
    (dirEig3D L n - k ^ 2)⁻¹ ^ 2 ≤
      4 * (dirEig3D L n)⁻¹ ^ 2 + (if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else 0) := by
  have hgap := hk.2 n
  have hpi : 0 < Real.pi / L := div_pos Real.pi_pos hL
  by_cases hhi : 2 * k ^ 2 ≤ dirEig3D L n
  · have hdiff : dirEig3D L n / 2 ≤ dirEig3D L n - k ^ 2 := by linarith
    have hlam_pos : 0 < dirEig3D L n := dirEig3D_pos hL n
    have hinv : (dirEig3D L n - k ^ 2)⁻¹ ≤ 2 * (dirEig3D L n)⁻¹ := by
      have h1 := inv_anti₀ (by positivity : 0 < dirEig3D L n / 2) hdiff
      rwa [inv_div, div_eq_mul_inv] at h1
    have hsq : (dirEig3D L n - k ^ 2)⁻¹ ^ 2 ≤ 4 * (dirEig3D L n)⁻¹ ^ 2 := by
      have hnn : 0 ≤ (dirEig3D L n - k ^ 2)⁻¹ := inv_nonneg.mpr (by linarith)
      have h2 := pow_le_pow_left₀ hnn hinv 2
      rw [mul_pow] at h2
      linarith
    have hite_nn : 0 ≤ (if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) := by
      split_ifs <;> positivity
    linarith
  · push Not at hhi
    have hmem : n ∈ helmLowModes L k := by
      unfold helmLowModes
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hcoord_sq : (Real.pi / L) ^ 2 * ((n i : ℝ) + 1) ^ 2 ≤ dirEig3D L n := by
        unfold dirEig3D
        have hsum : ((n i : ℝ) + 1) ^ 2 ≤
            ((n 0 : ℝ) + 1) ^ 2 + ((n 1 : ℝ) + 1) ^ 2 + ((n 2 : ℝ) + 1) ^ 2 := by
          match i with
          | 0 => linarith [sq_nonneg ((n 1 : ℝ) + 1), sq_nonneg ((n 2 : ℝ) + 1)]
          | 1 => linarith [sq_nonneg ((n 0 : ℝ) + 1), sq_nonneg ((n 2 : ℝ) + 1)]
          | 2 => linarith [sq_nonneg ((n 0 : ℝ) + 1), sq_nonneg ((n 1 : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      have hlt_sq : ((Real.pi / L) * ((n i : ℝ) + 1)) ^ 2 < (2 * k) ^ 2 := by
        rw [mul_pow]
        have hk2 : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by nlinarith [hk.1]
        linarith
      have hlt : (Real.pi / L) * ((n i : ℝ) + 1) < 2 * k := by
        have hnn1 : 0 ≤ (Real.pi / L) * ((n i : ℝ) + 1) := by positivity
        have hnn2 : 0 ≤ 2 * k := by linarith [hk.1]
        nlinarith
      have hni : (n i : ℝ) < 2 * L * k / Real.pi := by
        have h1 : (n i : ℝ) + 1 < 2 * L * k / Real.pi := by
          rw [lt_div_iff₀ Real.pi_pos]
          have h2 : (Real.pi / L) * ((n i : ℝ) + 1) * L < 2 * k * L :=
            mul_lt_mul_of_pos_right hlt hL
          have h3 : (Real.pi / L) * ((n i : ℝ) + 1) * L = ((n i : ℝ) + 1) * Real.pi := by
            field_simp [hL.ne']
          linarith
        linarith
      have hlt_fl : (n i : ℝ) < (Nat.floor (2 * L * k / Real.pi) : ℝ) + 1 :=
        hni.trans (Nat.lt_floor_add_one _)
      exact_mod_cast hlt_fl
    simp only [hmem, ↓reduceIte]
    have hinv : (|dirEig3D L n - k ^ 2|)⁻¹ ≤ 2 * (L / Real.pi) ^ 2 := by
      have h1 := inv_anti₀ (by positivity : 0 < (Real.pi / L) ^ 2 / 2) hgap
      refine h1.trans_eq ?_
      field_simp [hL.ne', Real.pi_pos.ne']
    have hsq : (dirEig3D L n - k ^ 2)⁻¹ ^ 2 ≤ 4 * (L / Real.pi) ^ 4 := by
      have h1 : (dirEig3D L n - k ^ 2)⁻¹ ^ 2 = (|dirEig3D L n - k ^ 2|)⁻¹ ^ 2 := by
        rw [inv_pow, inv_pow, sq_abs]
      rw [h1]
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv 2
      refine h2.trans_eq (by ring)
    have hnn : 0 ≤ 4 * (dirEig3D L n)⁻¹ ^ 2 := by positivity
    linarith

/-- 3D summability of `(λ_n - k²)⁻²` at every spectral-gap wavenumber `k`. -/
theorem summable_inv_helmEig_sq {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) :
    Summable (fun n : Fin 3 → ℕ => (dirEig3D L n - k ^ 2)⁻¹ ^ 2) := by
  have h1 : Summable (fun n : Fin 3 → ℕ => 4 * (dirEig3D L n)⁻¹ ^ 2) :=
    (summable_inv_dirEig3D_sq hL).mul_left 4
  have h2 : Summable (fun n : Fin 3 → ℕ =>
      if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := helmLowModes L k) fun n hn => by simp [hn]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (inv_helmEig_sq_le_split hL hk) (h1.add h2)

lemma tsum_inv_helmEig_sq_le {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) :
    ∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2 ≤
      4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) +
        4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3 := by
  have h1 : Summable (fun n : Fin 3 → ℕ => 4 * (dirEig3D L n)⁻¹ ^ 2) :=
    (summable_inv_dirEig3D_sq hL).mul_left 4
  have h2 : Summable (fun n : Fin 3 → ℕ =>
      if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := helmLowModes L k) fun n hn => by simp [hn]
  have hle := Summable.tsum_le_tsum (inv_helmEig_sq_le_split hL hk)
    (summable_inv_helmEig_sq hL hk) (h1.add h2)
  have h2_eq : ∑' n : Fin 3 → ℕ,
        (if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) =
      ∑ n ∈ helmLowModes L k,
        (if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) :=
    tsum_eq_sum fun n hn => by simp [hn]
  rw [Summable.tsum_add h1 h2, tsum_mul_left, h2_eq] at hle
  have hfin : ∑ n ∈ helmLowModes L k,
      (if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) ≤
      4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3 := by
    have heq : ∑ n ∈ helmLowModes L k,
        (if n ∈ helmLowModes L k then 4 * (L / Real.pi) ^ 4 else (0 : ℝ)) =
        ((helmLowModes L k).card : ℝ) * (4 * (L / Real.pi) ^ 4) := by
      rw [Finset.sum_congr rfl (g := fun _ => 4 * (L / Real.pi) ^ 4) fun n hn => by simp [hn],
        Finset.sum_const, nsmul_eq_mul]
    rw [heq, mul_comm (4 * (L / Real.pi) ^ 4)]
    exact mul_le_mul_of_nonneg_right (helmLowModes_card_le hL hk.1.le) (by positivity)
  linarith

/-- Explicit polynomial-in-`k` `L² → L^∞` constant for `G_k = (-Δ - k²)⁻¹` (`O((1 + k)²)`). -/
def helmGreenLinfConst (L k : ℝ) : ℝ :=
  2 * dirGreenLinfConst L +
    Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2)

lemma helmGreenLinfConst_nonneg (L : ℝ) {k : ℝ} (_hk : 0 ≤ k) : 0 ≤ helmGreenLinfConst L k := by
  unfold helmGreenLinfConst
  have h1 := dirGreenLinfConst_nonneg L
  have h2 : 0 ≤ Real.sqrt (2 / L) ^ 3 := by positivity
  have h3 : 0 ≤ 2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 := by positivity
  linarith [mul_nonneg h2 h3]

/-- Explicit `C(closedBox3 L) → C(closedBox3 L)` operator-norm bound for `G_k`:
`helmGreenSupConst L k := helmGreenLinfConst L k * √(L³)` (`O((1 + k)²)`). -/
def helmGreenSupConst (L k : ℝ) : ℝ :=
  helmGreenLinfConst L k * Real.sqrt (L ^ 3)

lemma helmGreenSupConst_nonneg (L : ℝ) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ helmGreenSupConst L k :=
  mul_nonneg (helmGreenLinfConst_nonneg L hk) (Real.sqrt_nonneg _)

/-- `k`-independent polynomial prefactor for
`helmGreenSupConst L k ≤ helmGreenPolyCoeff L * (1 + k)²`. -/
def helmGreenPolyCoeff (L : ℝ) : ℝ :=
  (2 * dirGreenLinfConst L +
    Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2) *
    Real.sqrt (L ^ 3)

lemma helmGreenPolyCoeff_nonneg (L : ℝ) : 0 ≤ helmGreenPolyCoeff L := by
  unfold helmGreenPolyCoeff
  have h1 := dirGreenLinfConst_nonneg L
  positivity

lemma helmGreenSupConst_le_poly {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) :
    helmGreenSupConst L k ≤ helmGreenPolyCoeff L * (1 + k) ^ 2 := by
  unfold helmGreenSupConst helmGreenLinfConst helmGreenPolyCoeff
  have h1k : (1 : ℝ) ≤ (1 + k) ^ 2 := by nlinarith
  have hlin : 2 * L * k / Real.pi + 1 ≤ max (2 * L / Real.pi) 1 * (1 + k) := by
    have ha : 2 * L / Real.pi ≤ max (2 * L / Real.pi) 1 := le_max_left _ _
    have hb : (1 : ℝ) ≤ max (2 * L / Real.pi) 1 := le_max_right _ _
    have h1 : 2 * L * k / Real.pi = (2 * L / Real.pi) * k := by ring
    rw [h1, mul_add, mul_one]
    linarith [mul_le_mul_of_nonneg_right ha hk]
  have hsq : (2 * L * k / Real.pi + 1) ^ 2 ≤ (max (2 * L / Real.pi) 1) ^ 2 * (1 + k) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlin 2
  have hpart1 : 2 * dirGreenLinfConst L ≤ 2 * dirGreenLinfConst L * (1 + k) ^ 2 := by
    have hnn := dirGreenLinfConst_nonneg L
    nlinarith
  have hpart2 : Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ≤
      Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2 *
        (1 + k) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) by positivity)
    linarith
  have hsum : 2 * dirGreenLinfConst L +
        Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ≤
      (2 * dirGreenLinfConst L +
        Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2) *
        (1 + k) ^ 2 := by linarith
  have hmul_rt := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg (L ^ 3))
  linarith

/-- **Exact 3D Spectral-Gap Helmholtz Dirichlet Green's Operator (`C(closedBox3 L)` realization):**
`(G_k f)(x) = ∑'_{n : Fin 3 → ℕ} (dirSineCoeff L f n / (dirEig3D L n - k²)) * dirSine3D L n x`. -/
def helmGreenC (L k : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x

lemma summable_abs_dirSineCoeff_div_helmEig {L k : ℝ} (hL : 0 < L)
    (hk : IsHelmholtzSpectralGap L k) {f : R3 → ℝ} (hf : Continuous f) :
    Summable (fun n : Fin 3 → ℕ => |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)|) := by
  have h1 : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L f n ^ 2) :=
    (dirSine3D_bessel hL hf).summable
  have h2 : Summable (fun n : Fin 3 → ℕ => (dirEig3D L n - k ^ 2)⁻¹ ^ 2) :=
    summable_inv_helmEig_sq hL hk
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((h1.add h2).mul_left (1 / 2 : ℝ))
  rw [div_eq_mul_inv, abs_mul, abs_inv]
  have hsq : 0 ≤ (|dirSineCoeff L f n| - |dirEig3D L n - k ^ 2|⁻¹) ^ 2 := sq_nonneg _
  have hinv_sq : |dirEig3D L n - k ^ 2|⁻¹ ^ 2 = (dirEig3D L n - k ^ 2)⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow, sq_abs]
  nlinarith [sq_abs (dirSineCoeff L f n), hsq, hinv_sq]

/-- Continuity of `helmGreenC L k f` on all of `R3` via the Weierstrass M-test. -/
theorem continuous_helmGreenC {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f : R3 → ℝ} (hf : Continuous f) : Continuous (helmGreenC L k f) := by
  unfold helmGreenC
  refine continuous_tsum
    (fun n => continuous_const.mul (dirSine3D_contDiff L n).continuous)
    ((summable_abs_dirSineCoeff_div_helmEig hL hk hf).mul_right (Real.sqrt (2 / L) ^ 3))
    (fun n x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)

/-- Exact zero Dirichlet boundary condition `VanishesBoxBdryR L (helmGreenC L k f)`. -/
theorem helmGreenC_vanishesBoxBdry {L k : ℝ} (hL : 0 < L) (f : R3 → ℝ) :
    VanishesBoxBdryR L (helmGreenC L k f) := by
  intro j y hy
  constructor <;>
    · unfold helmGreenC
      have h0 : ∀ n : Fin 3 → ℕ,
          (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) *
            dirSine3D L n (boxPoint b3 j (L / 2) y) = 0 := fun n => by
        rw [(dirSine3D_vanishesBoxBdry hL n j y hy).1, mul_zero]
      have h0' : ∀ n : Fin 3 → ℕ,
          (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) *
            dirSine3D L n (boxPoint b3 j (-L / 2) y) = 0 := fun n => by
        rw [(dirSine3D_vanishesBoxBdry hL n j y hy).2, mul_zero]
      simp [h0, h0']

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- **Polynomial-in-`k` `L²(Q_L) → L^∞(R3)` Bound for the Spectral-Gap Helmholtz Green's Operator:**
`|helmGreenC L k f x| ≤ helmGreenLinfConst L k * √(∫_{Q_L} f²)` (ZERO `e^{c k}` blowup!). -/
theorem abs_helmGreenC_le {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f : R3 → ℝ} (hf : Continuous f) (x : R3) :
    |helmGreenC L k f x| ≤
      helmGreenLinfConst L k * Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := by
  unfold helmGreenC
  have hsum_maj :=
    (summable_abs_dirSineCoeff_div_helmEig hL hk hf).mul_right (Real.sqrt (2 / L) ^ 3)
  have habs_le : |∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) *
      dirSine3D L n x| ≤
      Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)| := by
    have hbd_n : ∀ n : Fin 3 → ℕ,
        |(dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| ≤
          |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)| * Real.sqrt (2 / L) ^ 3 := fun n => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
    have h1 : |∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) *
        dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ, |(dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| := by
      have h := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by rw [Real.norm_eq_abs]; exact hbd_n n) hsum_maj)
      simpa only [Real.norm_eq_abs] using h
    have h2 : ∑' n : Fin 3 → ℕ, |(dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)| * Real.sqrt (2 / L) ^ 3 :=
      Summable.tsum_le_tsum hbd_n
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd_n hsum_maj) hsum_maj
    rw [tsum_mul_right, mul_comm _ (Real.sqrt (2 / L) ^ 3)] at h2
    exact h1.trans h2
  -- Discrete Cauchy-Schwarz on `∑' n, |c_n| * |λ_n - k²|⁻¹`:
  have hcs : ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)| ≤
      Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) *
        Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := by
    set A := ∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2
    set B := ∫ y in boxSetND b3 L, f y ^ 2
    have hA_nn : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
    have hB_nn : 0 ≤ B := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
    have hB_eq : ∑' n : Fin 3 → ℕ, dirSineCoeff L f n ^ 2 = B := (dirSine3D_bessel hL hf).tsum_eq
    have hsum_A := summable_inv_helmEig_sq hL hk
    have hsum_B := (dirSine3D_bessel hL hf).summable
    have hterm_eq : ∀ n : Fin 3 → ℕ,
        |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)| =
          |dirSineCoeff L f n| * |dirEig3D L n - k ^ 2|⁻¹ := fun n => by
      rw [div_eq_mul_inv, abs_mul, abs_inv]
    simp_rw [hterm_eq]
    by_cases hB0 : B = 0
    · have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L f n = 0 := fun n => by
        have hle := hsum_B.le_tsum n (fun _ _ => sq_nonneg _)
        rw [hB_eq, hB0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [hc0, hB0]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hA_pos : 0 < A := by
        have h0 := hsum_A.le_tsum (fun _ => 0) (fun _ _ => sq_nonneg _)
        have hne := helmEigDiff_ne_zero hL hk (fun _ => 0)
        have hp : 0 < (dirEig3D L (fun _ => 0) - k ^ 2)⁻¹ ^ 2 := by positivity
        linarith
      set t : ℝ := Real.sqrt (A / B)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
      have hpw : ∀ n : Fin 3 → ℕ, |dirSineCoeff L f n| * |dirEig3D L n - k ^ 2|⁻¹ ≤
          (t / 2) * dirSineCoeff L f n ^ 2 + (1 / (2 * t)) * (dirEig3D L n - k ^ 2)⁻¹ ^ 2 := by
        intro n
        have hsq : 0 ≤ (t * |dirSineCoeff L f n| - |dirEig3D L n - k ^ 2|⁻¹) ^ 2 / (2 * t) := by
          positivity
        have hinv_sq : |dirEig3D L n - k ^ 2|⁻¹ ^ 2 = (dirEig3D L n - k ^ 2)⁻¹ ^ 2 := by
          rw [inv_pow, inv_pow, sq_abs]
        have hexp : (t * |dirSineCoeff L f n| - |dirEig3D L n - k ^ 2|⁻¹) ^ 2 / (2 * t) =
            (t / 2) * dirSineCoeff L f n ^ 2 + (1 / (2 * t)) * (dirEig3D L n - k ^ 2)⁻¹ ^ 2 -
              |dirSineCoeff L f n| * |dirEig3D L n - k ^ 2|⁻¹ := by
          rw [sub_sq, mul_pow, sq_abs, hinv_sq]; field_simp [ht_pos.ne']; ring
        linarith
      have hle := Summable.tsum_le_tsum hpw
        ((summable_abs_dirSineCoeff_div_helmEig hL hk hf).congr hterm_eq)
        ((hsum_B.mul_left (t / 2)).add (hsum_A.mul_left (1 / (2 * t))))
      rw [Summable.tsum_add (hsum_B.mul_left _) (hsum_A.mul_left _),
        tsum_mul_left, tsum_mul_left, hB_eq] at hle
      have hval : (t / 2) * B + (1 / (2 * t)) * A = Real.sqrt A * Real.sqrt B := by
        have ht_sq : t ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA_nn hB_nn)
        have h1 : (t / 2) * B + (1 / (2 * t)) * A = (t ^ 2 * B + A) / (2 * t) := by
          field_simp [ht_pos.ne']
        rw [h1, ht_sq, div_mul_cancel₀ _ hB_pos.ne']
        have h2 : (A + A) / (2 * t) = A / t := by field_simp [ht_pos.ne']; ring
        rw [h2]
        dsimp only [t]
        rw [Real.sqrt_div hA_nn]
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_nn
        have hrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        rw [div_div_eq_mul_div, div_eq_iff hrtA]
        linear_combination Real.sqrt B * hsqA.symm
      linarith
  -- Bound `√(∑' (λ_n - k²)⁻²)` by the polynomial-in-`k` constant:
  have hrt_le : Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) ≤
      helmGreenLinfConst L k := by
    have hsplit := tsum_inv_helmEig_sq_le hL hk
    have hA1_nn : 0 ≤ 4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
    have hA2_nn : 0 ≤ 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3 := by
      have hk0 := hk.1.le; positivity
    have hrt1 : Real.sqrt (4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2)) =
        2 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrt2 : Real.sqrt (4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3) ≤
        2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ 2 * L * k / Real.pi + 1 := by
        have hk0 := hk.1.le; linarith [show (0 : ℝ) ≤ 2 * L * k / Real.pi by positivity]
      have hpow34 : (2 * L * k / Real.pi + 1) ^ 3 ≤ (2 * L * k / Real.pi + 1) ^ 4 :=
        pow_le_pow_right₀ hge1 (by norm_num)
      have hle_sq : 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3 ≤
          (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2 := by
        calc 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3
            ≤ 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 4 :=
              mul_le_mul_of_nonneg_left hpow34 (by positivity)
          _ = (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2 := by ring
      calc Real.sqrt (4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3)
          ≤ Real.sqrt ((2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt hle_sq
        _ = 2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 :=
            Real.sqrt_sq (by positivity)
    have hsum_rt : Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) ≤
        2 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) +
          2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 := by
      calc Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2)
          ≤ Real.sqrt (4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) +
              4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3) := Real.sqrt_le_sqrt hsplit
        _ ≤ Real.sqrt (4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2)) +
              Real.sqrt (4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3) :=
            sqrt_add_le_sqrt_add_sqrt hA1_nn hA2_nn
        _ ≤ _ := by rw [hrt1]; linarith
    unfold helmGreenLinfConst dirGreenLinfConst
    have hmul := mul_le_mul_of_nonneg_left hsum_rt (by positivity : 0 ≤ Real.sqrt (2 / L) ^ 3)
    linarith
  calc |∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x|
      ≤ Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ,
          |dirSineCoeff L f n / (dirEig3D L n - k ^ 2)| := habs_le
    _ ≤ Real.sqrt (2 / L) ^ 3 *
          (Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) *
            Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2)) *
          Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := by ring
    _ ≤ helmGreenLinfConst L k * Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) :=
        mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)

lemma helmGreenC_add {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (x : R3) :
    helmGreenC L k (fun y => f y + g y) x = helmGreenC L k f x + helmGreenC L k g x := by
  unfold helmGreenC
  have hsum : ∀ (h : R3 → ℝ), Continuous h →
      Summable (fun n : Fin 3 → ℕ =>
        (dirSineCoeff L h n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) :=
    fun h hh => Summable.of_norm_bounded
      ((summable_abs_dirSineCoeff_div_helmEig hL hk hh).mul_right (Real.sqrt (2 / L) ^ 3))
      (fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _))
  have hc_add : ∀ n : Fin 3 → ℕ,
      dirSineCoeff L (fun y => f y + g y) n = dirSineCoeff L f n + dirSineCoeff L g n := fun n => by
    unfold dirSineCoeff
    have hfn : (fun y : R3 => (f y + g y) * dirSine3D L n y) =
        fun y => f y * dirSine3D L n y + g y * dirSine3D L n y := funext fun y => add_mul _ _ _
    rw [hfn, integral_add
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun y => f y * dirSine3D L n y)
        (hf.mul (dirSine3D_contDiff L n).continuous))
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun y => g y * dirSine3D L n y)
        (hg.mul (dirSine3D_contDiff L n).continuous))]
  have hterm : (fun n : Fin 3 → ℕ =>
      (dirSineCoeff L (fun y => f y + g y) n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) =
      fun n => (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x +
        (dirSineCoeff L g n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x := funext fun n => by
    rw [hc_add n]; ring
  rw [hterm, Summable.tsum_add (hsum f hf) (hsum g hg)]

lemma helmGreenC_sub {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (x : R3) :
    helmGreenC L k (fun y => f y - g y) x = helmGreenC L k f x - helmGreenC L k g x := by
  have hneg : ∀ y, f y - g y = f y + (-g y) := fun y => sub_eq_add_neg _ _
  have hneg_g : helmGreenC L k (fun y => -g y) x = -helmGreenC L k g x := by
    unfold helmGreenC
    have hc : ∀ n : Fin 3 → ℕ, dirSineCoeff L (fun y => -g y) n = -dirSineCoeff L g n := fun n => by
      unfold dirSineCoeff; simp_rw [neg_mul]; exact integral_neg _
    simp_rw [hc, neg_div, neg_mul, tsum_neg]
  simp_rw [hneg]
  have hgn : Continuous (fun y => -g y) := hg.neg
  rw [helmGreenC_add hL hk hf hgn x, hneg_g, sub_eq_add_neg]

lemma helmGreenC_smul {L k : ℝ} (c : ℝ) (f : R3 → ℝ) (x : R3) :
    helmGreenC L k (fun y => c * f y) x = c * helmGreenC L k f x := by
  unfold helmGreenC
  have hc : ∀ n : Fin 3 → ℕ, dirSineCoeff L (fun y => c * f y) n = c * dirSineCoeff L f n :=
    fun n => by unfold dirSineCoeff; simp_rw [mul_assoc]; exact integral_const_mul c _
  have hfn : (fun n : Fin 3 → ℕ =>
      (dirSineCoeff L (fun y => c * f y) n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) =
      fun n => c * ((dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) :=
    funext fun n => by rw [hc n]; ring
  rw [hfn, tsum_mul_left]

/-- Restriction of `helmGreenC L k f` to `C(closedBox3 L, ℝ)`. -/
def helmGreenCB {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : R3 → ℝ) (hf : Continuous f) : C(closedBox3 L, ℝ) :=
  ⟨fun x => helmGreenC L k f x.1, (continuous_helmGreenC hL hk hf).comp continuous_subtype_val⟩

/-- Sup-norm bound on `helmGreenCB`: `‖G_k f‖_∞ ≤ helmGreenSupConst L k * M`. -/
lemma norm_helmGreenCB_le {L k M : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hM : 0 ≤ M)
    {f : R3 → ℝ} (hf : Continuous f) (hfb : ∀ x ∈ closedBox3 L, |f x| ≤ M) :
    ‖helmGreenCB hL hk f hf‖ ≤ helmGreenSupConst L k * M := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (helmGreenSupConst_nonneg L hk.1.le) hM)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  have h1 := abs_helmGreenC_le hL hk hf x.1
  have hL2 : ∫ y in boxSetND b3 L, f y ^ 2 ≤ L ^ 3 * M ^ 2 := by
    have hle := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun y => f y ^ 2) (hf.pow 2))
      (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
      (measurableSet_boxSetND b3 L)
      (fun y hy => by
        have h := hfb y (boxSetND_subset_closedBox3 L hy)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at hsq)
    have hvol : ∫ _y in boxSetND b3 L, M ^ 2 = L ^ 3 * M ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    linarith
  have hrt : Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) ≤ Real.sqrt (L ^ 3) * M := by
    calc Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2)
        ≤ Real.sqrt (L ^ 3 * M ^ 2) := Real.sqrt_le_sqrt hL2
      _ = Real.sqrt (L ^ 3) * Real.sqrt (M ^ 2) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (L ^ 3) * M := by rw [Real.sqrt_sq hM]
  unfold helmGreenSupConst
  calc |helmGreenC L k f x.1|
      ≤ helmGreenLinfConst L k * Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := h1
    _ ≤ helmGreenLinfConst L k * (Real.sqrt (L ^ 3) * M) :=
        mul_le_mul_of_nonneg_left hrt (helmGreenLinfConst_nonneg L hk.1.le)
    _ = _ := by ring

private lemma helm_norm_finset_sum_sq_of_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (v : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
    have hinner : ⟪v a, ∑ i ∈ s, v i⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi => horth a i (fun heq => ha (heq ▸ hi))
    rw [hinner]; ring

private lemma helm_summable_of_orth_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (v : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) (hsq : Summable (fun i => ‖v i‖ ^ 2)) :
    Summable v := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2 / 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have hsum_nn : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ i ∈ t, ‖v i‖ ^ 2 < ε ^ 2 / 2 := by
    have h := hs t ht; rwa [Real.norm_eq_abs, abs_of_nonneg hsum_nn] at h
  have hnorm_sq : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by
    rw [helm_norm_finset_sum_sq_of_orth v horth t]; linarith
  nlinarith [norm_nonneg (∑ i ∈ t, v i)]

/-- **Weak `H¹₀(Q_L)` Spectral-Gap Helmholtz Green's Operator `helmGreenH10 hL k f`:**
Orthogonal `H¹₀`-convergent Dirichlet sine series
`∑' n, (c_n(f) / (λ_n - k²)) • dirSineH10 hL n`. -/
def helmGreenH10 {L : ℝ} (hL : 0 < L) (k : ℝ) (f : R3 → ℝ) : H10Box3 L hL :=
  ∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n

/-- `H¹₀`-convergence of the orthogonal series defining `helmGreenH10 hL k f`. -/
theorem hasSum_helmGreenH10 {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f : R3 → ℝ} (hf : Continuous f) :
    HasSum (fun n : Fin 3 → ℕ => (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n)
      (helmGreenH10 hL k f) := by
  have : CompleteSpace (H10Box3 L hL) := (isClosed_H10Box3 L hL).completeSpace_coe
  have hsum : Summable (fun n : Fin 3 → ℕ =>
      (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n) := by
    refine helm_summable_of_orth_sq _ (fun n m hnm => ?_) ?_
    · rw [inner_smul_left, inner_smul_right, inner_dirSineH10 hL n m]; simp [hnm]
    · set lam0 : ℝ := 3 * (Real.pi / L) ^ 2
      have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
      have hlam_ge : ∀ n : Fin 3 → ℕ, lam0 ≤ dirEig3D L n := fun n => by
        unfold dirEig3D; dsimp only [lam0]
        have h0 : (1 : ℝ) ≤ ((n 0 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 0)]
        have h1 : (1 : ℝ) ≤ ((n 1 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 1)]
        have h2 : (1 : ℝ) ≤ ((n 2 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 2)]
        nlinarith [sq_nonneg (Real.pi / L)]
      set C_k : ℝ := 4 * (lam0⁻¹ + 1) * lam0⁻¹ + 4 * (L / Real.pi) ^ 4 * (1 + 2 * k ^ 2)
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((dirSine3D_bessel hL hf).summable.mul_left C_k)
      have hnorm_sq : ‖(dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n‖ ^ 2 =
          ((1 + dirEig3D L n) / (dirEig3D L n - k ^ 2) ^ 2) * dirSineCoeff L f n ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          inner_dirSineH10 hL n n]
        simp only [↓reduceIte]
        have hne := helmEigDiff_ne_zero hL hk n
        field_simp [hne]
      rw [hnorm_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hhi : 2 * k ^ 2 ≤ dirEig3D L n
      · have hlam_pos : 0 < dirEig3D L n := dirEig3D_pos hL n
        have hdiff : dirEig3D L n / 2 ≤ dirEig3D L n - k ^ 2 := by linarith
        have hsq_ge : (dirEig3D L n) ^ 2 / 4 ≤ (dirEig3D L n - k ^ 2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hdiff 2
          linarith [show (dirEig3D L n / 2) ^ 2 = (dirEig3D L n) ^ 2 / 4 by ring]
        have h1 : (1 + dirEig3D L n) / (dirEig3D L n - k ^ 2) ^ 2 ≤
            4 * ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ := by
          have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 + dirEig3D L n)
            (by positivity : 0 < (dirEig3D L n) ^ 2 / 4) hsq_ge
          refine hdiv.trans_eq ?_
          field_simp [hlam_pos.ne']
        have hinv_le : (dirEig3D L n)⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos (hlam_ge n)
        have hprod : ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ ≤ (lam0⁻¹ + 1) * lam0⁻¹ :=
          mul_le_mul (by linarith) hinv_le (inv_nonneg.mpr hlam_pos.le) (by positivity)
        have hnn2 : 0 ≤ 4 * (L / Real.pi) ^ 4 * (1 + 2 * k ^ 2) := by positivity
        dsimp only [C_k]
        linarith
      · push Not at hhi
        have hgap := hk.2 n
        have hpi : 0 < Real.pi / L := div_pos Real.pi_pos hL
        have hsq_ge : ((Real.pi / L) ^ 2 / 2) ^ 2 ≤ (dirEig3D L n - k ^ 2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hgap 2
          rwa [sq_abs] at h1
        have hnum : 1 + dirEig3D L n ≤ 1 + 2 * k ^ 2 := by linarith
        have h1 : (1 + dirEig3D L n) / (dirEig3D L n - k ^ 2) ^ 2 ≤
            (1 + 2 * k ^ 2) / ((Real.pi / L) ^ 2 / 2) ^ 2 := by
          calc (1 + dirEig3D L n) / (dirEig3D L n - k ^ 2) ^ 2
              ≤ (1 + 2 * k ^ 2) / (dirEig3D L n - k ^ 2) ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ ≤ (1 + 2 * k ^ 2) / ((Real.pi / L) ^ 2 / 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
        have heq : (1 + 2 * k ^ 2) / ((Real.pi / L) ^ 2 / 2) ^ 2 =
            4 * (L / Real.pi) ^ 4 * (1 + 2 * k ^ 2) := by
          field_simp [hL.ne', Real.pi_pos.ne']; ring
        have hnn1 : 0 ≤ 4 * (lam0⁻¹ + 1) * lam0⁻¹ := by positivity
        dsimp only [C_k]; linarith
  exact hsum.hasSum

/-- **Exact Weak Helmholtz Identity on ALL of `H10Box3 L hL`:**
For every continuous `f : R3 → ℝ` and every `φ ∈ H10Box3 L hL`,
`⟪∇(G_k f), ∇φ⟫ - k² ⟪G_k f, φ⟫ = ⟪f, φ⟫`! -/
theorem helmGreenH10_weak_helmholtz {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f : R3 → ℝ} (hf : Continuous f) (φ : H10Box3 L hL) :
    ⟪h1GradLp L (helmGreenH10 hL k f).1, h1GradLp L φ.1⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (helmGreenH10 hL k f).1, h1ValLp L φ.1⟫_ℝ =
      ⟪(memLp_two_μBox3_of_continuous L hf).toLp f, h1ValLp L φ.1⟫_ℝ := by
  let u : H1Box3 L := (helmGreenH10 hL k f).1
  let fLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hf).toLp f
  have hclosed : IsClosed {w : H1Box3 L |
      ⟪h1GradLp L u, h1GradLp L w⟫_ℝ - k ^ 2 * ⟪h1ValLp L u, h1ValLp L w⟫_ℝ =
        ⟪fLp, h1ValLp L w⟫_ℝ} :=
    isClosed_eq
      ((continuous_const.inner (h1GradLp L).continuous).sub
        (continuous_const.mul (continuous_const.inner (h1ValLp L).continuous)))
      (continuous_const.inner (h1ValLp L).continuous)
  exact H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    let T1 : H10Box3 L hL →L[ℝ] ℝ :=
      (innerSL ℝ (h1GradLp L (embH1 L hL ψ hψ1))).comp
        ((h1GradLp L).comp (H10Box3 L hL).subtypeL)
    let T2 : H10Box3 L hL →L[ℝ] ℝ :=
      (innerSL ℝ (h1ValLp L (embH1 L hL ψ hψ1))).comp
        ((h1ValLp L).comp (H10Box3 L hL).subtypeL)
    let T : H10Box3 L hL →L[ℝ] ℝ := T1 - k ^ 2 • T2
    have hsum_T := (hasSum_helmGreenH10 hL hk hf).mapL T
    have hT_eq : T (helmGreenH10 hL k f) =
        ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ -
          k ^ 2 * ⟪h1ValLp L u, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ := by
      simp only [T, T1, T2, u, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (h1GradLp L u), real_inner_comm (h1ValLp L u)]
    have hval_n : ∀ n : Fin 3 → ℕ,
        ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ =
          dirSineCoeff L ψ n := fun n => by
      rw [MeasureTheory.L2.inner_def]
      unfold dirSineCoeff
      refine integral_congr_ae ?_
      filter_upwards [h1ValLp_embH1_coeFn L hL (dirSine3D L n)
          ((dirSine3D_contDiff L n).of_le (by simp)),
        h1ValLp_embH1_coeFn L hL ψ hψ1] with x h1 h2
      dsimp only [dirSineH10]
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
    have hterm : ∀ n : Fin 3 → ℕ,
        dirSineCoeff L f n * dirSineCoeff L ψ n =
          T ((dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n) := fun n => by
      rw [map_smul, smul_eq_mul]
      simp only [T, T1, T2, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (h1GradLp L (dirSineH10 hL n).1),
        real_inner_comm (h1ValLp L (dirSineH10 hL n).1), hval_n n]
      dsimp only [dirSineH10]
      rw [grad_inner_dirSine3D_eq hL n hψ1 hψ_bdry]
      have hne := helmEigDiff_ne_zero hL hk n
      field_simp [hne]
    have hsum_parseval := dirSine3D_parseval hL hf hψ.continuous
    have hlhs_eq : ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ -
        k ^ 2 * ⟪h1ValLp L u, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        ∫ x in boxSetND b3 L, f x * ψ x := by
      rw [← hT_eq]
      exact (hsum_T.congr_fun hterm).unique hsum_parseval
    have hrhs_eq : ⟪fLp, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ = ∫ x in boxSetND b3 L, f x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
        h1ValLp_embH1_coeFn L hL ψ hψ1] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlhs_eq, hrhs_eq]) φ.1 φ.2

/-- Exact a.e. identification between `h1ValLp L (helmGreenH10 hL k f).1` and `helmGreenC L k f`. -/
theorem h1ValLp_helmGreenH10_eq {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {f : R3 → ℝ} (hf : Continuous f) :
    h1ValLp L (helmGreenH10 hL k f).1 =
      (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf)).toLp
        (helmGreenC L k f) := by
  let gLp : Lp ℝ 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf)).toLp (helmGreenC L k f)
  let V : H10Box3 L hL →L[ℝ] Lp ℝ 2 (μBox3 L) := (h1ValLp L).comp (H10Box3 L hL).subtypeL
  have hsum1 : HasSum
      (fun n : Fin 3 → ℕ => (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
        h1ValLp L (dirSineH10 hL n).1)
      (h1ValLp L (helmGreenH10 hL k f).1) := by
    have h := (hasSum_helmGreenH10 hL hk hf).mapL V
    exact h.congr_fun fun n => by simp [V]
  have hsum2 : HasSum
      (fun n : Fin 3 → ℕ => (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
        h1ValLp L (dirSineH10 hL n).1) gLp := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hmaj :=
      (summable_abs_dirSineCoeff_div_helmEig hL hk hf).mul_right (Real.sqrt (2 / L) ^ 3)
    have hvol_pos : 0 < Real.sqrt (L ^ 3) := Real.sqrt_pos.mpr (pow_pos hL 3)
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hmaj) (ε / (2 * Real.sqrt (L ^ 3)))
      (by positivity)
    refine ⟨s₀, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hpw : ∀ x : R3,
        |(∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) -
          helmGreenC L k f x| ≤ ε / (2 * Real.sqrt (L ^ 3)) := fun x => by
      have hsumm_x : Summable (fun n : Fin 3 → ℕ =>
          (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) :=
        Summable.of_norm_bounded hmaj fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
      have hdiff_eq : helmGreenC L k f x -
          ∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x =
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            (dirSineCoeff L f n.1 / (dirEig3D L n.1 - k ^ 2)) * dirSine3D L n.1 x := by
        unfold helmGreenC
        have h := hsumm_x.sum_add_tsum_compl (s := s); linarith
      rw [abs_sub_comm, hdiff_eq]
      have hcompl_maj : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          |dirSineCoeff L f n.1 / (dirEig3D L n.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3) :=
        hmaj.subtype _
      have hcompl_x : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          (dirSineCoeff L f n.1 / (dirEig3D L n.1 - k ^ 2)) * dirSine3D L n.1 x) :=
        hsumm_x.subtype _
      have hle1 : |∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          (dirSineCoeff L f n.1 / (dirEig3D L n.1 - k ^ 2)) * dirSine3D L n.1 x| ≤
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            |dirSineCoeff L f n.1 / (dirEig3D L n.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3 := by
        have hnt := norm_tsum_le_tsum_norm hcompl_x.norm
        simp only [Real.norm_eq_abs] at hnt
        exact hnt.trans (Summable.tsum_le_tsum
          (fun n => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n.1 x) (abs_nonneg _))
          hcompl_x.abs hcompl_maj)
      have hle2 : ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          |dirSineCoeff L f n.1 / (dirEig3D L n.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3 ≤
          ε / (2 * Real.sqrt (L ^ 3)) := by
        refine le_of_tendsto hcompl_maj.hasSum (Filter.Eventually.of_forall fun t => ?_)
        let t' : Finset (Fin 3 → ℕ) := t.map ⟨Subtype.val, Subtype.val_injective⟩
        have hdisj : Disjoint t' s₀ := by
          rw [Finset.disjoint_left]
          intro a ha ha0
          obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_map.mp ha
          exact hb (Finset.mem_coe.mpr (hs ha0))
        have hsum_t := hs₀ t' hdisj
        have heq_t : ∑ y ∈ t,
              |dirSineCoeff L f y.1 / (dirEig3D L y.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3 =
            ∑ y ∈ t',
              |dirSineCoeff L f y / (dirEig3D L y - k ^ 2)| * Real.sqrt (2 / L) ^ 3 := by
          simp [t']
        rw [heq_t]
        have hnn : 0 ≤ ∑ y ∈ t',
            |dirSineCoeff L f y / (dirEig3D L y - k ^ 2)| * Real.sqrt (2 / L) ^ 3 :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hsum_t
        exact hsum_t.le
      exact hle1.trans hle2
    have hfn_sub : ((∑ n ∈ s,
        (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • h1ValLp L (dirSineH10 hL n).1) - gLp :
        Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
        fun x => (∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) -
          helmGreenC L k f x := by
      have hsum_ae : ∀ t : Finset (Fin 3 → ℕ),
          (∑ n ∈ t, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • h1ValLp L (dirSineH10 hL n).1 :
            Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
          fun x => ∑ n ∈ t, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (μBox3 L)] with x hx; simpa using hx
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [
            Lp.coeFn_add ((dirSineCoeff L f a / (dirEig3D L a - k ^ 2)) •
              h1ValLp L (dirSineH10 hL a).1)
              (∑ n ∈ t, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
                h1ValLp L (dirSineH10 hL n).1),
            Lp.coeFn_smul (dirSineCoeff L f a / (dirEig3D L a - k ^ 2))
              (h1ValLp L (dirSineH10 hL a).1),
            h1ValLp_embH1_coeFn L hL (dirSine3D L a) ((dirSine3D_contDiff L a).of_le (by simp)),
            ih] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4]
          dsimp only [dirSineH10]
          rw [h3, Finset.sum_insert ha]
      filter_upwards [
        Lp.coeFn_sub (∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
          h1ValLp L (dirSineH10 hL n).1) gLp,
        hsum_ae s,
        (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf)).coeFn_toLp]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hnorm_sq : ‖(∑ n ∈ s,
        (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) • h1ValLp L (dirSineH10 hL n).1) -
        gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hint_eq : ∫ x, ⟪((∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
            h1ValLp L (dirSineH10 hL n).1) - gLp) x,
          ((∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
            h1ValLp L (dirSineH10 hL n).1) - gLp) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L,
            ((∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) -
              helmGreenC L k f x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hfn_sub] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
      rw [hint_eq]
      have hcont_diff : Continuous (fun x : R3 =>
          ((∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) -
            helmGreenC L k f x) ^ 2) :=
        ((sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (dirSine3D_contDiff L n).continuous).sub
            (continuous_helmGreenC hL hk hf)).pow 2
      have hle_int := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcont_diff)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x _ => by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpw x) 2; rwa [sq_abs] at hsq)
      have hvol : ∫ _x in boxSetND b3 L, (ε / (2 * Real.sqrt (L ^ 3))) ^ 2 = (ε / 2) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity), div_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hL.ne']
      linarith
    nlinarith [norm_nonneg
      ((∑ n ∈ s, (dirSineCoeff L f n / (dirEig3D L n - k ^ 2)) •
        h1ValLp L (dirSineH10 hL n).1) - gLp)]
  exact hsum1.unique hsum2

/-! ### Section 2: Linear Helmholtz Lift, Nonlinear Forward Problem (Existence & Full Weak `H¹`
Uniqueness), and Realizable Weak `H¹` DtN Map -/

/-- Linear Helmholtz differential operator `(Δ + k²) g(x)` on `R3`. -/
def helmOpR (k : ℝ) (g : R3 → ℝ) (x : R3) : ℝ :=
  laplacianR g x + k ^ 2 * g x

lemma continuous_helmOpR_of_contDiff2 (k : ℝ) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (helmOpR k g) :=
  (continuous_laplacianR_of_contDiff2 hg).add (continuous_const.mul hg.continuous)

/-- **Realizable Weak Helmholtz Lift (`C(closedBox3 L)` realization)** for any `C²` trace `g`:
`weakHelmLiftC L k g x = g x + helmGreenC L k (Δg + k² g) x`. -/
def weakHelmLiftC (L k : ℝ) (g : R3 → ℝ) (x : R3) : ℝ :=
  g x + helmGreenC L k (helmOpR k g) x

/-- **Realizable Weak Helmholtz Lift (`H1Box3 L` realization)** for any `C²` trace `g`. -/
def weakHelmLiftH1 {L : ℝ} (hL : 0 < L) (k : ℝ) (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) : H1Box3 L :=
  embH1 L hL g (hg.of_le (by norm_num)) + (helmGreenH10 hL k (helmOpR k g)).1

lemma continuous_weakHelmLiftC {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) : Continuous (weakHelmLiftC L k g) :=
  hg.continuous.add (continuous_helmGreenC hL hk (continuous_helmOpR_of_contDiff2 k hg))

/-- Restriction of `weakHelmLiftC L k g` to `C(closedBox3 L, ℝ)`. -/
def weakHelmLiftCB {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) : C(closedBox3 L, ℝ) :=
  ⟨fun x => weakHelmLiftC L k g x.1,
    (continuous_weakHelmLiftC hL hk hg).comp continuous_subtype_val⟩

lemma weakHelmLiftH1_sub_mem {L : ℝ} (hL : 0 < L) (k : ℝ) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakHelmLiftH1; simp

/-- `weakHelmLiftH1 hL k g hg` solves `-Δ u₀ - k² u₀ = 0` weakly against all `φ ∈ H10Box3 L hL`. -/
theorem weakHelmLiftH1_helmholtz {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (φ : H10Box3 L hL) :
    ⟪h1GradLp L (weakHelmLiftH1 hL k g hg), h1GradLp L φ.1⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k g hg), h1ValLp L φ.1⟫_ℝ = 0 := by
  unfold weakHelmLiftH1
  rw [map_add, map_add, inner_add_left, inner_add_left]
  have hG := helmGreenH10_weak_helmholtz hL hk (continuous_helmOpR_of_contDiff2 k hg) φ
  let opLp : Lp ℝ 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L (continuous_helmOpR_of_contDiff2 k hg)).toLp (helmOpR k g)
  have hclosed : IsClosed {w : H1Box3 L |
      ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))), h1GradLp L w⟫_ℝ -
        k ^ 2 * ⟪h1ValLp L (embH1 L hL g (hg.of_le (by norm_num))), h1ValLp L w⟫_ℝ +
        ⟪opLp, h1ValLp L w⟫_ℝ = 0} :=
    isClosed_eq
      (((continuous_const.inner (h1GradLp L).continuous).sub
        (continuous_const.mul (continuous_const.inner (h1ValLp L).continuous))).add
        (continuous_const.inner (h1ValLp L).continuous))
      continuous_const
  have hg_ibp := H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    have hgrad : ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))),
        h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        -(∫ x in boxSetND b3 L, laplacianR g x * ψ x) := by
      have hinner_eq : ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))),
          h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ =
          ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec g x j * gradVec ψ x j := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1GradLp_embH1_coeFn L hL g (hg.of_le (by norm_num)),
          h1GradLp_embH1_coeFn L hL ψ hψ1] with x h1 h2
        rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hinner_eq]
      have hgd : ∀ (f : R3 → ℝ) (x : R3) (j : Fin 3), gradVec f x j = dirDerivR b3 j f x :=
        fun f x j => by simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      have hrew : (fun x : R3 => ∑ j : Fin 3, gradVec g x j * gradVec ψ x j) =
          fun x => ∑ j : Fin 3, dirDerivR b3 j g x * dirDerivR b3 j ψ x :=
        funext fun x => Finset.sum_congr rfl fun j _ => by rw [hgd, hgd]
      rw [hrew]
      have hF : ∀ j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 j g) := fun j => by
        unfold dirDerivR
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
          (hg.fderiv_right (by norm_num))
      rw [box_div_ibp_C1 hL hF hψ1 hψ_bdry]; rfl
    have hval_g : ⟪h1ValLp L (embH1 L hL g (hg.of_le (by norm_num))),
        h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ = ∫ x in boxSetND b3 L, g x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1ValLp_embH1_coeFn L hL g (hg.of_le (by norm_num)),
        h1ValLp_embH1_coeFn L hL ψ hψ1] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hval_op : ⟪opLp, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        (∫ x in boxSetND b3 L, laplacianR g x * ψ x) +
          k ^ 2 * ∫ x in boxSetND b3 L, g x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      have h1 : ∫ x, ⟪opLp x, h1ValLp L (embH1 L hL ψ hψ1) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L, (laplacianR g x * ψ x + k ^ 2 * (g x * ψ x)) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L
          (continuous_helmOpR_of_contDiff2 k hg)).coeFn_toLp,
          h1ValLp_embH1_coeFn L hL ψ hψ1] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
        unfold helmOpR; ring
      rw [h1, integral_add
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => laplacianR g x * ψ x)
          ((continuous_laplacianR_of_contDiff2 hg).mul hψ.continuous))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => k ^ 2 * (g x * ψ x))
          (continuous_const.mul (hg.continuous.mul hψ.continuous))),
        integral_const_mul]
    change ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))),
        h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (embH1 L hL g (hg.of_le (by norm_num))),
        h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ +
      ⟪opLp, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ = 0
    rw [hgrad, hval_g, hval_op]; ring) φ.1 φ.2
  change ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))), h1GradLp L φ.1⟫_ℝ -
    k ^ 2 * ⟪h1ValLp L (embH1 L hL g (hg.of_le (by norm_num))), h1ValLp L φ.1⟫_ℝ +
    ⟪opLp, h1ValLp L φ.1⟫_ℝ = 0 at hg_ibp
  linarith

lemma h1ValLp_weakHelmLiftH1_eq {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    h1ValLp L (weakHelmLiftH1 hL k g hg) =
      (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
        (weakHelmLiftC L k g) := by
  unfold weakHelmLiftH1
  rw [map_add, h1ValLp_helmGreenH10_eq hL hk (continuous_helmOpR_of_contDiff2 k hg)]
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_add (h1ValLp L (embH1 L hL g (hg.of_le (by norm_num))))
      ((memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk
        (continuous_helmOpR_of_contDiff2 k hg))).toLp (helmGreenC L k (helmOpR k g))),
    h1ValLp_embH1_coeFn L hL g (hg.of_le (by norm_num)),
    (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk
      (continuous_helmOpR_of_contDiff2 k hg))).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp]
    with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4]; rfl

lemma weakHelmLiftC_eq_of_helmholtz {L k : ℝ} {g : R3 → ℝ}
    (hhelm : ∀ x ∈ closedBox3 L, helmOpR k g x = 0) (x : R3) :
    weakHelmLiftC L k g x = g x := by
  unfold weakHelmLiftC helmGreenC
  have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L (helmOpR k g) n = 0 := fun n => by
    unfold dirSineCoeff
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [hhelm y (boxSetND_subset_closedBox3 L hy), zero_mul]
  simp [hc0]

lemma weakHelmLiftH1_eq_of_helmholtz {L k : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hhelm : ∀ x ∈ closedBox3 L, helmOpR k g x = 0) :
    weakHelmLiftH1 hL k g hg = embH1 L hL g (hg.of_le (by norm_num)) := by
  unfold weakHelmLiftH1 helmGreenH10
  have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L (helmOpR k g) n = 0 := fun n => by
    unfold dirSineCoeff
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [hhelm y (boxSetND_subset_closedBox3 L hy), zero_mul]
  simp [hc0]

/-- Explicit polynomial-in-`k` small-data contraction radius
`R_k = 1 / (4 (N + 1)² (helmGreenSupConst L k * M_a + 1))` (`~ c / (1 + k)²`). -/
def helmPolyRadius (L M_a : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  1 / (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1))

lemma helmPolyRadius_pos {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    0 < helmPolyRadius L M_a N k := by
  unfold helmPolyRadius
  have hG := helmGreenSupConst_nonneg L hk
  positivity

lemma helmPolyRadius_two_mul_le_half {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    2 * helmPolyRadius L M_a N k ≤ 1 / 2 := by
  unfold helmPolyRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hden : (4 : ℝ) ≤ 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1) := by
    nlinarith [mul_nonneg hG hMa]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma helmPolyRadius_two_mul_le_one {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    2 * helmPolyRadius L M_a N k ≤ 1 :=
  (helmPolyRadius_two_mul_le_half hMa hk N).trans (by norm_num)

lemma helmPolyRadius_inv_le_poly {L M_a k : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    (helmPolyRadius L M_a N k)⁻¹ ≤
      4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1) * (1 + k) ^ 2 := by
  unfold helmPolyRadius
  rw [one_div, inv_inv]
  have h1k : (1 : ℝ) ≤ (1 + k) ^ 2 := by nlinarith
  have hG := helmGreenSupConst_le_poly hL hk
  have hGM : helmGreenSupConst L k * M_a + 1 ≤ (helmGreenPolyCoeff L * M_a + 1) * (1 + k) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hG hMa
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hGM (show (0 : ℝ) ≤ 4 * ((N : ℝ) + 1) ^ 2 by positivity)
  linarith

lemma helmPoly_selfmap_const_le {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * helmPolyRadius L M_a N k) ≤ 1 / 2 := by
  unfold helmPolyRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hden_pos : 0 < 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1) := by positivity
  have heq : helmGreenSupConst L k * ((N : ℝ) + 1) * M_a *
        (2 * (1 / (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1)))) =
      (2 * helmGreenSupConst L k * ((N : ℝ) + 1) * M_a) /
        (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1)) := by ring
  rw [heq, div_le_div_iff₀ hden_pos (by norm_num)]
  have h2 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hGM : 0 ≤ helmGreenSupConst L k * M_a := mul_nonneg hG hMa
  nlinarith [mul_le_mul_of_nonneg_right h2 hGM]

lemma helmPoly_contraction_const_le {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    helmGreenSupConst L k * ((N : ℝ) + 1) * (N : ℝ) * M_a *
      (2 * helmPolyRadius L M_a N k) ≤ 1 / 2 := by
  unfold helmPolyRadius
  have hG := helmGreenSupConst_nonneg L hk
  have hden_pos : 0 < 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1) := by positivity
  have heq : helmGreenSupConst L k * ((N : ℝ) + 1) * (N : ℝ) * M_a *
        (2 * (1 / (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1)))) =
      (2 * helmGreenSupConst L k * ((N : ℝ) + 1) * (N : ℝ) * M_a) /
        (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenSupConst L k * M_a + 1)) := by ring
  rw [heq, div_le_div_iff₀ hden_pos (by norm_num)]
  have hN_le : ((N : ℝ) + 1) * (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hGM : 0 ≤ helmGreenSupConst L k * M_a := mul_nonneg hG hMa
  nlinarith [mul_le_mul_of_nonneg_right hN_le hGM]

/-- **Strict Banach Fixed-Point Existence & Uniqueness for `-Δ u - k² u + ∑_{j=2}^N a_j u^j = 0`
on `C(closedBox3 L, ℝ)`** at any spectral-gap wavenumber `k`. -/
theorem exists_unique_helmPoly_fixedPoint_CB
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (u₀ : C(closedBox3 L, ℝ)) (hu₀ : ‖u₀‖ ≤ helmPolyRadius L M_a N k) :
    ∃! u : C(closedBox3 L, ℝ),
      ‖u‖ ≤ 2 * helmPolyRadius L M_a N k ∧
      ∀ x : closedBox3 L,
        u x = u₀ x - helmGreenC L k (polyNonlin N a (extBox3 hL u)) x.1 := by
  set R := helmPolyRadius L M_a N k
  have hR_pos : 0 < R := helmPolyRadius_pos hMa hk.1.le N
  have h2R_le1 : 2 * R ≤ 1 := helmPolyRadius_two_mul_le_one hMa hk.1.le N
  let B : Set C(closedBox3 L, ℝ) := Metric.closedBall 0 (2 * R)
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let Traw : C(closedBox3 L, ℝ) → C(closedBox3 L, ℝ) := fun v =>
    u₀ - helmGreenCB hL hk (polyNonlin N a (extBox3 hL v))
      (continuous_polyNonlin ha_c (continuous_extBox3 hL v))
  have hT_mem : ∀ v : B, Traw v.1 ∈ B := fun v => by
    have hv_bd : ‖v.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v.2
    have hf_bd : ∀ x ∈ closedBox3 L,
        |polyNonlin N a (extBox3 hL v.1) x| ≤ ((N : ℝ) + 1) * M_a * (2 * R) ^ 2 := fun x hx =>
      abs_polyNonlin_le hMa (by positivity) h2R_le1 (fun j hj => ha_b j hj x hx)
        ((abs_extBox3_le_norm hL v.1 x).trans hv_bd)
    have hG_bd := norm_helmGreenCB_le hL hk (by positivity)
      (continuous_polyNonlin ha_c (continuous_extBox3 hL v.1)) hf_bd
    have hself := helmPoly_selfmap_const_le (L := L) hMa hk.1.le N
    have hG_le : ‖helmGreenCB hL hk (polyNonlin N a (extBox3 hL v.1))
          (continuous_polyNonlin ha_c (continuous_extBox3 hL v.1))‖ ≤ R := by
      calc _ ≤ helmGreenSupConst L k * (((N : ℝ) + 1) * M_a * (2 * R) ^ 2) := hG_bd
        _ = (helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * R)) * (2 * R) := by ring
        _ ≤ (1 / 2) * (2 * R) := mul_le_mul_of_nonneg_right hself (by positivity)
        _ = R := by ring
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (by linarith)
  let T : B → B := fun v => ⟨Traw v.1, hT_mem v⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    change dist (Traw v₁.1) (Traw v₂.1) ≤ (1 / 2 : ℝ) * dist v₁.1 v₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hv1 : ‖v₁.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v₁.2
    have hv2 : ‖v₂.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v₂.2
    have hdiff_eq : Traw v₁.1 - Traw v₂.1 =
        helmGreenCB hL hk
          (fun x => polyNonlin N a (extBox3 hL v₂.1) x - polyNonlin N a (extBox3 hL v₁.1) x)
          ((continuous_polyNonlin ha_c (continuous_extBox3 hL v₂.1)).sub
            (continuous_polyNonlin ha_c (continuous_extBox3 hL v₁.1))) := by
      ext x
      simp only [Traw, ContinuousMap.sub_apply, helmGreenCB, ContinuousMap.coe_mk]
      rw [sub_sub_sub_cancel_left, ← helmGreenC_sub hL hk
        (continuous_polyNonlin ha_c (continuous_extBox3 hL v₂.1))
        (continuous_polyNonlin ha_c (continuous_extBox3 hL v₁.1))]
    rw [hdiff_eq]
    have hf_bd : ∀ x ∈ closedBox3 L,
        |polyNonlin N a (extBox3 hL v₂.1) x - polyNonlin N a (extBox3 hL v₁.1) x| ≤
          ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖v₁.1 - v₂.1‖ := fun x hx => by
      have h1 := abs_polyNonlin_sub_le hMa (by positivity) h2R_le1 (fun j hj => ha_b j hj x hx)
        ((abs_extBox3_le_norm hL v₂.1 x).trans hv2) ((abs_extBox3_le_norm hL v₁.1 x).trans hv1)
      have hsub : |extBox3 hL v₂.1 x - extBox3 hL v₁.1 x| ≤ ‖v₁.1 - v₂.1‖ := by
        rw [extBox3_eq_on hL v₂.1 hx, extBox3_eq_on hL v₁.1 hx, abs_sub_comm]
        exact ContinuousMap.norm_coe_le_norm (v₁.1 - v₂.1) ⟨x, hx⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have hG := norm_helmGreenCB_le hL hk (by positivity)
      ((continuous_polyNonlin ha_c (continuous_extBox3 hL v₂.1)).sub
        (continuous_polyNonlin ha_c (continuous_extBox3 hL v₁.1))) hf_bd
    have hfac := helmPoly_contraction_const_le (L := L) hMa hk.1.le N
    calc ‖helmGreenCB hL hk _ _‖
        ≤ helmGreenSupConst L k * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖v₁.1 - v₂.1‖) := hG
      _ = (helmGreenSupConst L k * ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R)) * ‖v₁.1 - v₂.1‖ := by
          ring
      _ ≤ (1 / 2) * ‖v₁.1 - v₂.1‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have h0_mem : (0 : C(closedBox3 L, ℝ)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let uB : B := hcontr.fixedPoint T
  have hfp : T uB = uB := hcontr.fixedPoint_isFixedPt
  refine ⟨uB.1, ⟨mem_closedBall_zero_iff.mp uB.2, fun x => ?_⟩, ?_⟩
  · have hx := congrArg (fun (w : B) => w.1 x) hfp.symm
    simpa [T, Traw, helmGreenCB] using hx
  · intro w ⟨hw_bd, hw_eq⟩
    have hw_mem : w ∈ B := mem_closedBall_zero_iff.mpr hw_bd
    have hTw : T ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ := by
      apply Subtype.ext; ext x
      simpa [T, Traw, helmGreenCB] using (hw_eq x).symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hTw)

/-- Unique small continuous solution `u ∈ C(closedBox3 L, ℝ)` to
`-Δ u - k² u + ∑_{j=2}^N a_j u^j = 0` with boundary trace `g`. -/
def weakHelmPolySolC
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) :
    C(closedBox3 L, ℝ) :=
  (exists_unique_helmPoly_fixedPoint_CB hL hk hMa N ha_c ha_b
    (weakHelmLiftCB hL hk g hg) hsm).choose

lemma weakHelmPolySolC_norm_le
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) :
    ‖weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm‖ ≤ 2 * helmPolyRadius L M_a N k :=
  (exists_unique_helmPoly_fixedPoint_CB hL hk hMa N ha_c ha_b
    (weakHelmLiftCB hL hk g hg) hsm).choose_spec.1.1

lemma weakHelmPolySolC_eq
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) (x : closedBox3 L) :
    weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm x =
      weakHelmLiftCB hL hk g hg x -
        helmGreenC L k (polyNonlin N a
          (extBox3 hL (weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm))) x.1 :=
  (exists_unique_helmPoly_fixedPoint_CB hL hk hMa N ha_c ha_b
    (weakHelmLiftCB hL hk g hg) hsm).choose_spec.1.2 x

/-- Realizable `H¹(Q_L)` weak solution `u = u₀ - G_k^{H¹₀}(∑_{j=2}^N a_j u^j)` to the
polynomial nonlinear Helmholtz PDE `-Δ u - k² u + ∑_{j=2}^N a_j u^j = 0` with trace `g`. -/
def weakHelmPolySolH1
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) : H1Box3 L :=
  weakHelmLiftH1 hL k g hg -
    (helmGreenH10 hL k (polyNonlin N a
      (extBox3 hL (weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm)))).1

theorem weakHelmPolySolH1_sub_mem
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) :
    weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm -
      embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakHelmPolySolH1
  have h1 := weakHelmLiftH1_sub_mem hL k hg
  have h2 := (helmGreenH10 hL k (polyNonlin N a
    (extBox3 hL (weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm)))).2
  have heq : (weakHelmLiftH1 hL k g hg -
      (helmGreenH10 hL k (polyNonlin N a
        (extBox3 hL (weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm)))).1) -
      embH1 L hL g (hg.of_le (by norm_num)) =
      (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) -
      (helmGreenH10 hL k (polyNonlin N a
        (extBox3 hL (weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm)))).1 := by abel
  rw [heq]; exact (H10Box3 L hL).sub_mem h1 h2

theorem weakHelmPolySolH1_weak_pde
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    (φ : H10Box3 L hL) :
    let u := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
    let f := polyNonlin N a (extBox3 hL u)
    ⟪h1GradLp L (weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm), h1GradLp L φ.1⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm), h1ValLp L φ.1⟫_ℝ +
      ⟪(memLp_two_μBox3_of_continuous L
        (continuous_polyNonlin ha_c (continuous_extBox3 hL u))).toLp f,
        h1ValLp L φ.1⟫_ℝ = 0 := by
  intro u f
  unfold weakHelmPolySolH1
  rw [map_sub, map_sub, inner_sub_left, inner_sub_left]
  have h0 := weakHelmLiftH1_helmholtz hL hk hg φ
  have hG := helmGreenH10_weak_helmholtz hL hk
    (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) φ
  linarith

theorem h1ValLp_weakHelmPolySolH1_eq
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) :
    let u := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
    h1ValLp L (weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm) =
      (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL u)).toLp (extBox3 hL u) := by
  intro u
  unfold weakHelmPolySolH1
  rw [map_sub, h1ValLp_weakHelmLiftH1_eq hL hk hg,
    h1ValLp_helmGreenH10_eq hL hk (continuous_polyNonlin ha_c (continuous_extBox3 hL u))]
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_sub
      ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
        (weakHelmLiftC L k g))
      ((memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk
        (continuous_polyNonlin ha_c (continuous_extBox3 hL u)))).toLp
        (helmGreenC L k (polyNonlin N a (extBox3 hL u)))),
    (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk
      (continuous_polyNonlin ha_c (continuous_extBox3 hL u)))).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL u)).coeFn_toLp,
    ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 h3 h4 hx
  rw [h1, Pi.sub_apply, h2, h3, h4]
  have hxcl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
  rw [extBox3_eq_on hL u hxcl]
  exact (weakHelmPolySolC_eq hL hk hMa N ha_c ha_b hg hsm ⟨x, hxcl⟩).symm

/-- **Spectral-Gap Injectivity on `H10Box3 L hL ∩ C`:**
If `z ∈ H10Box3 L hL` solves `-Δ z - k² z = 0` weakly and has continuous `L²` representative `f`,
then `z = 0` in `H1Box3 L` AND `f = 0` everywhere on `closedBox3 L`. -/
theorem eq_zero_of_H10_weak_helmholtz_zero
    {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (z : H10Box3 L hL) {f : R3 → ℝ} (hf : Continuous f)
    (hval : h1ValLp L z.1 = (memLp_two_μBox3_of_continuous L hf).toLp f)
    (hpde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L z.1, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L z.1, h1ValLp L φ.1⟫_ℝ = 0) :
    z.1 = 0 ∧ ∀ x ∈ closedBox3 L, f x = 0 := by
  have hgrad_sin : ∀ n : Fin 3 → ℕ,
      ⟪h1GradLp L z.1, h1GradLp L (dirSineH10 hL n).1⟫_ℝ =
        dirEig3D L n * ⟪h1ValLp L z.1, h1ValLp L (dirSineH10 hL n).1⟫_ℝ := fun n => by
    have hclosed : IsClosed {w : H1Box3 L |
        ⟪h1GradLp L w, h1GradLp L (dirSineH10 hL n).1⟫_ℝ =
          dirEig3D L n * ⟪h1ValLp L w, h1ValLp L (dirSineH10 hL n).1⟫_ℝ} :=
      isClosed_eq ((h1GradLp L).continuous.inner continuous_const)
        (continuous_const.mul ((h1ValLp L).continuous.inner continuous_const))
    exact H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
      have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
      rw [real_inner_comm (h1GradLp L (dirSineH10 hL n).1)]
      dsimp only [dirSineH10]
      rw [grad_inner_dirSine3D_eq hL n hψ1 hψ_bdry]
      congr 1
      rw [MeasureTheory.L2.inner_def]
      unfold dirSineCoeff
      refine (integral_congr_ae ?_).symm
      filter_upwards [h1ValLp_embH1_coeFn L hL ψ hψ1,
        h1ValLp_embH1_coeFn L hL (dirSine3D L n)
          ((dirSine3D_contDiff L n).of_le (by simp))] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]) z.1 z.2
  have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L f n = 0 := fun n => by
    have h1 := hpde (dirSineH10 hL n)
    rw [hgrad_sin n] at h1
    have hinner : ⟪h1ValLp L z.1, h1ValLp L (dirSineH10 hL n).1⟫_ℝ = dirSineCoeff L f n := by
      rw [hval, MeasureTheory.L2.inner_def]
      unfold dirSineCoeff
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
        h1ValLp_embH1_coeFn L hL (dirSine3D L n)
          ((dirSine3D_contDiff L n).of_le (by simp))] with x h1 h2
      dsimp only [dirSineH10]
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner] at h1
    have hmul : (dirEig3D L n - k ^ 2) * dirSineCoeff L f n = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (helmEigDiff_ne_zero hL hk n)
  have hf_l2 : ∫ x in boxSetND b3 L, f x ^ 2 = 0 := by
    have hb := (dirSine3D_bessel hL hf).tsum_eq
    simp only [hc0, zero_pow (by norm_num : 2 ≠ 0), tsum_zero] at hb
    exact hb.symm
  have hf_zero : ∀ x ∈ closedBox3 L, f x = 0 := by
    refine eq_zero_on_closedBox3_of_boxFourier_eq_zero hL hf fun ξ => ?_
    unfold boxFourier3D
    change ∫ x in boxSetND b3 L,
      Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * (f x : ℂ) = 0
    simp only [neg_neg]
    have hcs_re := sq_integral_mul_le_boxSetND b3 L hf
      (Real.continuous_cos.comp (innerSL ℝ ξ).continuous)
    have hcs_im := sq_integral_mul_le_boxSetND b3 L hf
      (Real.continuous_sin.comp (innerSL ℝ ξ).continuous)
    rw [hf_l2, zero_mul] at hcs_re hcs_im
    have hre : ∫ x in boxSetND b3 L, f x * Real.cos ⟪ξ, x⟫_ℝ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs_re (sq_nonneg _))
    have him : ∫ x in boxSetND b3 L, f x * Real.sin ⟪ξ, x⟫_ℝ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs_im (sq_nonneg _))
    have hpt : ∀ x : R3,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (f x : ℂ) =
          ((f x * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) +
          ((f x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := fun x => by
      have harg : Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = (⟪ξ, x⟫_ℝ : ℂ) * Complex.I := mul_comm _ _
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    simp_rw [hpt]
    rw [integral_add
      (integrableOn_boxSetND_of_continuousC b3 L
        (f := fun x => ((f x * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp (hf.mul (Real.continuous_cos.comp
          (innerSL ℝ ξ).continuous))))
      (integrableOn_boxSetND_of_continuousC b3 L
        (f := fun x => ((f x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I)
        ((Complex.continuous_ofReal.comp (hf.mul (Real.continuous_sin.comp
          (innerSL ℝ ξ).continuous))).mul continuous_const)),
      integral_mul_const]
    have hre_c : ∫ x in boxSetND b3 L, ((f x * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) =
        ((∫ x in boxSetND b3 L, f x * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) := integral_ofReal
    have him_c : ∫ x in boxSetND b3 L, ((f x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) =
        ((∫ x in boxSetND b3 L, f x * Real.sin ⟪ξ, x⟫_ℝ : ℝ) : ℂ) := integral_ofReal
    rw [hre_c, him_c, hre, him]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hval0 : h1ValLp L z.1 = 0 := by
    rw [hval]
    apply Lp.ext
    filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (μBox3 L),
      ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
    rw [h1, h2, Pi.zero_apply, hf_zero x (boxSetND_subset_closedBox3 L hx)]
  have hgrad0 : h1GradLp L z.1 = 0 := by
    have h1 := hpde z
    rw [hval0, inner_zero_left, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hz0 : z.1 = 0 := by
    have hsq := h1_norm_sq_eq L z.1
    simp only [h1ValNormSq, h1GradNormSq, hval0, hgrad0, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact ⟨hz0, hf_zero⟩

/-- **Full Weak-`H¹` Small-Solution Uniqueness for `-Δ u - k² u + ∑_{j=2}^N a_j u^j = 0`:**
ANY weak `H¹(Q_L) ∩ C(closedBox3 L)` solution `(w, v)` with `‖v‖ ≤ 2 * R_k`, matching boundary
trace `w - embH1 g ∈ H10Box3 L hL`, `h1ValLp L w = toLp (extBox3 hL v)`, and solving the weak
nonlinear Helmholtz PDE MUST coincide with `(weakHelmPolySolH1, weakHelmPolySolC)`! -/
theorem weakHelmPolySolH1_unique_of_weak_pde
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    {w : H1Box3 L} {v : C(closedBox3 L, ℝ)}
    (hv_bd : ‖v‖ ≤ 2 * helmPolyRadius L M_a N k)
    (hw_tr : w - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL)
    (hw_val : h1ValLp L w =
      (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).toLp (extBox3 hL v))
    (hw_pde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L w, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L w, h1ValLp L φ.1⟫_ℝ +
        ⟪(memLp_two_μBox3_of_continuous L
          (continuous_polyNonlin ha_c (continuous_extBox3 hL v))).toLp
          (polyNonlin N a (extBox3 hL v)),
          h1ValLp L φ.1⟫_ℝ = 0) :
    v = weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm ∧
    w = weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm := by
  let f := polyNonlin N a (extBox3 hL v)
  have hf_c : Continuous f := continuous_polyNonlin ha_c (continuous_extBox3 hL v)
  let z1 : H1Box3 L := w - weakHelmLiftH1 hL k g hg + (helmGreenH10 hL k f).1
  have hz_mem : z1 ∈ H10Box3 L hL := by
    have h1 : w - weakHelmLiftH1 hL k g hg =
        (w - embH1 L hL g (hg.of_le (by norm_num))) -
        (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) := by abel
    have h2 : w - weakHelmLiftH1 hL k g hg ∈ H10Box3 L hL := by
      rw [h1]; exact (H10Box3 L hL).sub_mem hw_tr (weakHelmLiftH1_sub_mem hL k hg)
    exact (H10Box3 L hL).add_mem h2 (helmGreenH10 hL k f).2
  let fc : R3 → ℝ := fun x => extBox3 hL v x - weakHelmLiftC L k g x + helmGreenC L k f x
  have hfc_c : Continuous fc :=
    ((continuous_extBox3 hL v).sub (continuous_weakHelmLiftC hL hk hg)).add
      (continuous_helmGreenC hL hk hf_c)
  have hz_val : h1ValLp L z1 = (memLp_two_μBox3_of_continuous L hfc_c).toLp fc := by
    dsimp only [z1]
    rw [map_add, map_sub, hw_val, h1ValLp_weakHelmLiftH1_eq hL hk hg,
      h1ValLp_helmGreenH10_eq hL hk hf_c]
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_add
        ((memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).toLp (extBox3 hL v) -
          (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
            (weakHelmLiftC L k g))
        ((memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf_c)).toLp
          (helmGreenC L k f)),
      Lp.coeFn_sub
        ((memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).toLp (extBox3 hL v))
        ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
          (weakHelmLiftC L k g)),
      (memLp_two_μBox3_of_continuous L (continuous_extBox3 hL v)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_helmGreenC hL hk hf_c)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L hfc_c).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, h5, h6]
  have hz_pde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L z1, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L z1, h1ValLp L φ.1⟫_ℝ = 0 := by
    intro φ
    dsimp only [z1]
    rw [map_add, map_sub, map_add, map_sub, inner_add_left, inner_sub_left,
      inner_add_left, inner_sub_left]
    have h1 := hw_pde φ
    have h2 := weakHelmLiftH1_helmholtz hL hk hg φ
    have h3 := helmGreenH10_weak_helmholtz hL hk hf_c φ
    linarith
  have ⟨hz0, hfc0⟩ := eq_zero_of_H10_weak_helmholtz_zero hL hk ⟨z1, hz_mem⟩ hfc_c hz_val hz_pde
  have hv_fp : ∀ x : closedBox3 L,
      v x = weakHelmLiftCB hL hk g hg x - helmGreenC L k (polyNonlin N a (extBox3 hL v)) x.1 := by
    intro x
    have h0 := hfc0 x.1 x.2
    dsimp only [fc, f] at h0
    rw [extBox3_eq_on hL v x.2] at h0
    change v x = weakHelmLiftC L k g x.1 - helmGreenC L k (polyNonlin N a (extBox3 hL v)) x.1
    linarith
  have hv_eq : v = weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm :=
    (exists_unique_helmPoly_fixedPoint_CB hL hk hMa N ha_c ha_b
      (weakHelmLiftCB hL hk g hg) hsm).choose_spec.2 v ⟨hv_bd, hv_fp⟩
  refine ⟨hv_eq, ?_⟩
  have hw_eq : w = weakHelmLiftH1 hL k g hg - (helmGreenH10 hL k f).1 := by
    have h1 : w - (weakHelmLiftH1 hL k g hg - (helmGreenH10 hL k f).1) = 0 := by
      have h2 : w - (weakHelmLiftH1 hL k g hg - (helmGreenH10 hL k f).1) =
          w - weakHelmLiftH1 hL k g hg + (helmGreenH10 hL k f).1 := by abel
      rw [h2]; exact hz0
    exact sub_eq_zero.mp h1
  rw [hw_eq]
  unfold weakHelmPolySolH1
  dsimp only [f]
  rw [hv_eq]

/-- **Realizable Weak `H¹(Q_L)` Nonlinear Helmholtz Dirichlet-to-Neumann (DtN) Pairing** for
`-Δ u - k² u + ∑_{j=2}^N a_j u^j = 0`:
`Λ_{a,k}(g; h) = ⟪∇ u_g, ∇ h⟫_{L²} - k² ⟪u_g, h⟫_{L²} + ∫_{Q_L} (∑_{j=2}^N a_j u_g^j) h`. -/
def weakHelmPolyDtN
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    (h : H1Box3 L) : ℝ :=
  let u := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
  let f := polyNonlin N a (extBox3 hL u)
  ⟪h1GradLp L (weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm), h1GradLp L h⟫_ℝ -
    k ^ 2 * ⟪h1ValLp L (weakHelmPolySolH1 hL hk hMa N ha_c ha_b hg hsm), h1ValLp L h⟫_ℝ +
    ⟪(memLp_two_μBox3_of_continuous L
      (continuous_polyNonlin ha_c (continuous_extBox3 hL u))).toLp f, h1ValLp L h⟫_ℝ

/-- `weakHelmPolyDtN` depends ONLY on the boundary trace of the test function `h`. -/
theorem weakHelmPolyDtN_congr_test
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    {h₁ h₂ : H1Box3 L} (hh : h₁ - h₂ ∈ H10Box3 L hL) :
    weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm h₁ =
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm h₂ := by
  have hpde := weakHelmPolySolH1_weak_pde hL hk hMa N ha_c ha_b hg hsm ⟨h₁ - h₂, hh⟩
  unfold weakHelmPolyDtN
  dsimp only at hpde ⊢
  rw [map_sub, map_sub, inner_sub_right, inner_sub_right, inner_sub_right] at hpde
  linarith

/-- **Helmholtz-Test Identity for `weakHelmPolyDtN`:**
For ANY `C²` linear Helmholtz test function `h` (`Δh + k² h = 0` on `closedBox3 L`):
`Λ_{a,k}(g; h) = (⟪∇ u₀, ∇ h⟫ - k² ⟪u₀, h⟫) + ∫_{Q_L} (∑_{j=2}^N a_j u_g^j) h`,
so the linear Helmholtz part cancels IDENTICALLY in `Λ_{a,k}(g; h) - Λ_{b,k}(g; h)`! -/
theorem weakHelmPolyDtN_helmholtz_test_eq
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hh_helm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k) :
    let u := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
    weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      (⟪h1GradLp L (weakHelmLiftH1 hL k g hg),
          h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
        k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k g hg),
          h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ) +
      ∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL u) x * h x := by
  intro u
  unfold weakHelmPolyDtN weakHelmPolySolH1
  dsimp only
  rw [map_sub, map_sub, inner_sub_left, inner_sub_left]
  have horth : ⟪h1GradLp L (helmGreenH10 hL k (polyNonlin N a (extBox3 hL u))).1,
        h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (helmGreenH10 hL k (polyNonlin N a (extBox3 hL u))).1,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ = 0 := by
    rw [real_inner_comm (h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))),
      real_inner_comm (h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))),
      ← weakHelmLiftH1_eq_of_helmholtz hL hh hh_helm]
    exact weakHelmLiftH1_helmholtz hL hk hh (helmGreenH10 hL k _)
  have hint : ⟪(memLp_two_μBox3_of_continuous L
        (continuous_polyNonlin ha_c (continuous_extBox3 hL u))).toLp
        (polyNonlin N a (extBox3 hL u)),
      h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ =
      ∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL u) x * h x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_polyNonlin ha_c (continuous_extBox3 hL u))).coeFn_toLp,
      h1ValLp_embH1_coeFn L hL h (hh.of_le (by norm_num))] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint]; linarith

/-! ### Section 3: Inductive Difference Cancellation & Polynomial-in-`k` Linearization -/

/-- Uniform linear-approximation bounds for `weakHelmPolySolC`:
if `‖u₀‖ ≤ r ≤ helmPolyRadius L M_a N k`, then `‖u‖ ≤ 2 r` and
`‖u - u₀‖ ≤ helmGreenSupConst L k * (N + 1) * M_a * (2 r)²`. -/
theorem weakHelmPolySolC_approx_bounds
    {L M_a k r : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    (hgr : ‖weakHelmLiftCB hL hk g hg‖ ≤ r) (hrR : r ≤ helmPolyRadius L M_a N k) :
    let u := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
    ‖u‖ ≤ 2 * r ∧
    ‖u - weakHelmLiftCB hL hk g hg‖ ≤
      helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := by
  intro u
  set R := helmPolyRadius L M_a N k
  have hR_pos : 0 < R := helmPolyRadius_pos hMa hk.1.le N
  have h2R_le1 : 2 * R ≤ 1 := helmPolyRadius_two_mul_le_one hMa hk.1.le N
  have h2r_le1 : 2 * r ≤ 1 := by linarith
  have hu_le2R : ‖u‖ ≤ 2 * R := weakHelmPolySolC_norm_le hL hk hMa N ha_c ha_b hg hsm
  have hdiff_eq : u - weakHelmLiftCB hL hk g hg =
      -helmGreenCB hL hk (polyNonlin N a (extBox3 hL u))
        (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) := by
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, helmGreenCB, ContinuousMap.coe_mk]
    linarith [weakHelmPolySolC_eq hL hk hMa N ha_c ha_b hg hsm x]
  have hu_le2r : ‖u‖ ≤ 2 * r := by
    have hF_bd : ∀ x ∈ closedBox3 L,
        |polyNonlin N a (extBox3 hL u) x| ≤ ((N : ℝ) + 1) * M_a * (2 * R) * ‖u‖ := fun x hx => by
      unfold polyNonlin
      calc |∑ j ∈ Finset.Icc 2 N, a j x * (extBox3 hL u x) ^ j|
          ≤ ∑ j ∈ Finset.Icc 2 N, |a j x * (extBox3 hL u x) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Icc 2 N, M_a * ((2 * R) * ‖u‖) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [abs_mul, abs_pow]
            have hux : |extBox3 hL u x| ≤ ‖u‖ := abs_extBox3_le_norm hL u x
            have hu2R : |extBox3 hL u x| ≤ 2 * R := hux.trans hu_le2R
            have hj1 : |extBox3 hL u x| ^ (j - 1) ≤ 2 * R := by
              have hle1 := pow_le_pow_left₀ (abs_nonneg _) hu2R (j - 1)
              have hle2 := pow_le_pow_of_le_one (by positivity) h2R_le1 (by omega : 1 ≤ j - 1)
              simpa using hle1.trans hle2
            have hpow_eq : |extBox3 hL u x| ^ j =
                |extBox3 hL u x| ^ (j - 1) * |extBox3 hL u x| := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_eq]
            exact mul_le_mul (ha_b j hj x hx)
              (mul_le_mul hj1 hux (abs_nonneg _) (by positivity)) (by positivity) hMa
        _ = ((Finset.Icc 2 N).card : ℝ) * (M_a * ((2 * R) * ‖u‖)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N : ℝ) + 1) * (M_a * ((2 * R) * ‖u‖)) :=
            mul_le_mul_of_nonneg_right (card_Icc_two_le N) (by positivity)
        _ = ((N : ℝ) + 1) * M_a * (2 * R) * ‖u‖ := by ring
    have hG := norm_helmGreenCB_le hL hk (by positivity)
      (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) hF_bd
    have hself := helmPoly_selfmap_const_le (L := L) hMa hk.1.le N
    have hG_half : ‖u - weakHelmLiftCB hL hk g hg‖ ≤ (1 / 2) * ‖u‖ := by
      rw [hdiff_eq, norm_neg]
      calc ‖helmGreenCB hL hk _ _‖
          ≤ helmGreenSupConst L k * (((N : ℝ) + 1) * M_a * (2 * R) * ‖u‖) := hG
        _ = (helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * R)) * ‖u‖ := by ring
        _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hself (norm_nonneg _)
    have htri : ‖u‖ ≤ ‖weakHelmLiftCB hL hk g hg‖ + ‖u - weakHelmLiftCB hL hk g hg‖ := by
      simpa using norm_add_le (weakHelmLiftCB hL hk g hg) (u - weakHelmLiftCB hL hk g hg)
    linarith
  refine ⟨hu_le2r, ?_⟩
  rw [hdiff_eq, norm_neg]
  have hF2 : ∀ x ∈ closedBox3 L,
      |polyNonlin N a (extBox3 hL u) x| ≤ ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := fun x hx =>
    abs_polyNonlin_le hMa (by positivity) h2r_le1 (fun j hj => ha_b j hj x hx)
      ((abs_extBox3_le_norm hL u x).trans hu_le2r)
  have hG2 := norm_helmGreenCB_le hL hk (by positivity)
    (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) hF2
  linarith

/-- **Inductive Difference-Cancellation Theorem for Nonlinear Helmholtz:**
If `a_j = b_j` on `closedBox3 L` for all `2 ≤ j < m` (`2 ≤ m ≤ N`), then
`‖u_a - u_b‖_∞ ≤ 4 * helmGreenSupConst L k * (N + 1) * M_a * (2 r)^m`. -/
theorem weakHelmPolySolC_sub_bound_of_agree_lt
    {L M_a k r : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    {N m : ℕ} (_hm2 : 2 ≤ m) (_hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    (hgr : ‖weakHelmLiftCB hL hk g hg‖ ≤ r) (hrR : r ≤ helmPolyRadius L M_a N k) :
    ‖weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm -
      weakHelmPolySolC hL hk hMa N hb_c hb_b hg hsm‖ ≤
      4 * helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ m := by
  set R := helmPolyRadius L M_a N k
  have hR_pos : 0 < R := helmPolyRadius_pos hMa hk.1.le N
  have h2R_le1 : 2 * R ≤ 1 := helmPolyRadius_two_mul_le_one hMa hk.1.le N
  have h2r_le1 : 2 * r ≤ 1 := by linarith
  set ua := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
  set ub := weakHelmPolySolC hL hk hMa N hb_c hb_b hg hsm
  have hua_bd : ‖ua‖ ≤ 2 * r :=
    (weakHelmPolySolC_approx_bounds hL hk hMa hr N ha_c ha_b hg hsm hgr hrR).1
  have hub_bd : ‖ub‖ ≤ 2 * r :=
    (weakHelmPolySolC_approx_bounds hL hk hMa hr N hb_c hb_b hg hsm hgr hrR).1
  have hdiff_eq : ua - ub =
      helmGreenCB hL hk
        (fun x => polyNonlin N b (extBox3 hL ub) x - polyNonlin N a (extBox3 hL ua) x)
        ((continuous_polyNonlin hb_c (continuous_extBox3 hL ub)).sub
          (continuous_polyNonlin ha_c (continuous_extBox3 hL ua))) := by
    ext x
    simp only [ContinuousMap.sub_apply, helmGreenCB, ContinuousMap.coe_mk]
    rw [weakHelmPolySolC_eq hL hk hMa N ha_c ha_b hg hsm x,
      weakHelmPolySolC_eq hL hk hMa N hb_c hb_b hg hsm x,
      sub_sub_sub_cancel_left, ← helmGreenC_sub hL hk
        (continuous_polyNonlin hb_c (continuous_extBox3 hL ub))
        (continuous_polyNonlin ha_c (continuous_extBox3 hL ua))]
  have hF_diff : ∀ x ∈ closedBox3 L,
      |polyNonlin N b (extBox3 hL ub) x - polyNonlin N a (extBox3 hL ua) x| ≤
        ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ +
          2 * ((N : ℝ) + 1) * M_a * (2 * r) ^ m := fun x hx => by
    unfold polyNonlin
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.Icc 2 N,
        |b j x * (extBox3 hL ub x) ^ j - a j x * (extBox3 hL ua x) ^ j| ≤
          (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ m := fun j hj => by
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
      by_cases hjm : j < m
      · rw [← hagree j hj2 hjm x hx, ← mul_sub, abs_mul]
        have hdiff := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * R)
          ((abs_extBox3_le_norm hL ub x).trans (hub_bd.trans (by linarith)))
          ((abs_extBox3_le_norm hL ua x).trans (hua_bd.trans (by linarith))) j
        have hpow : (2 * R) ^ (j - 1) ≤ 2 * R := by
          simpa using pow_le_pow_of_le_one (by positivity) h2R_le1 (by omega : 1 ≤ j - 1)
        have hsub : |extBox3 hL ub x - extBox3 hL ua x| ≤ ‖ua - ub‖ := by
          rw [extBox3_eq_on hL ub hx, extBox3_eq_on hL ua hx, abs_sub_comm]
          exact ContinuousMap.norm_coe_le_norm (ua - ub) ⟨x, hx⟩
        have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
        have h1 : |a j x| * |(extBox3 hL ub x) ^ j - (extBox3 hL ua x) ^ j| ≤
            (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ := by
          calc |a j x| * |(extBox3 hL ub x) ^ j - (extBox3 hL ua x) ^ j|
              ≤ M_a * ((j : ℝ) * (2 * R) ^ (j - 1) * |extBox3 hL ub x - extBox3 hL ua x|) :=
                mul_le_mul (ha_b j hj x hx) hdiff (abs_nonneg _) hMa
            _ ≤ M_a * ((N : ℝ) * (2 * R) * ‖ua - ub‖) := by
                refine mul_le_mul_of_nonneg_left ?_ hMa
                exact mul_le_mul
                  (mul_le_mul hj_le hpow (by positivity) (Nat.cast_nonneg N))
                  hsub (abs_nonneg _) (by positivity)
            _ = (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ := by ring
        have h2 : 0 ≤ 2 * M_a * (2 * r) ^ m := by positivity
        linarith
      · have hmj : m ≤ j := by omega
        have hb_term : |b j x * (extBox3 hL ub x) ^ j| ≤ M_a * (2 * r) ^ m := by
          rw [abs_mul, abs_pow]
          have hpow : |extBox3 hL ub x| ^ j ≤ (2 * r) ^ m :=
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_extBox3_le_norm hL ub x).trans hub_bd) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r_le1 hmj)
          exact mul_le_mul (hb_b j hj x hx) hpow (by positivity) hMa
        have ha_term : |a j x * (extBox3 hL ua x) ^ j| ≤ M_a * (2 * r) ^ m := by
          rw [abs_mul, abs_pow]
          have hpow : |extBox3 hL ua x| ^ j ≤ (2 * r) ^ m :=
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_extBox3_le_norm hL ua x).trans hua_bd) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r_le1 hmj)
          exact mul_le_mul (ha_b j hj x hx) hpow (by positivity) hMa
        have htri := abs_sub (b j x * (extBox3 hL ub x) ^ j) (a j x * (extBox3 hL ua x) ^ j)
        have hnn : 0 ≤ (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ := by positivity
        linarith
    calc |∑ j ∈ Finset.Icc 2 N, (b j x * (extBox3 hL ub x) ^ j - a j x * (extBox3 hL ua x) ^ j)|
        ≤ ∑ j ∈ Finset.Icc 2 N,
            |b j x * (extBox3 hL ub x) ^ j - a j x * (extBox3 hL ua x) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 2 N,
            ((N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ m) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 N).card : ℝ) *
            ((N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ m) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) *
            ((N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ m) :=
          mul_le_mul_of_nonneg_right (card_Icc_two_le N) (by positivity)
      _ = ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ +
            2 * ((N : ℝ) + 1) * M_a * (2 * r) ^ m := by ring
  have hG := norm_helmGreenCB_le hL hk (by positivity)
    (f := fun x => polyNonlin N b (extBox3 hL ub) x - polyNonlin N a (extBox3 hL ua) x)
    ((continuous_polyNonlin hb_c (continuous_extBox3 hL ub)).sub
      (continuous_polyNonlin ha_c (continuous_extBox3 hL ua))) hF_diff
  rw [← hdiff_eq] at hG
  have hfac := helmPoly_contraction_const_le (L := L) hMa hk.1.le N
  have hhalf : helmGreenSupConst L k * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖) ≤
      (1 / 2) * ‖ua - ub‖ := by
    calc helmGreenSupConst L k * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖)
        = (helmGreenSupConst L k * ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R)) * ‖ua - ub‖ := by ring
      _ ≤ (1 / 2) * ‖ua - ub‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have hsplit : helmGreenSupConst L k * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ +
        2 * ((N : ℝ) + 1) * M_a * (2 * r) ^ m) =
      helmGreenSupConst L k * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖) +
        2 * helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ m := by ring
  linarith

/-- Uniform polynomial-in-`k` error coefficient `C_err(L, M_a, N, k)` for `m`-th order
linearization. -/
def helmErrConst (L M_a : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 +
    2 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 +
    2 * ((N : ℝ) + 1) * M_a

lemma helmErrConst_nonneg {L M_a k : ℝ} (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    0 ≤ helmErrConst L M_a N k := by
  unfold helmErrConst
  have hG := helmGreenSupConst_nonneg L hk
  positivity

/-- `k`-independent polynomial prefactor for
`helmErrConst L M_a N k ≤ helmErrPolyCoeff * (1 + k)²`. -/
def helmErrPolyCoeff (L M_a : ℝ) (N : ℕ) : ℝ :=
  4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) * helmGreenPolyCoeff L * M_a ^ 2 +
    2 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenPolyCoeff L * M_a ^ 2 +
    2 * ((N : ℝ) + 1) * M_a

lemma helmErrPolyCoeff_nonneg {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) :
    0 ≤ helmErrPolyCoeff L M_a N := by
  unfold helmErrPolyCoeff
  have hG := helmGreenPolyCoeff_nonneg L
  positivity

lemma helmErrConst_le_poly {L M_a k : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hk : 0 ≤ k) (N : ℕ) :
    helmErrConst L M_a N k ≤ helmErrPolyCoeff L M_a N * (1 + k) ^ 2 := by
  unfold helmErrConst helmErrPolyCoeff
  have hG := helmGreenSupConst_le_poly hL hk
  have h1k : (1 : ℝ) ≤ (1 + k) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hG
      (show (0 : ℝ) ≤ 4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) by positivity))
    (sq_nonneg M_a)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hG
      (show (0 : ℝ) ≤ 2 * ((N : ℝ) + 1) * (N : ℝ) by positivity))
    (sq_nonneg M_a)
  have h3 := mul_le_mul_of_nonneg_left h1k (show (0 : ℝ) ≤ 2 * ((N : ℝ) + 1) * M_a by positivity)
  linarith

/-- Pointwise `O(r^{m+1})` residual bound for `F_a(u_a) - F_b(u_b) - (a_m - b_m) u₀^m`. -/
theorem helmPolyNonlin_diff_linearization_err_le
    {L M_a k r : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hr : 0 ≤ r)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k)
    (hgr : ‖weakHelmLiftCB hL hk g hg‖ ≤ r) (hrR : r ≤ helmPolyRadius L M_a N k)
    {x : R3} (hx : x ∈ closedBox3 L) :
    let ua := weakHelmPolySolC hL hk hMa N ha_c ha_b hg hsm
    let ub := weakHelmPolySolC hL hk hMa N hb_c hb_b hg hsm
    |(polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a m x - b m x) * (weakHelmLiftC L k g x) ^ m| ≤
      helmErrConst L M_a N k * (2 * r) ^ (m + 1) := by
  intro ua ub
  set R := helmPolyRadius L M_a N k
  have h2R_le1 : 2 * R ≤ 1 := helmPolyRadius_two_mul_le_one hMa hk.1.le N
  have h2r_le1 : 2 * r ≤ 1 := by linarith
  have hG_nn : 0 ≤ helmGreenSupConst L k := helmGreenSupConst_nonneg L hk.1.le
  have ⟨hua_bd, hua_apx⟩ :=
    weakHelmPolySolC_approx_bounds hL hk hMa hr N ha_c ha_b hg hsm hgr hrR
  have ⟨hub_bd, hub_apx⟩ :=
    weakHelmPolySolC_approx_bounds hL hk hMa hr N hb_c hb_b hg hsm hgr hrR
  have hsub_bd := weakHelmPolySolC_sub_bound_of_agree_lt hL hk hMa hr hm2 hmN
    ha_c hb_c ha_b hb_b hagree hg hsm hgr hrR
  have hu0_x : |weakHelmLiftC L k g x| ≤ 2 * r := by
    have h1 := ContinuousMap.norm_coe_le_norm (weakHelmLiftCB hL hk g hg) ⟨x, hx⟩
    have h2 : |weakHelmLiftC L k g x| ≤ r := by simpa [weakHelmLiftCB] using h1.trans hgr
    linarith
  have hua_x : |extBox3 hL ua x| ≤ 2 * r := (abs_extBox3_le_norm hL ua x).trans hua_bd
  have hub_x : |extBox3 hL ub x| ≤ 2 * r := (abs_extBox3_le_norm hL ub x).trans hub_bd
  have hdiff_x : |extBox3 hL ua x - extBox3 hL ub x| ≤
      4 * helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ m := by
    rw [extBox3_eq_on hL ua hx, extBox3_eq_on hL ub hx]
    exact (ContinuousMap.norm_coe_le_norm (ua - ub) ⟨x, hx⟩).trans hsub_bd
  have hua0_x : |extBox3 hL ua x - weakHelmLiftC L k g x| ≤
      helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := by
    rw [extBox3_eq_on hL ua hx]
    have := ContinuousMap.norm_coe_le_norm (ua - weakHelmLiftCB hL hk g hg) ⟨x, hx⟩
    simpa [weakHelmLiftCB] using this.trans hua_apx
  have hub0_x : |extBox3 hL ub x - weakHelmLiftC L k g x| ≤
      helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := by
    rw [extBox3_eq_on hL ub hx]
    have := ContinuousMap.norm_coe_le_norm (ub - weakHelmLiftCB hL hk g hg) ⟨x, hx⟩
    simpa [weakHelmLiftCB] using this.trans hub_apx
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hsplit : (polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a m x - b m x) * (weakHelmLiftC L k g x) ^ m =
      (a m x * ((extBox3 hL ua x) ^ m - (weakHelmLiftC L k g x) ^ m) -
        b m x * ((extBox3 hL ub x) ^ m - (weakHelmLiftC L k g x) ^ m)) +
      ∑ j ∈ (Finset.Icc 2 N).erase m,
        (a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j) := by
    unfold polyNonlin
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hm_mem]; ring
  rw [hsplit]
  have hm_term : |a m x * ((extBox3 hL ua x) ^ m - (weakHelmLiftC L k g x) ^ m) -
        b m x * ((extBox3 hL ub x) ^ m - (weakHelmLiftC L k g x) ^ m)| ≤
      2 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 * (2 * r) ^ (m + 1) := by
    have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hpow_m : (2 * r) ^ (m - 1) * (2 * r) ^ 2 = (2 * r) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have ha_m : |a m x * ((extBox3 hL ua x) ^ m - (weakHelmLiftC L k g x) ^ m)| ≤
        ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 * (2 * r) ^ (m + 1) := by
      rw [abs_mul]
      have hd := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * r) hua_x hu0_x m
      calc |a m x| * |(extBox3 hL ua x) ^ m - (weakHelmLiftC L k g x) ^ m|
          ≤ M_a * ((m : ℝ) * (2 * r) ^ (m - 1) * |extBox3 hL ua x - weakHelmLiftC L k g x|) :=
            mul_le_mul (ha_b m hm_mem x hx) hd (abs_nonneg _) hMa
        _ ≤ M_a * ((N : ℝ) * (2 * r) ^ (m - 1) *
              (helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hMa
            exact mul_le_mul (mul_le_mul_of_nonneg_right hm_le (by positivity))
              hua0_x (abs_nonneg _) (by positivity)
        _ = ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 *
              ((2 * r) ^ (m - 1) * (2 * r) ^ 2) := by ring
        _ = _ := by rw [hpow_m]
    have hb_m : |b m x * ((extBox3 hL ub x) ^ m - (weakHelmLiftC L k g x) ^ m)| ≤
        ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 * (2 * r) ^ (m + 1) := by
      rw [abs_mul]
      have hd := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * r) hub_x hu0_x m
      calc |b m x| * |(extBox3 hL ub x) ^ m - (weakHelmLiftC L k g x) ^ m|
          ≤ M_a * ((m : ℝ) * (2 * r) ^ (m - 1) * |extBox3 hL ub x - weakHelmLiftC L k g x|) :=
            mul_le_mul (hb_b m hm_mem x hx) hd (abs_nonneg _) hMa
        _ ≤ M_a * ((N : ℝ) * (2 * r) ^ (m - 1) *
              (helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hMa
            exact mul_le_mul (mul_le_mul_of_nonneg_right hm_le (by positivity))
              hub0_x (abs_nonneg _) (by positivity)
        _ = ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 *
              ((2 * r) ^ (m - 1) * (2 * r) ^ 2) := by ring
        _ = _ := by rw [hpow_m]
    exact (abs_sub _ _).trans (by linarith)
  have hother_term : ∀ j ∈ (Finset.Icc 2 N).erase m,
      |a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j| ≤
        (4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 + 2 * M_a) *
          (2 * r) ^ (m + 1) := fun j hj => by
    have hjm_ne : j ≠ m := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ Finset.Icc 2 N := (Finset.mem_erase.mp hj).2
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj_mem).2
    by_cases hlt : j < m
    · rw [hagree j hj2 hlt x hx, ← mul_sub, abs_mul]
      have hd := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * r) hua_x hub_x j
      have hpow : (2 * r) ^ (j - 1) ≤ 2 * r := by
        simpa using pow_le_pow_of_le_one (by positivity) h2r_le1 (by omega : 1 ≤ j - 1)
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
      have h1 : |b j x| * |(extBox3 hL ua x) ^ j - (extBox3 hL ub x) ^ j| ≤
          4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 * (2 * r) ^ (m + 1) := by
        calc |b j x| * |(extBox3 hL ua x) ^ j - (extBox3 hL ub x) ^ j|
            ≤ M_a * ((j : ℝ) * (2 * r) ^ (j - 1) * |extBox3 hL ua x - extBox3 hL ub x|) :=
              mul_le_mul (hb_b j hj_mem x hx) hd (abs_nonneg _) hMa
          _ ≤ M_a * ((N : ℝ) * (2 * r) *
                (4 * helmGreenSupConst L k * ((N : ℝ) + 1) * M_a * (2 * r) ^ m)) := by
              refine mul_le_mul_of_nonneg_left ?_ hMa
              exact mul_le_mul (mul_le_mul hj_le hpow (by positivity) (Nat.cast_nonneg N))
                hdiff_x (abs_nonneg _) (by positivity)
          _ = 4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 *
                ((2 * r) * (2 * r) ^ m) := by ring
          _ = _ := by rw [← pow_succ']
      have h2 : 0 ≤ 2 * M_a * (2 * r) ^ (m + 1) := by positivity
      linarith
    · have hm1j : m + 1 ≤ j := by omega
      have ha_j : |a j x * (extBox3 hL ua x) ^ j| ≤ M_a * (2 * r) ^ (m + 1) := by
        rw [abs_mul, abs_pow]
        have hpow : |extBox3 hL ua x| ^ j ≤ (2 * r) ^ (m + 1) :=
          (pow_le_pow_left₀ (abs_nonneg _) hua_x j).trans
            (pow_le_pow_of_le_one (by positivity) h2r_le1 hm1j)
        exact mul_le_mul (ha_b j hj_mem x hx) hpow (by positivity) hMa
      have hb_j : |b j x * (extBox3 hL ub x) ^ j| ≤ M_a * (2 * r) ^ (m + 1) := by
        rw [abs_mul, abs_pow]
        have hpow : |extBox3 hL ub x| ^ j ≤ (2 * r) ^ (m + 1) :=
          (pow_le_pow_left₀ (abs_nonneg _) hub_x j).trans
            (pow_le_pow_of_le_one (by positivity) h2r_le1 hm1j)
        exact mul_le_mul (hb_b j hj_mem x hx) hpow (by positivity) hMa
      have htri := abs_sub (a j x * (extBox3 hL ua x) ^ j) (b j x * (extBox3 hL ub x) ^ j)
      have hnn : 0 ≤ 4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 *
          (2 * r) ^ (m + 1) := by positivity
      linarith
  have hsum_other : |∑ j ∈ (Finset.Icc 2 N).erase m,
        (a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j)| ≤
      (4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 +
        2 * ((N : ℝ) + 1) * M_a) * (2 * r) ^ (m + 1) := by
    have hcard : (((Finset.Icc 2 N).erase m).card : ℝ) ≤ (N : ℝ) + 1 :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset m _))).trans (card_Icc_two_le N)
    calc |∑ j ∈ (Finset.Icc 2 N).erase m, _|
        ≤ ∑ j ∈ (Finset.Icc 2 N).erase m,
            |a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ (Finset.Icc 2 N).erase m,
            (4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 + 2 * M_a) *
              (2 * r) ^ (m + 1) := Finset.sum_le_sum hother_term
      _ = (((Finset.Icc 2 N).erase m).card : ℝ) *
            ((4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 + 2 * M_a) *
              (2 * r) ^ (m + 1)) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) *
            ((4 * ((N : ℝ) + 1) * (N : ℝ) * helmGreenSupConst L k * M_a ^ 2 + 2 * M_a) *
              (2 * r) ^ (m + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  unfold helmErrConst
  exact (abs_add_le _ _).trans (by linarith)

private lemma helmOpR_smul_sum_eq_zero {L k ε : ℝ} {m : ℕ}
    {f : Fin m → R3 → ℝ} (hf_cd : ∀ i : Fin m, ContDiff ℝ 2 (f i))
    (hf_helm : ∀ i : Fin m, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0)
    (S : Finset (Fin m)) {y : R3} (hy : y ∈ closedBox3 L) :
    helmOpR k (fun x => ε * ∑ i ∈ S, f i x) y = 0 := by
  have hdir : ∀ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (fun x => ε * ∑ i ∈ S, f i x)) y =
      ε * ∑ i ∈ S, dirDerivR b3 d (dirDerivR b3 d (f i)) y := fun d => by
    have hd1 : dirDerivR b3 d (fun x => ε * ∑ i ∈ S, f i x) =
        fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z := by
      ext z; unfold dirDerivR
      have hfd : HasFDerivAt (fun x => ε * ∑ i ∈ S, f i x)
          (ε • ∑ i ∈ S, fderiv ℝ (f i) z) z :=
        (HasFDerivAt.fun_sum fun i _ =>
          ((hf_cd i).differentiable (by norm_num) z).hasFDerivAt).const_mul ε
      rw [hfd.fderiv]; simp [sum_apply]
    rw [hd1]
    have hfd2 : HasFDerivAt (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z)
        (ε • ∑ i ∈ S, fderiv ℝ (dirDerivR b3 d (f i)) y) y := by
      have hcd1 : ∀ i, ContDiff ℝ 1 (dirDerivR b3 d (f i)) := fun i => by
        unfold dirDerivR
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 d)).contDiff.comp
          ((hf_cd i).fderiv_right (by norm_num))
      exact (HasFDerivAt.fun_sum fun i (_ : i ∈ S) =>
        ((hcd1 i).differentiable (by norm_num) y).hasFDerivAt).const_mul ε
    change (fderiv ℝ (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z) y) (b3 d) = _
    rw [hfd2.fderiv]; simp [sum_apply, dirDerivR]
  unfold helmOpR laplacianR
  simp_rw [hdir, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := S)]
  have hcomb : ε * ∑ i ∈ S, ∑ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (f i)) y +
      k ^ 2 * (ε * ∑ i ∈ S, f i y) =
      ε * ∑ i ∈ S, helmOpR k (f i) y := by
    unfold helmOpR laplacianR
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hcomb, Finset.sum_eq_zero fun i _ => hf_helm i y hy, mul_zero]

/-- **`m`-th Higher-Order Linearization Bound for Polynomial Nonlinear Helmholtz in 3D:**
If `a_j = b_j` on `closedBox3 L` for all `2 ≤ j < m` (`2 ≤ m ≤ N`), and the nonlinear weak `H¹`
Helmholtz DtN maps differ by at most `δ` on the `2^m` subset sums `g_S = ε ∑_{i ∈ S} f_i` against
a linear Helmholtz test `f₀` (`Δf₀ + k² f₀ = 0`), then:
`|∫_{Q_L} (a_m - b_m) f₀ ∏_{i : Fin m} f_i| ≤ (2^m / (m! ε^m)) δ +
  (2^m / m!) (L³ B helmErrConst(L, M_a, N, k) (2 m B)^{m+1}) ε`! -/
theorem helm_poly_higher_order_linearization_bound
    {L M_a k B ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hB : 0 ≤ B) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    {f₀ : R3 → ℝ} (hf₀_cd : ContDiff ℝ 2 f₀)
    (hf₀_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0)
    (hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B)
    {f : Fin m → R3 → ℝ} (hf_cd : ∀ i : Fin m, ContDiff ℝ 2 (f i))
    (hf_helm : ∀ i : Fin m, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0)
    (hf_b : ∀ i : Fin m, ∀ x ∈ closedBox3 L, |f i x| ≤ B)
    (hsmall_eps : ε * (m : ℝ) * B ≤ helmPolyRadius L M_a N k)
    (hDtN : ∀ (S : Finset (Fin m)),
      let gS : R3 → ℝ := fun x => ε * ∑ i ∈ S, f i x
      have hgS : ContDiff ℝ 2 gS := contDiff_const.mul (ContDiff.sum fun i _ => hf_cd i)
      have hS_sm : ‖weakHelmLiftCB hL hk gS hgS‖ ≤ helmPolyRadius L M_a N k := by
        rw [ContinuousMap.norm_le _ (helmPolyRadius_pos hMa hk.1.le N).le]
        intro x
        change |weakHelmLiftC L k gS x.1| ≤ _
        rw [weakHelmLiftC_eq_of_helmholtz
          (fun y hy => helmOpR_smul_sum_eq_zero hf_cd hf_helm S hy) x.1]
        rw [abs_mul, abs_of_pos hε]
        have hsum_le : |∑ i ∈ S, f i x.1| ≤ (m : ℝ) * B := by
          calc |∑ i ∈ S, f i x.1|
              ≤ ∑ i ∈ S, |f i x.1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hf_b i x.1 x.2
            _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)) hB
        calc ε * |∑ i ∈ S, f i x.1| ≤ ε * ((m : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
          _ = ε * (m : ℝ) * B := by ring
          _ ≤ helmPolyRadius L M_a N k := hsmall_eps
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))| ≤ δ) :
    |∫ x in boxSetND b3 L, (a m x - b m x) * f₀ x * ∏ i : Fin m, f i x| ≤
      ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * δ +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε := by
  have hhelmS : ∀ (S : Finset (Fin m)), ∀ y ∈ closedBox3 L,
      helmOpR k (fun x => ε * ∑ i ∈ S, f i x) y = 0 :=
    fun S _ hy => helmOpR_smul_sum_eq_zero hf_cd hf_helm S hy
  have hgS_cd : ∀ S : Finset (Fin m), ContDiff ℝ 2 (fun x => ε * ∑ i ∈ S, f i x) :=
    fun S => contDiff_const.mul (ContDiff.sum fun i _ => hf_cd i)
  have hS_norm : ∀ S : Finset (Fin m),
      ‖weakHelmLiftCB hL hk (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)‖ ≤ ε * (m : ℝ) * B := by
    intro S
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change |weakHelmLiftC L k (fun w => ε * ∑ i ∈ S, f i w) x.1| ≤ _
    rw [weakHelmLiftC_eq_of_helmholtz (hhelmS S) x.1, abs_mul, abs_of_pos hε]
    have hsum_le : |∑ i ∈ S, f i x.1| ≤ (m : ℝ) * B := by
      calc |∑ i ∈ S, f i x.1|
          ≤ ∑ i ∈ S, |f i x.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hf_b i x.1 x.2
        _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)) hB
    calc ε * |∑ i ∈ S, f i x.1| ≤ ε * ((m : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = ε * (m : ℝ) * B := by ring
  have hS_sm : ∀ S : Finset (Fin m),
      ‖weakHelmLiftCB hL hk (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)‖ ≤
        helmPolyRadius L M_a N k := fun S => (hS_norm S).trans hsmall_eps
  set errS : Finset (Fin m) → ℝ := fun S =>
    let ua := weakHelmPolySolC hL hk hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
    let ub := weakHelmPolySolC hL hk hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
    ∫ x in boxSetND b3 L,
      ((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m) * f₀ x
  set mainS : Finset (Fin m) → ℝ := fun S =>
    ∫ x in boxSetND b3 L, (a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m * f₀ x
  have hvol_box : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    rw [volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hDtN_eq : ∀ S : Finset (Fin m),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) =
      mainS S + errS S := fun S => by
    rw [weakHelmPolyDtN_helmholtz_test_eq hL hk hMa N ha_c ha_b (hgS_cd S) hf₀_cd hf₀_helm
        (hS_sm S),
      weakHelmPolyDtN_helmholtz_test_eq hL hk hMa N hb_c hb_b (hgS_cd S) hf₀_cd hf₀_helm
        (hS_sm S)]
    dsimp only [mainS, errS]
    set ua := weakHelmPolySolC hL hk hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
    set ub := weakHelmPolySolC hL hk hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
    have hi1 := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => polyNonlin N a (extBox3 hL ua) x * f₀ x)
      ((continuous_polyNonlin ha_c (continuous_extBox3 hL ua)).mul hf₀_cd.continuous)
    have hi2 := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => polyNonlin N b (extBox3 hL ub) x * f₀ x)
      ((continuous_polyNonlin hb_c (continuous_extBox3 hL ub)).mul hf₀_cd.continuous)
    have hi_m := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => (a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m * f₀ x)
      ((((ha_c m hm_mem).sub (hb_c m hm_mem)).mul ((hgS_cd S).continuous.pow m)).mul
        hf₀_cd.continuous)
    have hi_e := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => ((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m) * f₀ x)
      ((((continuous_polyNonlin ha_c (continuous_extBox3 hL ua)).sub
        (continuous_polyNonlin hb_c (continuous_extBox3 hL ub))).sub
        (((ha_c m hm_mem).sub (hb_c m hm_mem)).mul ((hgS_cd S).continuous.pow m))).mul
        hf₀_cd.continuous)
    have hcancel :
        ((⟪h1GradLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1GradLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ -
            k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1ValLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ) +
          ∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL ua) x * f₀ x) -
        ((⟪h1GradLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1GradLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ -
            k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
              h1ValLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ) +
          ∫ x in boxSetND b3 L, polyNonlin N b (extBox3 hL ub) x * f₀ x) =
        (∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL ua) x * f₀ x) -
        (∫ x in boxSetND b3 L, polyNonlin N b (extBox3 hL ub) x * f₀ x) := by ring
    rw [hcancel, ← integral_sub hi1 hi2, ← integral_add hi_m hi_e]
    refine setIntegral_congr_fun hX fun x _ => by ring
  have herr_bd : ∀ S : Finset (Fin m),
      |errS S| ≤ L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) *
        ε ^ (m + 1) := fun S => by
    dsimp only [errS]
    set ua := weakHelmPolySolC hL hk hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
    set ub := weakHelmPolySolC hL hk hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
    have hpt : ∀ x ∈ boxSetND b3 L,
        |((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
            (a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m) * f₀ x| ≤
          B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε ^ (m + 1) := fun x hx => by
      have hxcl := boxSetND_subset_closedBox3 L hx
      have hres := helmPolyNonlin_diff_linearization_err_le hL hk hMa (by positivity) hm2 hmN
        ha_c hb_c ha_b hb_b hagree (hgS_cd S) (hS_sm S) (hS_norm S) hsmall_eps hxcl
      dsimp only at hres
      rw [weakHelmLiftC_eq_of_helmholtz (hhelmS S) x] at hres
      rw [abs_mul]
      have hpow : (2 * (ε * (m : ℝ) * B)) ^ (m + 1) =
          (2 * (m : ℝ) * B) ^ (m + 1) * ε ^ (m + 1) := by
        rw [← mul_pow]; congr 1; ring
      calc _ ≤ (helmErrConst L M_a N k * (2 * (ε * (m : ℝ) * B)) ^ (m + 1)) * B :=
            mul_le_mul hres (hf₀_b x hxcl) (abs_nonneg _)
              (mul_nonneg (helmErrConst_nonneg hMa hk.1.le N) (by positivity))
        _ = B * helmErrConst L M_a N k * ((2 * (ε * (m : ℝ) * B)) ^ (m + 1)) := by ring
        _ = _ := by rw [hpow]; ring
    have hi_e := integrableOn_boxSetND_of_continuousR b3 L
      ((((continuous_polyNonlin ha_c (continuous_extBox3 hL ua)).sub
        (continuous_polyNonlin hb_c (continuous_extBox3 hL ub))).sub
        (((ha_c m hm_mem).sub (hb_c m hm_mem)).mul ((hgS_cd S).continuous.pow m))).mul
        hf₀_cd.continuous).abs
    calc |∫ x in boxSetND b3 L, _|
        ≤ ∫ x in boxSetND b3 L, |_ * f₀ x| := abs_integral_le_integral_abs
      _ ≤ ∫ _x in boxSetND b3 L,
            B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε ^ (m + 1) :=
          setIntegral_mono_on hi_e (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            hX hpt
      _ = L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε ^ (m + 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_box]; ring
  have hmain_alt : ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * mainS S =
      ((m.factorial : ℝ) * ε ^ m) *
        ∫ x in boxSetND b3 L, (a m x - b m x) * f₀ x * ∏ i : Fin m, f i x := by
    have hpull : ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * mainS S =
        ∫ x in boxSetND b3 L,
          ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
            ((a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m * f₀ x) := by
      simp_rw [mainS, ← integral_const_mul]
      rw [← sl_integral_finset_sum]
      intro S _
      exact integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul ((((ha_c m hm_mem).sub (hb_c m hm_mem)).mul
          ((hgS_cd S).continuous.pow m)).mul hf₀_cd.continuous))
    rw [hpull, ← integral_const_mul]
    refine setIntegral_congr_fun hX fun x _ => ?_
    have hinc := fin_inclusion_exclusion_pow m (fun i => f i x)
    have hfactor : ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
          ((a m x - b m x) * (ε * ∑ i ∈ S, f i x) ^ m * f₀ x) =
        ((a m x - b m x) * f₀ x * ε ^ m) *
          ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * (∑ i ∈ S, f i x) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by rw [mul_pow]; ring
    rw [hfactor, hinc]; ring
  have hcomb_alt :
      ((m.factorial : ℝ) * ε ^ m) *
        ∫ x in boxSetND b3 L, (a m x - b m x) * f₀ x * ∏ i : Fin m, f i x =
      (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
        (weakHelmPolyDtN hL hk hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakHelmPolyDtN hL hk hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))) -
      (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * errS S) := by
    rw [← hmain_alt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by rw [hDtN_eq S]; ring
  have hcard_pow : ((Finset.univ : Finset (Finset (Fin m))).card : ℝ) = (2 : ℝ) ^ m := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; push_cast; rfl
  have hsum_dtn : |∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
        (weakHelmPolyDtN hL hk hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakHelmPolyDtN hL hk hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))| ≤ (2 : ℝ) ^ m * δ := by
    calc _ ≤ ∑ S : Finset (Fin m), |(-1 : ℝ) ^ (m - S.card) * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin m), δ := Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hDtN S
      _ = (2 : ℝ) ^ m * δ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
  have hsum_err : |∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * errS S| ≤
      (2 : ℝ) ^ m * (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) *
        ε ^ (m + 1)) := by
    calc _ ≤ ∑ S : Finset (Fin m), |(-1 : ℝ) ^ (m - S.card) * errS S| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin m),
            L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε ^ (m + 1) :=
          Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herr_bd S
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
  have hfac_pos : 0 < (m.factorial : ℝ) * ε ^ m :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hε m)
  have htot : ((m.factorial : ℝ) * ε ^ m) *
        |∫ x in boxSetND b3 L, (a m x - b m x) * f₀ x * ∏ i : Fin m, f i x| ≤
      (2 : ℝ) ^ m * δ + (2 : ℝ) ^ m *
        (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε ^ (m + 1)) := by
    rw [← abs_of_pos hfac_pos, ← abs_mul, hcomb_alt]
    exact (abs_sub _ _).trans (add_le_add hsum_dtn hsum_err)
  have hdiv := (le_div_iff₀' hfac_pos).mpr htot
  refine hdiv.trans_eq ?_
  have hmfac_ne : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hεm_ne : ε ^ m ≠ 0 := (pow_pos hε m).ne'
  field_simp [hmfac_ne, hεm_ne]
  rw [pow_succ]; ring

/-! ### Section 4: Unified Helmholtz Exponential Probes, Regime A (Plane-Wave Hölder Stability
for `‖ξ‖ ≤ (m + 1) k`), and Regime B (Evanescent Helmholtz CGOs for `‖ξ‖ > (m + 1) k`) -/

/-- Exact Laplacian of `harmCosExp a b` whenever `⟪a, b⟫_ℝ = 0`:
`Δ(e^{⟪b, x⟫} cos(⟪a, x⟫)) = (‖b‖² - ‖a‖²) e^{⟪b, x⟫} cos(⟪a, x⟫)`. -/
lemma laplacianR_harmCosExp {a b : R3} (horth : ⟪a, b⟫_ℝ = 0) (x : R3) :
    laplacianR (harmCosExp a b) x = (‖b‖ ^ 2 - ‖a‖ ^ 2) * harmCosExp a b x := by
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (harmCosExp a b)) x =
      (b j ^ 2 - a j ^ 2) * harmCosExp a b x - 2 * a j * b j * harmSinExp a b x := fun j => by
    have hfun : dirDerivR b3 j (harmCosExp a b) =
        fun y => b j * harmCosExp a b y - a j * harmSinExp a b y :=
      funext (dirDerivR_harmCosExp a b j)
    rw [hfun]
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => b j * harmCosExp a b y - a j * harmSinExp a b y)
        (b j • fderiv ℝ (harmCosExp a b) x - a j • fderiv ℝ (harmSinExp a b) x) x :=
      (((contDiff_harmCosExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (b j)).sub
        (((contDiff_harmSinExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (a j))
    rw [hfd.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (harmCosExp a b) x (b3 j) = dirDerivR b3 j (harmCosExp a b) x := rfl
    have h2 : fderiv ℝ (harmSinExp a b) x (b3 j) = dirDerivR b3 j (harmSinExp a b) x := rfl
    rw [h1, h2, dirDerivR_harmCosExp, dirDerivR_harmSinExp]; ring
  unfold laplacianR
  simp_rw [hd2]
  have hsum_sq : ∑ j : Fin 3, (b j ^ 2 - a j ^ 2) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_ab : ∑ j : Fin 3, a j * b j = ⟪a, b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
  have hrearr : ∑ j : Fin 3, ((b j ^ 2 - a j ^ 2) * harmCosExp a b x -
      2 * a j * b j * harmSinExp a b x) =
      (∑ j : Fin 3, (b j ^ 2 - a j ^ 2)) * harmCosExp a b x -
        2 * (∑ j : Fin 3, a j * b j) * harmSinExp a b x := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrearr, hsum_sq, hsum_ab, horth]; ring

/-- Exact Laplacian of `harmSinExp a b` whenever `⟪a, b⟫_ℝ = 0`:
`Δ(e^{⟪b, x⟫} sin(⟪a, x⟫)) = (‖b‖² - ‖a‖²) e^{⟪b, x⟫} sin(⟪a, x⟫)`. -/
lemma laplacianR_harmSinExp {a b : R3} (horth : ⟪a, b⟫_ℝ = 0) (x : R3) :
    laplacianR (harmSinExp a b) x = (‖b‖ ^ 2 - ‖a‖ ^ 2) * harmSinExp a b x := by
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (harmSinExp a b)) x =
      (b j ^ 2 - a j ^ 2) * harmSinExp a b x + 2 * a j * b j * harmCosExp a b x := fun j => by
    have hfun : dirDerivR b3 j (harmSinExp a b) =
        fun y => b j * harmSinExp a b y + a j * harmCosExp a b y :=
      funext (dirDerivR_harmSinExp a b j)
    rw [hfun]
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => b j * harmSinExp a b y + a j * harmCosExp a b y)
        (b j • fderiv ℝ (harmSinExp a b) x + a j • fderiv ℝ (harmCosExp a b) x) x :=
      (((contDiff_harmSinExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (b j)).add
        (((contDiff_harmCosExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (a j))
    rw [hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (harmCosExp a b) x (b3 j) = dirDerivR b3 j (harmCosExp a b) x := rfl
    have h2 : fderiv ℝ (harmSinExp a b) x (b3 j) = dirDerivR b3 j (harmSinExp a b) x := rfl
    rw [h1, h2, dirDerivR_harmCosExp, dirDerivR_harmSinExp]; ring
  unfold laplacianR
  simp_rw [hd2]
  have hsum_sq : ∑ j : Fin 3, (b j ^ 2 - a j ^ 2) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_ab : ∑ j : Fin 3, a j * b j = ⟪a, b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
  have hrearr : ∑ j : Fin 3, ((b j ^ 2 - a j ^ 2) * harmSinExp a b x +
      2 * a j * b j * harmCosExp a b x) =
      (∑ j : Fin 3, (b j ^ 2 - a j ^ 2)) * harmSinExp a b x +
        2 * (∑ j : Fin 3, a j * b j) * harmCosExp a b x := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrearr, hsum_sq, hsum_ab, horth]; ring

lemma helmOpR_harmCosExp_eq_zero {k : ℝ} {a b : R3} (horth : ⟪a, b⟫_ℝ = 0)
    (hnorm : ‖a‖ ^ 2 - ‖b‖ ^ 2 = k ^ 2) (x : R3) :
    helmOpR k (harmCosExp a b) x = 0 := by
  unfold helmOpR
  rw [laplacianR_harmCosExp horth x]
  have h : ‖b‖ ^ 2 - ‖a‖ ^ 2 = -(k ^ 2) := by linarith
  rw [h]; ring

lemma helmOpR_harmSinExp_eq_zero {k : ℝ} {a b : R3} (horth : ⟪a, b⟫_ℝ = 0)
    (hnorm : ‖a‖ ^ 2 - ‖b‖ ^ 2 = k ^ 2) (x : R3) :
    helmOpR k (harmSinExp a b) x = 0 := by
  unfold helmOpR
  rw [laplacianR_harmSinExp horth x]
  have h : ‖b‖ ^ 2 - ‖a‖ ^ 2 = -(k ^ 2) := by linarith
  rw [h]; ring

/-- Boolean selector for real Helmholtz exponential probes
(`true ↦ harmCosExp`, `false ↦ harmSinExp`). -/
def helmExpProbe (a b : R3) (s : Bool) (x : R3) : ℝ :=
  if s then harmCosExp a b x else harmSinExp a b x

/-- Exact Euler product expansion of `exp(i ⟪∑ a_j, x⟫)` into `2^M` products of real Helmholtz
exponential probes whenever `∑ b_j = 0`. -/
lemma cexp_I_sum_eq_harmExp_bool_sum {M : ℕ} (a b : Fin M → R3)
    (hb0 : ∑ j : Fin M, b j = 0) (x : R3) :
    Complex.exp (Complex.I * (⟪∑ j : Fin M, a j, x⟫_ℝ : ℂ)) =
      ∑ σ : Fin M → Bool,
        (∏ j : Fin M, if σ j then (1 : ℂ) else Complex.I) *
        ((∏ j : Fin M, helmExpProbe (a j) (b j) (σ j) x : ℝ) : ℂ) := by
  have hsum_arg : Complex.I * (⟪∑ j : Fin M, a j, x⟫_ℝ : ℂ) =
      ∑ j : Fin M, ((⟪b j, x⟫_ℝ : ℂ) + (⟪a j, x⟫_ℝ : ℂ) * Complex.I) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have ha : (⟪∑ j : Fin M, a j, x⟫_ℝ : ℂ) = ∑ j : Fin M, (⟪a j, x⟫_ℝ : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
    have hb : ∑ j : Fin M, (⟪b j, x⟫_ℝ : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, ← sum_inner, hb0, inner_zero_left, Complex.ofReal_zero]
    rw [ha, hb, zero_add, mul_comm]
  rw [hsum_arg, Complex.exp_sum]
  have hfac : ∀ j : Fin M,
      Complex.exp ((⟪b j, x⟫_ℝ : ℂ) + (⟪a j, x⟫_ℝ : ℂ) * Complex.I) =
        ∑ s : Bool, (if s then (1 : ℂ) else Complex.I) *
          ((helmExpProbe (a j) (b j) s x : ℝ) : ℂ) := fun j => by
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Fintype.sum_bool]
    unfold helmExpProbe harmCosExp harmSinExp
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, Complex.ofReal_mul]
    ring
  simp_rw [hfac]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- **Unified Fourier-Mode Recovery Engine from ANY `(m + 1)`-Tuple of Helmholtz Exponential
Probes:** works identically for BOTH Regime A (real plane waves, `b = 0`, `B = 1`) and Regime B
(evanescent Helmholtz CGOs + `m - 1` plane waves)! -/
theorem helm_fourier_bound_of_decomp
    {L M_a k B Λ ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hB1 : 1 ≤ B) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (ξ : R3) (av bv : Fin (m + 1) → R3)
    (hsum_a : ∑ j : Fin (m + 1), av j = ξ)
    (hsum_b : ∑ j : Fin (m + 1), bv j = 0)
    (horth : ∀ j : Fin (m + 1), ⟪av j, bv j⟫_ℝ = 0)
    (hhelm_norm : ∀ j : Fin (m + 1), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2)
    (hexp_b : ∀ j : Fin (m + 1), ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B)
    (hgrad0 : 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ Λ ^ 2)
    (hsmall_eps : ε * (m : ℝ) * B ≤ helmPolyRadius L M_a N k) :
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤
      (2 : ℝ) ^ (m + 1) *
        (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) := by
  intro H
  have hB0 : 0 ≤ B := by linarith
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hprobe_cd : ∀ (j : Fin (m + 1)) (s : Bool), ContDiff ℝ 2 (helmExpProbe (av j) (bv j) s) :=
    fun j s => by
      cases s
      · exact contDiff_harmSinExp (av j) (bv j)
      · exact contDiff_harmCosExp (av j) (bv j)
  have hprobe_helm : ∀ (j : Fin (m + 1)) (s : Bool), ∀ x ∈ closedBox3 L,
      helmOpR k (helmExpProbe (av j) (bv j) s) x = 0 := fun j s x _ => by
    cases s
    · exact helmOpR_harmSinExp_eq_zero (horth j) (hhelm_norm j) x
    · exact helmOpR_harmCosExp_eq_zero (horth j) (hhelm_norm j) x
  have hprobe_b : ∀ (j : Fin (m + 1)) (s : Bool), ∀ x ∈ closedBox3 L,
      |helmExpProbe (av j) (bv j) s x| ≤ B := fun j s x hx => by
    cases s
    · unfold helmExpProbe harmSinExp
      simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans (hexp_b j x hx)
    · unfold helmExpProbe harmCosExp
      simp only [↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans (hexp_b j x hx)
  have hH1_0 : ∀ s : Bool,
      ‖embH1 L hL (helmExpProbe (av 0) (bv 0) s) ((hprobe_cd 0 s).of_le (by norm_num))‖ ≤ H := by
    intro s
    have hgrad_pt : ∀ x ∈ closedBox3 L,
        ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2 ≤ Λ ^ 2 * B ^ 2 := by
      intro x hx
      have hc2 : (harmCosExp (av 0) (bv 0) x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hprobe_b 0 true x hx) 2
        simpa [helmExpProbe, sq_abs] using h
      have hs2 : (harmSinExp (av 0) (bv 0) x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hprobe_b 0 false x hx) 2
        simpa [helmExpProbe, sq_abs] using h
      have hsq_d : ∀ d : Fin 3,
          (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2 ≤
            2 * (bv 0 d ^ 2 + av 0 d ^ 2) * B ^ 2 := fun d => by
        have hgd : gradVec (helmExpProbe (av 0) (bv 0) s) x d =
            dirDerivR b3 d (helmExpProbe (av 0) (bv 0) s) x := by
          simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
        rw [hgd]
        cases s
        · change (dirDerivR b3 d (harmSinExp (av 0) (bv 0)) x) ^ 2 ≤ _
          rw [dirDerivR_harmSinExp]
          have h1 : (bv 0 d * harmSinExp (av 0) (bv 0) x +
              av 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 ≤
              2 * ((bv 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 +
                (av 0 d * harmCosExp (av 0) (bv 0) x) ^ 2) := by
            nlinarith [sq_nonneg (bv 0 d * harmSinExp (av 0) (bv 0) x -
              av 0 d * harmCosExp (av 0) (bv 0) x)]
          have h2 : (bv 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 ≤ bv 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          have h3 : (av 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 ≤ av 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          linarith
        · change (dirDerivR b3 d (harmCosExp (av 0) (bv 0)) x) ^ 2 ≤ _
          rw [dirDerivR_harmCosExp]
          have h1 : (bv 0 d * harmCosExp (av 0) (bv 0) x -
              av 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 ≤
              2 * ((bv 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 +
                (av 0 d * harmSinExp (av 0) (bv 0) x) ^ 2) := by
            nlinarith [sq_nonneg (bv 0 d * harmCosExp (av 0) (bv 0) x +
              av 0 d * harmSinExp (av 0) (bv 0) x)]
          have h2 : (bv 0 d * harmCosExp (av 0) (bv 0) x) ^ 2 ≤ bv 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          have h3 : (av 0 d * harmSinExp (av 0) (bv 0) x) ^ 2 ≤ av 0 d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          linarith
      calc ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2
          ≤ ∑ d : Fin 3, 2 * (bv 0 d ^ 2 + av 0 d ^ 2) * B ^ 2 :=
            Finset.sum_le_sum fun d _ => hsq_d d
        _ = 2 * ((∑ d : Fin 3, av 0 d ^ 2) + (∑ d : Fin 3, bv 0 d ^ 2)) * B ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
        _ = 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) * B ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq (av 0), EuclideanSpace.norm_sq_eq (bv 0)]
            simp [Real.norm_eq_abs, sq_abs]
        _ ≤ Λ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hgrad0 (sq_nonneg B)
    have hsq : ‖embH1 L hL (helmExpProbe (av 0) (bv 0) s)
        ((hprobe_cd 0 s).of_le (by norm_num))‖ ^ 2 ≤ H ^ 2 := by
      rw [h1_norm_sq_eq L _, h1ValNormSq_embH1 hL _, h1GradNormSq_embH1 hL _]
      have hval_le : ∫ x in boxSetND b3 L, (helmExpProbe (av 0) (bv 0) s x) ^ 2 ≤
          L ^ 3 * B ^ 2 := by
        have hle := setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => (helmExpProbe (av 0) (bv 0) s x) ^ 2)
            ((hprobe_cd 0 s).continuous.pow 2))
          (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
          (measurableSet_boxSetND b3 L)
          (fun x hx => by
            have h := pow_le_pow_left₀ (abs_nonneg _)
              (hprobe_b 0 s x (boxSetND_subset_closedBox3 L hx)) 2
            rwa [sq_abs] at h)
        have hvol : ∫ _x in boxSetND b3 L, B ^ 2 = L ^ 3 * B ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
        linarith
      have hgrad_le : ∫ x in boxSetND b3 L,
          ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2 ≤
          L ^ 3 * (Λ ^ 2 * B ^ 2) := by
        have hcg : Continuous (fun x : R3 =>
            ∑ d : Fin 3, (gradVec (helmExpProbe (av 0) (bv 0) s) x d) ^ 2) :=
          sl_cont_finset_sum Finset.univ fun d _ =>
            (continuous_gradVec_coord_h1 ((hprobe_cd 0 s).of_le (by norm_num)) d).pow 2
        have hle := setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L hcg)
          (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
          (measurableSet_boxSetND b3 L)
          (fun x hx => hgrad_pt x (boxSetND_subset_closedBox3 L hx))
        have hvol : ∫ _x in boxSetND b3 L, Λ ^ 2 * B ^ 2 = L ^ 3 * (Λ ^ 2 * B ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
        linarith
      dsimp only [H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1L : 1 + Λ ^ 2 ≤ (1 + Λ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left h1L (mul_nonneg (pow_pos hL 3).le (sq_nonneg B))
      linarith
    have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
    calc ‖embH1 L hL (helmExpProbe (av 0) (bv 0) s) ((hprobe_cd 0 s).of_le (by norm_num))‖
        = Real.sqrt (‖embH1 L hL (helmExpProbe (av 0) (bv 0) s)
            ((hprobe_cd 0 s).of_le (by norm_num))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt hsq
      _ = H := Real.sqrt_sq hH_nn
  set Bound : ℝ := ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
        (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε
  have hσ_bd : ∀ σ : Fin (m + 1) → Bool,
      |∫ x in boxSetND b3 L,
          (a m x - b m x) * ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x| ≤ Bound := by
    intro σ
    have hprod_split : ∀ x : R3,
        (a m x - b m x) * ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x =
          (a m x - b m x) * helmExpProbe (av 0) (bv 0) (σ 0) x *
            ∏ i : Fin m, helmExpProbe (av i.succ) (bv i.succ) (σ i.succ) x := fun x => by
      rw [Fin.prod_univ_succ]; ring
    simp_rw [hprod_split]
    have hH_nn2 : 0 ≤ H := by dsimp only [H]; positivity
    have hlin := helm_poly_higher_order_linearization_bound hL hk hMa hB0 hε
      (mul_nonneg hδ hH_nn2) hm2 hmN ha_c hb_c ha_b hb_b hagree
      (hprobe_cd 0 (σ 0)) (hprobe_helm 0 (σ 0)) (hprobe_b 0 (σ 0))
      (fun i => hprobe_cd i.succ (σ i.succ))
      (fun i => hprobe_helm i.succ (σ i.succ))
      (fun i => hprobe_b i.succ (σ i.succ))
      hsmall_eps
      (fun S => (hDtN _ _ _ (hprobe_cd 0 (σ 0)) _).trans
        (mul_le_mul_of_nonneg_left (hH1_0 (σ 0)) hδ))
    exact hlin
  -- Expand `boxFourier3D L (a m - b m) (-ξ)` via `cexp_I_sum_eq_harmExp_bool_sum`:
  have hbox_eq : boxFourier3D L (fun x => a m x - b m x) (-ξ) =
      ∑ σ : Fin (m + 1) → Bool,
        (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
          ((∫ x in boxSetND b3 L,
            (a m x - b m x) * ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) := by
    unfold boxFourier3D
    change ∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a m x - b m x : ℝ) : ℂ) = _
    have hpt : ∀ x : R3,
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a m x - b m x : ℝ) : ℂ) =
          ∑ σ : Fin (m + 1) → Bool,
            (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
              (((a m x - b m x) *
                ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) := fun x => by
      rw [neg_neg, ← hsum_a, cexp_I_sum_eq_harmExp_bool_sum av bv hsum_b x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Complex.ofReal_mul]; ring
    simp_rw [hpt]
    rw [sl_integral_finset_sum Finset.univ
      (f := fun (σ : Fin (m + 1) → Bool) (x : R3) =>
        (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
          (((a m x - b m x) *
            ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ))
      (fun σ _ =>
        integrableOn_boxSetND_of_continuousC b3 L
          (f := fun x => (∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
            (((a m x - b m x) *
              ∏ j : Fin (m + 1), helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ))
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (((ha_c m hm_mem).sub (hb_c m hm_mem)).mul
              (sl_cont_finset_prod Finset.univ fun j _ => (hprobe_cd j (σ j)).continuous)))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_ofReal
  rw [hbox_eq]
  have hcard : ((Finset.univ : Finset (Fin (m + 1) → Bool)).card : ℝ) = (2 : ℝ) ^ (m + 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  calc ‖∑ σ : Fin (m + 1) → Bool, _‖
      ≤ ∑ σ : Fin (m + 1) → Bool,
          ‖(∏ j : Fin (m + 1), if σ j then (1 : ℂ) else Complex.I) *
            ((∫ x in boxSetND b3 L,
              (a m x - b m x) * ∏ j : Fin (m + 1),
                helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin (m + 1) → Bool, Bound := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
        have hprod1 : ∏ j : Fin (m + 1), ‖if σ j then (1 : ℂ) else Complex.I‖ = 1 :=
          Finset.prod_eq_one fun j _ => by cases σ j <;> simp
        rw [hprod1, one_mul]
        exact hσ_bd σ
    _ = (2 : ℝ) ^ (m + 1) * Bound := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- **Inductive 3D Sphere-Vector Sum Decomposition (`‖ξ‖ ≤ M k → ξ = ∑_{j=1}^M v_j, ‖v_j‖ = k`):**
Every frequency vector `ξ ∈ ℝ³` inside the ball of radius `M k` (`M ≥ 2`) decomposes as the sum of
`M` real Helmholtz wavevectors of exact norm `k`! -/
theorem exists_sphere_sum_eq :
    ∀ (M : ℕ), 2 ≤ M → ∀ {k : ℝ}, 0 < k → ∀ (ξ : R3), ‖ξ‖ ≤ (M : ℝ) * k →
      ∃ v : Fin M → R3, (∀ j : Fin M, ‖v j‖ = k) ∧ ∑ j : Fin M, v j = ξ := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro k hk ξ hξ
    have hu_ex : ∃ u : R3, ⟪ξ, u⟫_ℝ = 0 ∧ ‖u‖ = 1 := by
      by_cases h0 : ξ = 0
      · subst h0
        refine ⟨b3 0, by simp, ?_⟩
        exact b3.orthonormal.1 0
      · obtain ⟨w, hξw, hwn⟩ := exists_ortho_same_norm_R3 ξ
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
        refine ⟨(‖ξ‖⁻¹) • w, ?_, ?_⟩
        · rw [inner_smul_right, hξw, mul_zero]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), hwn,
            inv_mul_cancel₀ hξ_pos.ne']
    obtain ⟨u, hξu, hu1⟩ := hu_ex
    have hs_nn : 0 ≤ k ^ 2 - ‖ξ‖ ^ 2 / 4 := by
      have h1 : ‖ξ‖ ≤ 2 * k := by simpa using hξ
      have h2 := pow_le_pow_left₀ (norm_nonneg ξ) h1 2
      linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
    set s : ℝ := Real.sqrt (k ^ 2 - ‖ξ‖ ^ 2 / 4)
    let v : Fin 2 → R3 := fun j =>
      if j = 0 then (1 / 2 : ℝ) • ξ + s • u else (1 / 2 : ℝ) • ξ - s • u
    refine ⟨v, fun j => ?_, ?_⟩
    · have hsq_eq : ‖v j‖ ^ 2 = k ^ 2 := by
        fin_cases j
        · simp only [v, Fin.zero_eta, ↓reduceIte, norm_add_sq_real, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real, hξu, norm_smul, Real.norm_eq_abs, hu1]
          rw [mul_pow, mul_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            sq_abs, Real.sq_sqrt hs_nn]; ring
        · have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
          simp only [v, h10, ↓reduceIte, norm_sub_sq_real, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hξu, norm_smul, Real.norm_eq_abs, hu1]
          rw [mul_pow, mul_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            sq_abs, Real.sq_sqrt hs_nn]; ring
      nlinarith [norm_nonneg (v j)]
    · rw [Fin.sum_univ_two]
      simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have h1 : ((1 / 2 : ℝ) • ξ + s • u) + ((1 / 2 : ℝ) • ξ - s • u) =
          ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • ξ := by rw [add_smul]; abel
      rw [h1]; norm_num
  | succ n hn ih =>
    intro k hk ξ hξ
    have hlast_ex : ∃ vL : R3, ‖vL‖ = k ∧ ‖ξ - vL‖ ≤ (n : ℝ) * k := by
      by_cases hle : ‖ξ‖ ≤ k
      · refine ⟨k • b3 0, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, b3.orthonormal.1 0, mul_one]
        · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have htri := norm_sub_le ξ (k • b3 0)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, b3.orthonormal.1 0, mul_one] at htri
          nlinarith
      · push Not at hle
        have hξ_pos : 0 < ‖ξ‖ := hk.trans hle
        refine ⟨(k / ‖ξ‖) • ξ, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hk hξ_pos),
            div_mul_cancel₀ _ hξ_pos.ne']
        · have hsub : ξ - (k / ‖ξ‖) • ξ = (1 - k / ‖ξ‖) • ξ := by rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs]
          have hpos1 : 0 ≤ 1 - k / ‖ξ‖ := by
            rw [sub_nonneg, div_le_one hξ_pos]; exact hle.le
          rw [abs_of_nonneg hpos1, sub_mul, one_mul, div_mul_cancel₀ _ hξ_pos.ne']
          have hcast : ((n + 1 : ℕ) : ℝ) * k = (n : ℝ) * k + k := by push_cast; ring
          linarith
    obtain ⟨vL, hvL_norm, hrem_le⟩ := hlast_ex
    obtain ⟨v', hv'_norm, hv'_sum⟩ := ih hk (ξ - vL) hrem_le
    refine ⟨Fin.snoc v' vL, fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hvL_norm
      · simpa using hv'_norm i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hv'_sum, sub_add_cancel]

/-- `k`-independent prefactor for Regime A (`‖ξ‖ ≤ (m + 1) k`) unconditional Hölder stability. -/
def helmLowFreqConst (L M_a : ℝ) (N m : ℕ) : ℝ :=
  max ((2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) *
      (2 * Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)))
    (8 * M_a * L ^ 3 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1))

lemma helmLowFreqConst_nonneg {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N m : ℕ) :
    0 ≤ helmLowFreqConst L M_a N m := by
  unfold helmLowFreqConst
  have h1 := helmErrPolyCoeff_nonneg (L := L) hMa N
  exact le_trans (by positivity) (le_max_left _ _)

/-- **REGIME A (Unconditional Polynomial-in-`k` Hölder Fourier Stability on `‖ξ‖ ≤ (m + 1) k`):**
For EVERY `0 < δ`, EVERY spectral-gap wavenumber `k`, and EVERY `ξ` with `‖ξ‖ ≤ (m + 1) k`, real
Helmholtz plane waves yield ZERO exponential blowup:
`‖boxFourier3D L (a_m - b_m) (-ξ)‖ ≤ helmLowFreqConst L M_a N m * (1 + k)² * δ^{1/(m+1)}`! -/
theorem helm_fourier_holder_bound_low_freq
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hδ : 0 < δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ : R3} (hξ : ‖ξ‖ ≤ ((m : ℝ) + 1) * k) :
    ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤
      helmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) := by
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set R_k := helmPolyRadius L M_a N k
  have hRk_pos : 0 < R_k := helmPolyRadius_pos hMa hk.1.le N
  set ε₀ : ℝ := δ ^ (1 / ((m : ℝ) + 1))
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos hδ _
  by_cases hsm : ε₀ * (m : ℝ) ≤ R_k
  · -- Small-noise subcase `δ^{1/(m+1)} * m ≤ R_k`: apply real Helmholtz plane waves!
    have hξ_cast : ‖ξ‖ ≤ ((m + 1 : ℕ) : ℝ) * k := by push_cast; exact hξ
    obtain ⟨av, hav_norm, hav_sum⟩ := exists_sphere_sum_eq (m + 1) (by omega) hk.1 ξ hξ_cast
    have hfb := helm_fourier_bound_of_decomp hL hk hMa le_rfl (by linarith [hk.1] : 0 ≤ 2 * k)
      hε₀_pos hδ.le hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN ξ av (fun _ => 0) hav_sum
      (by simp) (fun j => by simp) (fun j => by simp [hav_norm j])
      (fun j x _ => by simp)
      (by rw [hav_norm 0, norm_zero]; nlinarith)
      (by simpa [mul_one] using hsm)
    dsimp only at hfb
    have hδ_pow : δ / ε₀ ^ m = ε₀ := by
      have h1 : ε₀ ^ m = δ ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
        dsimp only [ε₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; congr 1; ring
      calc δ / ε₀ ^ m = δ ^ (1 : ℝ) / δ ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
            rw [Real.rpow_one, h1]
        _ = δ ^ ((1 : ℝ) - (m : ℝ) / ((m : ℝ) + 1)) := (Real.rpow_sub hδ _ _).symm
        _ = ε₀ := by dsimp only [ε₀]; congr 1; field_simp [hm1_pos.ne']; ring
    have h12k : 1 + 2 * k ≤ 2 * (1 + k) ^ 2 := by nlinarith [hk.1]
    have hErr := helmErrConst_le_poly hL hMa hk.1.le N
    have hpow2 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hrew : (2 : ℝ) ^ (m + 1) *
        (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε₀ ^ m)) *
            (δ * (Real.sqrt (L ^ 3) * (1 + 2 * k) * 1)) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * 1 * helmErrConst L M_a N k * (2 * (m : ℝ) * 1) ^ (m + 1)) * ε₀) =
        ((2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ)) *
          (Real.sqrt (L ^ 3) * (1 + 2 * k) +
            L ^ 3 * helmErrConst L M_a N k * (2 * (m : ℝ)) ^ (m + 1)) * ε₀ := by
      have hterm1 : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε₀ ^ m)) *
          (δ * (Real.sqrt (L ^ 3) * (1 + 2 * k) * 1)) =
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.sqrt (L ^ 3) * (1 + 2 * k)) * (δ / ε₀ ^ m) := by
        ring
      rw [hterm1, hδ_pow, mul_add, ← mul_assoc, ← mul_assoc]
      have hfac1 : (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m / (m.factorial : ℝ)) =
          (2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) := by
        rw [← mul_div_assoc, hpow2]
      rw [hfac1]; ring
    rw [hrew] at hfb
    have hinner_le : Real.sqrt (L ^ 3) * (1 + 2 * k) +
          L ^ 3 * helmErrConst L M_a N k * (2 * (m : ℝ)) ^ (m + 1) ≤
        (2 * Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
          (1 + k) ^ 2 := by
      have hA : Real.sqrt (L ^ 3) * (1 + 2 * k) ≤ 2 * Real.sqrt (L ^ 3) * (1 + k) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h12k (Real.sqrt_nonneg (L ^ 3)); linarith
      have hB : L ^ 3 * helmErrConst L M_a N k * (2 * (m : ℝ)) ^ (m + 1) ≤
          L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1) * (1 + k) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hErr (pow_pos hL 3).le
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 * (m : ℝ)) ^ (m + 1))
        linarith
      linarith
    have hcoeff_le : (2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) *
        (2 * Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) ≤
        helmLowFreqConst L M_a N m := le_max_left _ _
    have h1 : ((2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ)) *
        (Real.sqrt (L ^ 3) * (1 + 2 * k) +
          L ^ 3 * helmErrConst L M_a N k * (2 * (m : ℝ)) ^ (m + 1)) * ε₀ ≤
        helmLowFreqConst L M_a N m * (1 + k) ^ 2 * ε₀ := by
      have ha := mul_le_mul_of_nonneg_left hinner_le (by positivity :
        0 ≤ (2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ))
      have hb := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg (1 + k))
      have hc : (2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) *
          ((2 * Real.sqrt (L ^ 3) +
            L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) * (1 + k) ^ 2) ≤
          helmLowFreqConst L M_a N m * (1 + k) ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right (ha.trans hc) hε₀_pos.le
    exact hfb.trans h1
  · -- Large-noise subcase `R_k < ε₀ * m`: trivial `L¹` bound `2 M_a L³ ≤ (2 M_a L³ m / R_k) ε₀`!
    push Not at hsm
    have htriv : ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤ 2 * M_a * L ^ 3 := by
      unfold boxFourier3D
      calc ‖∫ x in boxSetND b3 L,
              Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a m x - b m x : ℝ) : ℂ)‖
          ≤ ∫ x in boxSetND b3 L,
              ‖Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a m x - b m x : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in boxSetND b3 L, 2 * M_a := by
            refine setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR b3 L
                ((Complex.continuous_exp.comp
                  (continuous_const.mul (Complex.continuous_ofReal.comp
                    (innerSL ℝ (-(-ξ))).continuous))).mul
                  (Complex.continuous_ofReal.comp ((ha_c m hm_mem).sub (hb_c m hm_mem)))).norm)
              (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
              (measurableSet_boxSetND b3 L)
              (fun x hx => ?_)
            rw [norm_mul, show Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ) = (⟪-(-ξ), x⟫_ℝ : ℂ) * Complex.I
              by ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hxcl := boxSetND_subset_closedBox3 L hx
            exact (abs_sub _ _).trans (by linarith [ha_b m hm_mem x hxcl, hb_b m hm_mem x hxcl])
        _ = 2 * M_a * L ^ 3 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
              ENNReal.toReal_ofReal (by positivity)]; ring
    have h1_le : 1 ≤ R_k⁻¹ * (m : ℝ) * ε₀ := by
      have h1 : R_k / R_k ≤ (ε₀ * (m : ℝ)) / R_k :=
        div_le_div_of_nonneg_right hsm.le hRk_pos.le
      rw [div_self hRk_pos.ne'] at h1
      refine h1.trans_eq (by ring)
    have hRinv := helmPolyRadius_inv_le_poly hL hMa hk.1.le N
    have hcoeff_le : 8 * M_a * L ^ 3 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 *
        (helmGreenPolyCoeff L * M_a + 1) ≤ helmLowFreqConst L M_a N m := le_max_right _ _
    calc ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖
        ≤ 2 * M_a * L ^ 3 := htriv
      _ = (2 * M_a * L ^ 3) * 1 := (mul_one _).symm
      _ ≤ (2 * M_a * L ^ 3) * (R_k⁻¹ * (m : ℝ) * ε₀) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 2 * M_a * L ^ 3 * (m : ℝ) * R_k⁻¹ * ε₀ := by ring
      _ ≤ 2 * M_a * L ^ 3 * (m : ℝ) *
            (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1) * (1 + k) ^ 2) * ε₀ := by
          have ha := mul_le_mul_of_nonneg_left hRinv (by positivity : 0 ≤ 2 * M_a * L ^ 3 * (m : ℝ))
          exact mul_le_mul_of_nonneg_right ha hε₀_pos.le
      _ = (8 * M_a * L ^ 3 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1)) *
            (1 + k) ^ 2 * ε₀ := by ring
      _ ≤ helmLowFreqConst L M_a N m * (1 + k) ^ 2 * ε₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg (1 + k))) hε₀_pos.le

/-- **REGIME B (High-Frequency Evanescent Helmholtz CGOs + `m - 1` Real Plane Waves for
`‖ξ‖ > (m + 1) k`):**
Pairs two exact evanescent Helmholtz CGOs (with frequency `((‖ξ‖ - (m-1) k) / 2) • ξ/‖ξ‖` and
decay `η = √(((‖ξ‖ - (m-1) k) / 2)² - k²) ≤ ‖ξ‖ / 2`) with `m - 1` real plane waves
`(k / ‖ξ‖) • ξ`, recovering `boxFourier3D L (a_m - b_m) (-ξ)` with growth at most
`B = exp(√3 L ‖ξ‖ / 4)`! -/
theorem helm_fourier_cgo_bound_high_freq
    {L M_a k ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ : R3} (hξ : ((m : ℝ) + 1) * k < ‖ξ‖)
    (hsmall_eps :
      ε * (m : ℝ) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ helmPolyRadius L M_a N k) :
    let B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B
    ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤
      (2 : ℝ) ^ (m + 1) *
        (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) := by
  intro B H
  have hξ_pos : 0 < ‖ξ‖ := lt_trans (by have := hk.1; positivity) hξ
  set u : R3 := (‖ξ‖⁻¹) • ξ
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos),
      inv_mul_cancel₀ hξ_pos.ne']
  set r_cgo : ℝ := (‖ξ‖ - ((m : ℝ) - 1) * k) / 2
  have hrcgo_gt_k : k < r_cgo := by dsimp only [r_cgo]; linarith
  have hrcgo_pos : 0 < r_cgo := hk.1.trans hrcgo_gt_k
  have hrcgo_le : r_cgo ≤ ‖ξ‖ / 2 := by
    dsimp only [r_cgo]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hnn : 0 ≤ ((m : ℝ) - 1) * k := mul_nonneg (by linarith) hk.1.le
    linarith
  set η : ℝ := Real.sqrt (r_cgo ^ 2 - k ^ 2)
  have hη_sq : η ^ 2 = r_cgo ^ 2 - k ^ 2 := by
    dsimp only [η]; exact Real.sq_sqrt (by nlinarith [hk.1, hrcgo_gt_k])
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hη_le : η ≤ ‖ξ‖ / 2 := by
    have h1 : η ^ 2 ≤ (‖ξ‖ / 2) ^ 2 := by
      rw [hη_sq]
      have h2 := pow_le_pow_left₀ hrcgo_pos.le hrcgo_le 2
      nlinarith [sq_nonneg k]
    nlinarith [norm_nonneg ξ]
  obtain ⟨w0, huw0, hw0_norm⟩ := exists_ortho_same_norm_R3 u
  have hw0_one : ‖w0‖ = 1 := hw0_norm.trans hu_norm
  set v_cgo : R3 := r_cgo • u
  set w_cgo : R3 := η • w0
  set v_ext : R3 := k • u
  have hvcgo_norm : ‖v_cgo‖ = r_cgo := by
    dsimp only [v_cgo]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcgo_pos, hu_norm, mul_one]
  have hwcgo_norm : ‖w_cgo‖ = η := by
    dsimp only [w_cgo]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_nn, hw0_one, mul_one]
  have hvext_norm : ‖v_ext‖ = k := by
    dsimp only [v_ext]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk.1, hu_norm, mul_one]
  have hvw_orth : ⟪v_cgo, w_cgo⟫_ℝ = 0 := by
    dsimp only [v_cgo, w_cgo]; rw [inner_smul_left, inner_smul_right, huw0]; simp
  let j0 : Fin (m + 1) := ⟨0, by omega⟩
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have hv := congrArg Fin.val h; dsimp only [j0, j1] at hv; omega
  let av : Fin (m + 1) → R3 := fun j => if j = j0 ∨ j = j1 then v_cgo else v_ext
  let bv : Fin (m + 1) → R3 := fun j => if j = j0 then w_cgo else if j = j1 then -w_cgo else 0
  have hsum_a : ∑ j : Fin (m + 1), av j = ξ := by
    have hsplit := Finset.add_sum_erase Finset.univ av (Finset.mem_univ j0)
    have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
      Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) av hj1_mem
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, av j = ((m - 1 : ℕ) : ℝ) • v_ext := by
      have hcongr : ∑ j ∈ (Finset.univ.erase j0).erase j1, av j =
          ∑ _j ∈ (Finset.univ.erase j0).erase j1, v_ext := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [av, h0, h1]
      rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      congr 1
      have hc : ((Finset.univ.erase j0).erase j1).card = m - 1 := by
        rw [Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [hc]
    have hav0 : av j0 = v_cgo := by simp [av]
    have hav1 : av j1 = v_cgo := by simp [av]
    rw [← hsplit, ← hsplit2, hav0, hav1, hrest]
    have hvc : v_cgo = (r_cgo * ‖ξ‖⁻¹) • ξ := by dsimp only [v_cgo, u]; rw [smul_smul]
    have hve : v_ext = (k * ‖ξ‖⁻¹) • ξ := by dsimp only [v_ext, u]; rw [smul_smul]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hvc, hve, hm1_cast, smul_smul, ← add_smul, ← add_smul]
    have hcoeff : r_cgo * ‖ξ‖⁻¹ + (r_cgo * ‖ξ‖⁻¹ + ((m : ℝ) - 1) * (k * ‖ξ‖⁻¹)) = 1 := by
      dsimp only [r_cgo]; field_simp [hξ_pos.ne']; ring
    rw [hcoeff, one_smul]
  have hsum_b : ∑ j : Fin (m + 1), bv j = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ bv (Finset.mem_univ j0)
    have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
      Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) bv hj1_mem
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, bv j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have h0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [bv, h0, h1]
    have hbv0 : bv j0 = w_cgo := by simp [bv]
    have hbv1 : bv j1 = -w_cgo := by simp [bv, hj01.symm]
    rw [← hsplit, ← hsplit2, hbv0, hbv1, hrest, add_zero, add_neg_cancel]
  have horth : ∀ j : Fin (m + 1), ⟪av j, bv j⟫_ℝ = 0 := fun j => by
    by_cases h0 : j = j0
    · subst h0; simp only [av, bv, true_or, ↓reduceIte]; exact hvw_orth
    · by_cases h1 : j = j1
      · subst h1; simp only [av, bv, or_true, h0, ↓reduceIte, inner_neg_right, hvw_orth, neg_zero]
      · simp [av, bv, h0, h1]
  have hhelm_norm : ∀ j : Fin (m + 1), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2 := fun j => by
    by_cases h0 : j = j0
    · subst h0; simp only [av, bv, true_or, ↓reduceIte, hvcgo_norm, hwcgo_norm, hη_sq]; ring
    · by_cases h1 : j = j1
      · subst h1
        simp only [av, bv, or_true, h0, ↓reduceIte, norm_neg, hvcgo_norm, hwcgo_norm, hη_sq]; ring
      · simp [av, bv, h0, h1, hvext_norm]
  have hbox_norm : ∀ x ∈ closedBox3 L, ‖x‖ ≤ Real.sqrt 3 * L / 2 := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcb : ∀ d : Fin 3, |x d| ≤ L / 2 := fun d => by
        rcases hx with ⟨t, ht, rfl⟩
        have heq : (boxCoordEquiv b3 t) d = t d := by rw [← sl_inner_b3 d, boxCoordEquiv_inner]
        rw [heq]
        exact abs_le.mpr ⟨by linarith [(ht d (Set.mem_univ d)).1], (ht d (Set.mem_univ d)).2⟩
      have s0 : ‖x 0‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 0) 2
      have s1 : ‖x 1‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 1) 2
      have s2 : ‖x 2‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 2) 2
      have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hnn : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq hnn
  have hexp_b : ∀ j : Fin (m + 1), ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B := fun j x hx => by
    dsimp only [B]
    refine Real.exp_le_exp.mpr ?_
    have hbv_le : ‖bv j‖ ≤ ‖ξ‖ / 2 := by
      by_cases h0 : j = j0
      · subst h0; simp only [bv, ↓reduceIte, hwcgo_norm]; exact hη_le
      · by_cases h1 : j = j1
        · subst h1; simp only [bv, h0, ↓reduceIte, norm_neg, hwcgo_norm]; exact hη_le
        · simp only [bv, h0, h1, ↓reduceIte, norm_zero]; positivity
    calc ⟪bv j, x⟫_ℝ ≤ |⟪bv j, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖bv j‖ * ‖x‖ := abs_real_inner_le_norm (bv j) x
      _ ≤ (‖ξ‖ / 2) * (Real.sqrt 3 * L / 2) :=
          mul_le_mul hbv_le (hbox_norm x hx) (norm_nonneg x) (by positivity)
      _ = Real.sqrt 3 * L * ‖ξ‖ / 4 := by ring
  have hgrad0 : 2 * (‖av 0‖ ^ 2 + ‖bv 0‖ ^ 2) ≤ ‖ξ‖ ^ 2 := by
    have h0eq : (0 : Fin (m + 1)) = j0 := rfl
    rw [h0eq]
    simp only [av, bv, true_or, ↓reduceIte, hvcgo_norm, hwcgo_norm]
    have h1 := pow_le_pow_left₀ hrcgo_pos.le hrcgo_le 2
    have h2 := pow_le_pow_left₀ hη_nn hη_le 2
    linarith [show (‖ξ‖ / 2) ^ 2 = ‖ξ‖ ^ 2 / 4 by ring]
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  exact helm_fourier_bound_of_decomp hL hk hMa hB1 (norm_nonneg ξ) hε hδ hm2 hmN
    ha_c hb_c ha_b hb_b hagree hDtN ξ av bv hsum_a hsum_b horth hhelm_norm hexp_b hgrad0
    hsmall_eps

/-! ### Section 5: Headline Theorems — Uniform-in-`k` Hybrid Increasing Stability, Simultaneous
Inductive Uniqueness at Any Spectral-Gap `k`, and Concrete 3D Scalar Kerr Witness -/

private lemma rpow_six_mul_exp_neg_div_4m_le {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    t ^ 6 * Real.exp (-t / (4 * (m : ℝ))) ≤ 2949120 * (m : ℝ) ^ 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h6 := Real.pow_div_factorial_le_exp (t / (4 * (m : ℝ))) (by positivity) 6
  have hlb : t ^ 6 / (2949120 * (m : ℝ) ^ 6) ≤ Real.exp (t / (4 * (m : ℝ))) := by
    have hrew : (t / (4 * (m : ℝ))) ^ 6 / (Nat.factorial 6 : ℝ) =
        t ^ 6 / (2949120 * (m : ℝ) ^ 6) := by
      norm_num [Nat.factorial]; ring
    linarith
  have hneg : Real.exp (-t / (4 * (m : ℝ))) = (Real.exp (t / (4 * (m : ℝ))))⁻¹ := by
    rw [show (-t / (4 * (m : ℝ)) : ℝ) = -(t / (4 * (m : ℝ))) by ring, Real.exp_neg]
  rw [hneg]
  have hinv := inv_anti₀ (by positivity : 0 < t ^ 6 / (2949120 * (m : ℝ) ^ 6)) hlb
  rw [inv_div] at hinv
  calc t ^ 6 * (Real.exp (t / (4 * (m : ℝ))))⁻¹
      ≤ t ^ 6 * (2949120 * (m : ℝ) ^ 6 / t ^ 6) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2949120 * (m : ℝ) ^ 6 := mul_div_cancel₀ _ (pow_pos ht 6).ne'

/-- **HEADLINE THEOREM 1 (Uniform-in-`k` Wavenumber-Increasing `H⁻¹(Q_L)` Stability for the 3D
Polynomial Nonlinear Helmholtz / Scalar Kerr Problem from the Realizable Weak `H¹` DtN Map):**
For ANY `L > 0`, `M_a ≥ 0`, `0 < δ ≤ 1/4`, ANY spectral-gap wavenumber `k > 0`
(`IsHelmholtzSpectralGap L k`, e.g. `k = halfIntWavenumber L M` for ANY `M : ℕ`), ANY first
differing Taylor order `2 ≤ m ≤ N`, and ANY `C²` test function `φ` supported in `Q_L`:
$$\left|\int_{Q_L} (a_m - b_m)\,\varphi\right| \le
  \left(C_{\mathrm{holder}}\,(1 + k)^4\,\delta^{\frac{1}{m+1}} +
    \frac{C_{\mathrm{log}}}{(m + 1) k + \log(1/\delta) / (8 m (m + 2) L)}\right)
  \|\varphi\|_{H^1(Q_L)},$$
where **`C_holder` and `C_log` depend ONLY on `(L, M_a, N, m)` — completely independent of BOTH
wavenumber `k` and noise level `δ`**, with ZERO `e^{c k}` exponential blowup! -/
theorem nonlinear_helmholtz_increasing_stability_3D
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) :
    let D : ℝ := 8 * (m : ℝ) * ((m : ℝ) + 2) * L
    let A₀ : ℝ := 4 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1) *
      (1 + 1 / D) ^ 2
    let t₀ : ℝ := max 1 (384 * (m : ℝ) ^ 3 * A₀)
    let K_cgo : ℝ := (2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) *
      (Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1))
    let K_tot : ℝ := max (helmLowFreqConst L M_a N m) K_cgo * (1 + 1 / D) ^ 3
    let C_holder : ℝ := helmLowFreqConst L M_a N m * (((m : ℝ) + 1) / Real.pi) ^ (3 / 2 : ℝ)
    let C_log : ℝ := max
      ((2 / D) * (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
        4 * M_a * Real.sqrt (L ^ 3))
      (4 * M_a * Real.sqrt (L ^ 3) * t₀ / D)
    |∫ x in boxSetND b3 L, (a m x - b m x) * φ x| ≤
      (C_holder * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
        C_log / (((m : ℝ) + 1) * k + Real.log (1 / δ) / D)) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D A₀ t₀ K_cgo K_tot C_holder C_log
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hGC_nn : 0 ≤ helmGreenPolyCoeff L := helmGreenPolyCoeff_nonneg L
  have hEC_nn : 0 ≤ helmErrPolyCoeff L M_a N := helmErrPolyCoeff_nonneg hMa N
  have hLF_nn : 0 ≤ helmLowFreqConst L M_a N m := helmLowFreqConst_nonneg hL hMa N m
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have hKcgo_nn : 0 ≤ K_cgo := by dsimp only [K_cgo]; positivity
  have hKtot_nn : 0 ≤ K_tot := by
    dsimp only [K_tot]
    exact mul_nonneg (le_trans hLF_nn (le_max_left _ _)) (by positivity)
  have hCh_nn : 0 ≤ C_holder := by dsimp only [C_holder]; positivity
  have hφ_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  set t : ℝ := Real.log (1 / δ)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hden_pos : 0 < ((m : ℝ) + 1) * k + t / D := by
    have := hk.1; positivity
  have hdiff_bd : ∀ x ∈ closedBox3 L, |a m x - b m x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  have hHolder_nn : 0 ≤ C_holder * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 1)); positivity
  by_cases hhigh_k : t / D ≤ ((m : ℝ) + 1) * k
  · -- **CASE 1 (High-wavenumber regime `t / D ≤ (m + 1) k`): PURE REGIME A (Real Plane Waves)!**
    set R_cut : ℝ := ((m : ℝ) + 1) * k
    have hR_pos : 0 < R_cut := mul_pos hm1_pos hk.1
    set ε_R : ℝ := helmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1))
    have hε_R_nn : 0 ≤ ε_R := by
      dsimp only [ε_R]; exact mul_nonneg (mul_nonneg hLF_nn (sq_nonneg _))
        (Real.rpow_pos_of_pos hδ_pos _).le
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤ ε_R := fun ξ hξ =>
      helm_fourier_holder_bound_low_freq hL hk hMa hδ_pos hm2 hmN ha_c hb_c ha_b hb_b hagree
        hDtN hξ
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
      hR_pos hε_R_nn ((ha_c m hm_mem).sub (hb_c m hm_mem)) hdiff_bd hlow hφ
      (fun x hx => hφ_supp x hx)
    have hlow_term : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        C_holder * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) := by
      have hR_eq : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
          (((m : ℝ) + 1) / Real.pi) ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ) := by
        dsimp only [R_cut]
        rw [mul_div_right_comm, Real.mul_rpow (by positivity) hk.1.le]
      have hk32 : k ^ (3 / 2 : ℝ) ≤ (1 + k) ^ 2 := by
        have h1 : k ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hk.1.le (by linarith) (by norm_num)
        have h2 : (1 + k) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hk.1]) (by norm_num)
        rw [Real.rpow_two] at h2
        exact h1.trans h2
      rw [hR_eq]
      dsimp only [ε_R, C_holder]
      calc helmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) *
            ((((m : ℝ) + 1) / Real.pi) ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ))
          = (helmLowFreqConst L M_a N m * (((m : ℝ) + 1) / Real.pi) ^ (3 / 2 : ℝ) *
              (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1))) * k ^ (3 / 2 : ℝ) := by ring
        _ ≤ (helmLowFreqConst L M_a N m * (((m : ℝ) + 1) / Real.pi) ^ (3 / 2 : ℝ) *
              (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1))) * (1 + k) ^ 2 :=
            mul_le_mul_of_nonneg_left hk32 (by
              have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 1)); positivity)
        _ = _ := by ring
    have htail_term : 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
        C_log / (((m : ℝ) + 1) * k + t / D) := by
      have hden_le : ((m : ℝ) + 1) * k + t / D ≤ 2 * R_cut := by dsimp only [R_cut]; linarith
      have h1 : 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
          (4 * M_a * Real.sqrt (L ^ 3)) / (((m : ℝ) + 1) * k + t / D) := by
        rw [div_le_div_iff₀ hR_pos hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hden_le
          (show 0 ≤ 2 * M_a * Real.sqrt (L ^ 3) by positivity)
        linarith
      have h4_le : 4 * M_a * Real.sqrt (L ^ 3) ≤ C_log := by
        have hnn : 0 ≤ (2 / D) * (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) := by
          positivity
        exact le_trans (by linarith) (le_max_left _ _)
      exact h1.trans (div_le_div_of_nonneg_right h4_le hden_pos.le)
    exact hstab.trans (mul_le_mul_of_nonneg_right (add_le_add hlow_term htail_term) hφ_nn)
  · -- **CASE 2 (Low-noise / logarithmic regime `(m + 1) k < t / D`):**
    push Not at hhigh_k
    have hk_lt_tD : k < t / D := by
      have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have h1 : k ≤ ((m : ℝ) + 1) * k := le_mul_of_one_le_left hk.1.le hm1_ge1
      linarith
    have hden_le_2tD : ((m : ℝ) + 1) * k + t / D ≤ 2 * (t / D) := by linarith
    by_cases ht_big : t₀ ≤ t
    · -- **Subcase 2a (`t ≥ t₀`): Combined Regime A (`‖ξ‖ ≤ (m+1)k`) + Regime B (`> (m+1)k`)!**
      set R_cut : ℝ := t / D
      have hR_pos : 0 < R_cut := div_pos ht_pos hD_pos
      set ε : ℝ := Real.exp (-t / (2 * (m : ℝ)))
      have hε_pos : 0 < ε := Real.exp_pos _
      have h1k_le : 1 + k ≤ (1 + 1 / D) * t := by
        have h1 : (1 + 1 / D) * t = t + t / D := by ring
        rw [h1]; linarith
      have h1k_sq : (1 + k) ^ 2 ≤ (1 + 1 / D) ^ 2 * t ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [hk.1]) h1k_le 2
      have hR_exp_bound : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          Real.sqrt 3 * L * ‖ξ‖ / 4 ≤ t / (4 * (m : ℝ) * ((m : ℝ) + 2)) := fun ξ hξ => by
        have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        calc Real.sqrt 3 * L * ‖ξ‖ / 4
            ≤ 2 * L * R_cut / 4 := by gcongr
          _ = t / (16 * (m : ℝ) * ((m : ℝ) + 2)) := by
              dsimp only [R_cut, D]; field_simp [hL.ne', hm_pos.ne']; ring
          _ ≤ t / (4 * (m : ℝ) * ((m : ℝ) + 2)) := by
              apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
              have hnn : 0 ≤ (m : ℝ) * ((m : ℝ) + 2) := by positivity
              linarith
      have hsmall_at : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          ε * (m : ℝ) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ helmPolyRadius L M_a N k := by
        intro ξ hξ
        have hB_le : Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ Real.exp (t / (4 * (m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          refine (hR_exp_bound ξ hξ).trans ?_
          apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
          have h12 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
          simpa [mul_one] using
            mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ))
        have hprod : ε * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ Real.exp (-t / (4 * (m : ℝ))) := by
          calc ε * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
              ≤ Real.exp (-t / (2 * (m : ℝ))) * Real.exp (t / (4 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hB_le hε_pos.le
            _ = Real.exp (-t / (4 * (m : ℝ))) := by
                rw [← Real.exp_add]; congr 1; field_simp [hm_pos.ne']; ring
        have hRk_pos : 0 < helmPolyRadius L M_a N k := helmPolyRadius_pos hMa hk.1.le N
        have hRinv_le : (m : ℝ) * (helmPolyRadius L M_a N k)⁻¹ ≤ Real.exp (t / (4 * (m : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left
            (helmPolyRadius_inv_le_poly hL hMa hk.1.le N) hm_pos.le
          have h2 : (m : ℝ) * (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1) *
                (1 + k) ^ 2) ≤ A₀ * t ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left h1k_sq
              (show 0 ≤ 4 * (m : ℝ) * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1) by
                positivity)
            dsimp only [A₀]; linarith
          have ht384 : 384 * (m : ℝ) ^ 3 * A₀ ≤ t := le_trans (le_max_right _ _) ht_big
          have h3 : A₀ * t ^ 2 ≤ (t / (4 * (m : ℝ))) ^ 3 / (Nat.factorial 3 : ℝ) := by
            have hrew : (t / (4 * (m : ℝ))) ^ 3 / (Nat.factorial 3 : ℝ) =
                t ^ 3 / (384 * (m : ℝ) ^ 3) := by norm_num [Nat.factorial]; ring
            rw [hrew, le_div_iff₀ (by positivity : (0 : ℝ) < 384 * (m : ℝ) ^ 3)]
            have hmul := mul_le_mul_of_nonneg_right ht384 (sq_nonneg t)
            linarith [show t * t ^ 2 = t ^ 3 by ring]
          exact h1.trans (h2.trans (h3.trans
            (Real.pow_div_factorial_le_exp (t / (4 * (m : ℝ))) (by positivity) 3)))
        have hexp_inv : Real.exp (-t / (4 * (m : ℝ))) ≤ helmPolyRadius L M_a N k / (m : ℝ) := by
          have hneg : Real.exp (-t / (4 * (m : ℝ))) = (Real.exp (t / (4 * (m : ℝ))))⁻¹ := by
            rw [show (-t / (4 * (m : ℝ)) : ℝ) = -(t / (4 * (m : ℝ))) by ring, Real.exp_neg]
          rw [hneg]
          have hinv := inv_anti₀ (mul_pos hm_pos (inv_pos.mpr hRk_pos)) hRinv_le
          refine hinv.trans_eq ?_
          rw [mul_inv, inv_inv, div_eq_inv_mul]
        calc ε * (m : ℝ) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
            = (m : ℝ) * (ε * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)) := by ring
          _ ≤ (m : ℝ) * Real.exp (-t / (4 * (m : ℝ))) := mul_le_mul_of_nonneg_left hprod hm_pos.le
          _ ≤ (m : ℝ) * (helmPolyRadius L M_a N k / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_inv hm_pos.le
          _ = helmPolyRadius L M_a N k := mul_div_cancel₀ _ hm_pos.ne'
      set ε_R : ℝ := K_tot * t ^ 3 * Real.exp (-t / (4 * (m : ℝ)))
      have hε_R_nn : 0 ≤ ε_R := by dsimp only [ε_R]; positivity
      have hδ_eq : δ = Real.exp (-t) := by
        dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
      have h1D_ge1 : (1 : ℝ) ≤ 1 + 1 / D := by linarith [div_pos zero_lt_one hD_pos]
      have h1D_sq_le_cube : (1 + 1 / D) ^ 2 ≤ (1 + 1 / D) ^ 3 :=
        pow_le_pow_right₀ h1D_ge1 (by norm_num)
      have h1D_le_cube : (1 + 1 / D) ≤ (1 + 1 / D) ^ 3 := by
        simpa using pow_le_pow_right₀ h1D_ge1 (by norm_num : 1 ≤ 3)
      have ht_le_t3 : t ≤ t ^ 3 := by simpa using pow_le_pow_right₀ ht_ge1 (by norm_num : 1 ≤ 3)
      have ht2_le_t3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht_ge1 (by norm_num : 2 ≤ 3)
      have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
        by_cases hlow_f : ‖ξ‖ ≤ ((m : ℝ) + 1) * k
        · -- Inner ball `‖ξ‖ ≤ (m + 1) k`: apply Regime A!
          have hA := helm_fourier_holder_bound_low_freq hL hk hMa hδ_pos hm2 hmN ha_c hb_c ha_b
            hb_b hagree hDtN hlow_f
          have hδ_rpow : δ ^ (1 / ((m : ℝ) + 1)) ≤ Real.exp (-t / (4 * (m : ℝ))) := by
            rw [hδ_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            apply Real.exp_le_exp.mpr
            have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            have hle_m : (m : ℝ) + 1 ≤ 4 * (m : ℝ) := by linarith
            have hdiv : t / (4 * (m : ℝ)) ≤ t / ((m : ℝ) + 1) :=
              div_le_div_of_nonneg_left ht_pos.le hm1_pos hle_m
            have h1 : -t * (1 / ((m : ℝ) + 1)) = -(t / ((m : ℝ) + 1)) := by ring
            have h2 : -t / (4 * (m : ℝ)) = -(t / (4 * (m : ℝ))) := by ring
            linarith
          have h1k_t3 : (1 + k) ^ 2 ≤ (1 + 1 / D) ^ 3 * t ^ 3 := by
            calc (1 + k) ^ 2 ≤ (1 + 1 / D) ^ 2 * t ^ 2 := h1k_sq
              _ ≤ (1 + 1 / D) ^ 3 * t ^ 3 :=
                  mul_le_mul h1D_sq_le_cube ht2_le_t3 (sq_nonneg t) (by positivity)
          have hlf_le : helmLowFreqConst L M_a N m * (1 + 1 / D) ^ 3 ≤ K_tot :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          calc ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖
              ≤ helmLowFreqConst L M_a N m * (1 + k) ^ 2 * δ ^ (1 / ((m : ℝ) + 1)) := hA
            _ ≤ helmLowFreqConst L M_a N m * ((1 + 1 / D) ^ 3 * t ^ 3) *
                  Real.exp (-t / (4 * (m : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1k_t3 hLF_nn) hδ_rpow
                  (Real.rpow_pos_of_pos hδ_pos _).le (by positivity)
            _ = (helmLowFreqConst L M_a N m * (1 + 1 / D) ^ 3) * t ^ 3 *
                  Real.exp (-t / (4 * (m : ℝ))) := by ring
            _ ≤ K_tot * t ^ 3 * Real.exp (-t / (4 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlf_le (by positivity))
                  (Real.exp_pos _).le
        · -- Outer annulus `(m + 1) k < ‖ξ‖ ≤ R_cut`: apply Regime B!
          push Not at hlow_f
          have hfb := helm_fourier_cgo_bound_high_freq hL hk hMa hε_pos hδ_pos.le hm2 hmN
            ha_c hb_c ha_b hb_b hagree hDtN hlow_f (hsmall_at ξ hξ)
          dsimp only at hfb
          set B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
          have hεm_eq : ε ^ m = Real.exp (-t / 2) := by
            dsimp only [ε]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
          have hB_le_1 : B ≤ Real.exp (t / (4 * (m : ℝ))) := by
            dsimp only [B]; apply Real.exp_le_exp.mpr
            refine (hR_exp_bound ξ hξ).trans ?_
            apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
            have h12 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
            simpa [mul_one] using
              mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ))
          have hB_pow : B ^ (m + 2) ≤ Real.exp (t / (4 * (m : ℝ))) := by
            dsimp only [B]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
            have h1 := mul_le_mul_of_nonneg_left (hR_exp_bound ξ hξ)
              (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
            have h2 : ((m + 2 : ℕ) : ℝ) * (t / (4 * (m : ℝ) * ((m : ℝ) + 2))) =
                t / (4 * (m : ℝ)) := by
              push_cast; field_simp [hm_pos.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
            linarith
          have h1R_le : 1 + R_cut ≤ (1 + 1 / D) ^ 3 * t ^ 3 := by
            have h1 : 1 + R_cut ≤ (1 + 1 / D) * t := by
              dsimp only [R_cut]; rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
            exact h1.trans (mul_le_mul h1D_le_cube ht_le_t3 ht_pos.le (by positivity))
          have h1k_t3 : (1 + k) ^ 2 ≤ (1 + 1 / D) ^ 3 * t ^ 3 :=
            h1k_sq.trans (mul_le_mul h1D_sq_le_cube ht2_le_t3 (sq_nonneg t) (by positivity))
          have hterm1 : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
                (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) ≤
              ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                ((1 + 1 / D) ^ 3 * t ^ 3) * Real.exp (-t / (4 * (m : ℝ))) := by
            have hfactor : δ * B / ε ^ m ≤ Real.exp (-t / (4 * (m : ℝ))) := by
              rw [hδ_eq, hεm_eq]
              have hdiv : Real.exp (-t) / Real.exp (-t / 2) = Real.exp (-t / 2) := by
                rw [← Real.exp_sub]; congr 1; ring
              calc Real.exp (-t) * B / Real.exp (-t / 2)
                  = (Real.exp (-t) / Real.exp (-t / 2)) * B := by ring
                _ = Real.exp (-t / 2) * B := by rw [hdiv]
                _ ≤ Real.exp (-t / 2) * Real.exp (t / (4 * (m : ℝ))) :=
                    mul_le_mul_of_nonneg_left hB_le_1 (Real.exp_pos _).le
                _ = Real.exp (-t / 2 + t / (4 * (m : ℝ))) := (Real.exp_add _ _).symm
                _ ≤ Real.exp (-t / (4 * (m : ℝ))) := by
                    apply Real.exp_le_exp.mpr
                    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
                    have h1 : t / (2 * (m : ℝ)) ≤ t / 2 :=
                      div_le_div_of_nonneg_left ht_pos.le (by norm_num) (by linarith)
                    have h2 : t / (4 * (m : ℝ)) + t / (4 * (m : ℝ)) = t / (2 * (m : ℝ)) := by
                      field_simp [hm_pos.ne']; ring
                    have hn1 : -t / (4 * (m : ℝ)) = -(t / (4 * (m : ℝ))) := by ring
                    have hn2 : -t / 2 = -(t / 2) := by ring
                    linarith
            have h1ξ : 1 + ‖ξ‖ ≤ (1 + 1 / D) ^ 3 * t ^ 3 := le_trans (by linarith) h1R_le
            calc ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
                  (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B))
                = ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                    ((1 + ‖ξ‖) * (δ * B / ε ^ m)) := by ring
              _ ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                    (((1 + 1 / D) ^ 3 * t ^ 3) * Real.exp (-t / (4 * (m : ℝ)))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul h1ξ hfactor (by positivity) (by positivity)) (by positivity)
              _ = _ := by ring
          have hterm2 : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε ≤
              ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
                ((1 + 1 / D) ^ 3 * t ^ 3) * Real.exp (-t / (4 * (m : ℝ))) := by
            have hBε : B ^ (m + 2) * ε ≤ Real.exp (-t / (4 * (m : ℝ))) := by
              calc B ^ (m + 2) * ε
                  ≤ Real.exp (t / (4 * (m : ℝ))) * Real.exp (-t / (2 * (m : ℝ))) :=
                    mul_le_mul_of_nonneg_right hB_pow hε_pos.le
                _ = Real.exp (-t / (4 * (m : ℝ))) := by
                    rw [← Real.exp_add]; congr 1; field_simp [hm_pos.ne']; ring
            have hErr : helmErrConst L M_a N k ≤ helmErrPolyCoeff L M_a N *
                ((1 + 1 / D) ^ 3 * t ^ 3) :=
              (helmErrConst_le_poly hL hMa hk.1.le N).trans
                (mul_le_mul_of_nonneg_left h1k_t3 hEC_nn)
            have hrew : L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) * ε =
                L ^ 3 * (2 * (m : ℝ)) ^ (m + 1) * (helmErrConst L M_a N k * (B ^ (m + 2) * ε)) := by
              rw [mul_pow]; ring
            calc ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                  (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε
                = ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (L ^ 3 * (2 * (m : ℝ)) ^ (m + 1)) *
                    (helmErrConst L M_a N k * (B ^ (m + 2) * ε)) := by
                  rw [mul_assoc, hrew]; ring
              _ ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (L ^ 3 * (2 * (m : ℝ)) ^ (m + 1)) *
                    ((helmErrPolyCoeff L M_a N * ((1 + 1 / D) ^ 3 * t ^ 3)) *
                      Real.exp (-t / (4 * (m : ℝ)))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hErr hBε (by positivity) (by positivity)) (by positivity)
              _ = _ := by ring
          have hpow2 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m + 1) := by
            rw [← pow_add]; congr 1; omega
          have hsum_eq : (2 : ℝ) ^ (m + 1) *
              (((2 : ℝ) ^ m / (m.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                  ((1 + 1 / D) ^ 3 * t ^ 3) * Real.exp (-t / (4 * (m : ℝ))) +
                ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                  (L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
                  ((1 + 1 / D) ^ 3 * t ^ 3) * Real.exp (-t / (4 * (m : ℝ)))) =
              (K_cgo * (1 + 1 / D) ^ 3) * t ^ 3 * Real.exp (-t / (4 * (m : ℝ))) := by
            dsimp only [K_cgo]
            have hfac : (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m / (m.factorial : ℝ)) =
                (2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ) := by rw [← mul_div_assoc, hpow2]
            calc _ = ((2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m / (m.factorial : ℝ))) *
                  (Real.sqrt (L ^ 3) + L ^ 3 * helmErrPolyCoeff L M_a N * (2 * (m : ℝ)) ^ (m + 1)) *
                  (1 + 1 / D) ^ 3 * t ^ 3 * Real.exp (-t / (4 * (m : ℝ))) := by ring
              _ = _ := by rw [hfac]
          have hcgo_le : K_cgo * (1 + 1 / D) ^ 3 ≤ K_tot :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          have h1 : (2 : ℝ) ^ (m + 1) *
              (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
                  (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) +
                ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                  (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) ≤
              (K_cgo * (1 + 1 / D) ^ 3) * t ^ 3 * Real.exp (-t / (4 * (m : ℝ))) := by
            rw [← hsum_eq]
            exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
          exact hfb.trans (h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcgo_le (by positivity)) (Real.exp_pos _).le))
      have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
        hR_pos hε_R_nn ((ha_c m hm_mem).sub (hb_c m hm_mem)) hdiff_bd hlow hφ
        (fun x hx => hφ_supp x hx)
      have hlow_term : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
          (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) * t⁻¹ := by
        have hR32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
            t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ) := by
          dsimp only [R_cut]; rw [div_div, Real.div_rpow ht_pos.le (by positivity)]
        have ht32 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
          have h := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
          rwa [Real.rpow_two] at h
        have hcore : t ^ 3 * t ^ (3 / 2 : ℝ) * Real.exp (-t / (4 * (m : ℝ))) ≤
            2949120 * (m : ℝ) ^ 6 * t⁻¹ := by
          have hmain : t * (t ^ 3 * t ^ (3 / 2 : ℝ) * Real.exp (-t / (4 * (m : ℝ)))) ≤
              2949120 * (m : ℝ) ^ 6 := by
            have h1 : t * (t ^ 3 * t ^ (3 / 2 : ℝ)) ≤ t ^ 6 := by
              have hmul := mul_le_mul_of_nonneg_left ht32 (by positivity : 0 ≤ t * t ^ 3)
              linarith [show t * t ^ 3 * t ^ 2 = t ^ 6 by ring]
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t / (4 * (m : ℝ)))).le
            linarith [rpow_six_mul_exp_neg_div_4m_le ht_pos hm_pos_nat]
          rw [le_mul_inv_iff₀ ht_pos]; linarith
        rw [hR32]
        dsimp only [ε_R]
        calc K_tot * t ^ 3 * Real.exp (-t / (4 * (m : ℝ))) *
              (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ))
            = (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) *
                (t ^ 3 * t ^ (3 / 2 : ℝ) * Real.exp (-t / (4 * (m : ℝ)))) := by ring
          _ ≤ (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) * (2949120 * (m : ℝ) ^ 6 * t⁻¹) :=
              mul_le_mul_of_nonneg_left hcore (by positivity)
          _ = (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) * t⁻¹ := by ring
      have htail_term : 2 * M_a * Real.sqrt (L ^ 3) / R_cut =
          (2 * M_a * Real.sqrt (L ^ 3) * D) * t⁻¹ := by
        dsimp only [R_cut]; field_simp [ht_pos.ne', hD_pos.ne']
      have ht_inv_le : t⁻¹ ≤ (2 / D) / (((m : ℝ) + 1) * k + t / D) := by
        rw [inv_eq_one_div, div_le_div_iff₀ ht_pos hden_pos]
        have h1 : (2 / D) * t = 2 * (t / D) := by ring
        linarith
      have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
          C_holder * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
            C_log / (((m : ℝ) + 1) * k + t / D) := by
        have h1 : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
            (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ) +
              2 * M_a * Real.sqrt (L ^ 3) * D) * t⁻¹ := by
          rw [htail_term]; linarith
        have h2 : (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ) +
              2 * M_a * Real.sqrt (L ^ 3) * D) * t⁻¹ ≤
            ((2 / D) * (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
              4 * M_a * Real.sqrt (L ^ 3)) / (((m : ℝ) + 1) * k + t / D) := by
          have hmul := mul_le_mul_of_nonneg_left ht_inv_le (by positivity :
            0 ≤ 2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ) +
              2 * M_a * Real.sqrt (L ^ 3) * D)
          refine hmul.trans_eq ?_
          field_simp [hD_pos.ne', hden_pos.ne']; ring
        have h3 : ((2 / D) * (2949120 * (m : ℝ) ^ 6 * K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) +
              4 * M_a * Real.sqrt (L ^ 3)) / (((m : ℝ) + 1) * k + t / D) ≤
            C_log / (((m : ℝ) + 1) * k + t / D) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le
        linarith
      exact hstab.trans (mul_le_mul_of_nonneg_right hcomb hφ_nn)
    · -- **Subcase 2b (`1 ≤ t < t₀` and `(m + 1) k < t / D < t₀ / D`): direct Cauchy-Schwarz!**
      push Not at ht_big
      have hcs_raw := sq_integral_mul_le_boxSetND b3 L (f := fun _ => (1 : ℝ)) continuous_const
        hφ.continuous.abs
      have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) = L ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity)]
      simp only [one_mul, one_pow, hvol, sq_abs] at hcs_raw
      have hφ_L1 : ∫ x in boxSetND b3 L, |φ x| ≤
          Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
        have hφ_L2 : ∫ x in boxSetND b3 L, φ x ^ 2 ≤
            ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ^ 2 := by
          rw [h1_norm_sq_eq L _, h1ValNormSq_embH1 hL _]
          unfold h1GradNormSq
          linarith [sq_nonneg ‖h1GradLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖]
        have hnn : 0 ≤ ∫ x in boxSetND b3 L, |φ x| :=
          setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => abs_nonneg _
        have hsq : (∫ x in boxSetND b3 L, |φ x|) ^ 2 ≤
            (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact hcs_raw.trans (mul_le_mul_of_nonneg_left hφ_L2 (by positivity))
        calc ∫ x in boxSetND b3 L, |φ x|
            = Real.sqrt ((∫ x in boxSetND b3 L, |φ x|) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2) :=
              Real.sqrt_le_sqrt hsq
          _ = _ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hφ_nn)
      have hdirect : |∫ x in boxSetND b3 L, (a m x - b m x) * φ x| ≤
          2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
        calc |∫ x in boxSetND b3 L, (a m x - b m x) * φ x|
            ≤ ∫ x in boxSetND b3 L, |(a m x - b m x) * φ x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in boxSetND b3 L, 2 * M_a * |φ x| :=
              setIntegral_mono_on
                (integrableOn_boxSetND_of_continuousR b3 L
                  (((ha_c m hm_mem).sub (hb_c m hm_mem)).mul hφ.continuous).abs)
                (integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul hφ.continuous.abs))
                (measurableSet_boxSetND b3 L)
                (fun x hx => by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    (hdiff_bd x (boxSetND_subset_closedBox3 L hx)) (abs_nonneg _))
          _ = 2 * M_a * ∫ x in boxSetND b3 L, |φ x| := integral_const_mul _ _
          _ ≤ 2 * M_a * (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
              mul_le_mul_of_nonneg_left hφ_L1 (by positivity)
          _ = _ := by ring
      have hden_le_2t0 : ((m : ℝ) + 1) * k + t / D ≤ 2 * t₀ / D := by
        have h1 : t / D ≤ t₀ / D := div_le_div_of_nonneg_right ht_big.le hD_pos.le
        linarith [show 2 * (t₀ / D) = 2 * t₀ / D by ring]
      have h1_le : 1 ≤ (2 * t₀ / D) / (((m : ℝ) + 1) * k + t / D) := by
        rw [one_le_div hden_pos]; exact hden_le_2t0
      have hC_ge : 2 * M_a * Real.sqrt (L ^ 3) ≤
          C_holder * (1 + k) ^ 4 * δ ^ (1 / ((m : ℝ) + 1)) +
            C_log / (((m : ℝ) + 1) * k + t / D) := by
        have h1 : 2 * M_a * Real.sqrt (L ^ 3) ≤
            (4 * M_a * Real.sqrt (L ^ 3) * t₀ / D) / (((m : ℝ) + 1) * k + t / D) := by
          have hmul := mul_le_mul_of_nonneg_left h1_le
            (show 0 ≤ 2 * M_a * Real.sqrt (L ^ 3) by positivity)
          rw [mul_one] at hmul
          refine hmul.trans_eq ?_
          field_simp [hD_pos.ne', hden_pos.ne']; ring
        have h2 : (4 * M_a * Real.sqrt (L ^ 3) * t₀ / D) / (((m : ℝ) + 1) * k + t / D) ≤
            C_log / (((m : ℝ) + 1) * k + t / D) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le
        linarith
      exact hdirect.trans (mul_le_mul_of_nonneg_right hC_ge hφ_nn)

/-- Inductive uniqueness step for Taylor order `m` at any single spectral-gap wavenumber `k`. -/
lemma nonlinear_helmholtz_step_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a m x = b m x := by
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hDtN_zero : ∀ (δ : ℝ), 0 ≤ δ → ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun δ hδ g h hg hh hsm => by
    rw [hDtN g h hg hh hsm, sub_self, abs_zero]
    exact mul_nonneg hδ (norm_nonneg _)
  have hboxF : ∀ ξ : R3, boxFourier3D L (fun x => a m x - b m x) (-ξ) = 0 := fun ξ => by
    have hnorm0 : ‖boxFourier3D L (fun x => a m x - b m x) (-ξ)‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      rw [zero_add]
      by_cases hlow : ‖ξ‖ ≤ ((m : ℝ) + 1) * k
      · set C : ℝ := helmLowFreqConst L M_a N m * (1 + k) ^ 2
        have hC_nn : 0 ≤ C := mul_nonneg (helmLowFreqConst_nonneg hL hMa N m) (sq_nonneg _)
        set δ : ℝ := (η / (C + 1)) ^ (m + 1)
        have hδ_pos : 0 < δ := pow_pos (div_pos hη (by linarith)) (m + 1)
        have hA := helm_fourier_holder_bound_low_freq hL hk hMa hδ_pos hm2 hmN ha_c hb_c ha_b
          hb_b hagree (hDtN_zero δ hδ_pos.le) hlow
        have hpow_inv : δ ^ (1 / ((m : ℝ) + 1)) = η / (C + 1) := by
          dsimp only [δ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hη (by linarith)).le]
          have h1 : ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 := by
            push_cast; field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']
          rw [h1, Real.rpow_one]
        rw [hpow_inv] at hA
        have hle : C * (η / (C + 1)) ≤ η := by
          calc C * (η / (C + 1)) ≤ (C + 1) * (η / (C + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_pos hη (by linarith)).le
            _ = η := mul_div_cancel₀ _ (by linarith)
        exact hA.trans hle
      · push Not at hlow
        set B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
        set C_err : ℝ := (2 : ℝ) ^ (m + 1) * (((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)))
        have hB_pos : 0 < B := Real.exp_pos _
        have hCerr_nn : 0 ≤ C_err := by
          dsimp only [C_err]
          have := helmErrConst_nonneg (L := L) hMa hk.1.le N; positivity
        set ε : ℝ := min (helmPolyRadius L M_a N k / ((m : ℝ) * B)) (η / (C_err + 1))
        have hε_pos : 0 < ε :=
          lt_min (div_pos (helmPolyRadius_pos hMa hk.1.le N) (mul_pos hm_pos hB_pos))
            (div_pos hη (by linarith))
        have hsmall : ε * (m : ℝ) * B ≤ helmPolyRadius L M_a N k := by
          calc ε * (m : ℝ) * B = ε * ((m : ℝ) * B) := by ring
            _ ≤ (helmPolyRadius L M_a N k / ((m : ℝ) * B)) * ((m : ℝ) * B) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hm_pos hB_pos).le
            _ = helmPolyRadius L M_a N k := div_mul_cancel₀ _ (mul_pos hm_pos hB_pos).ne'
        have hB_fb := helm_fourier_cgo_bound_high_freq hL hk hMa hε_pos le_rfl hm2 hmN ha_c hb_c
          ha_b hb_b hagree (hDtN_zero 0 le_rfl) hlow hsmall
        dsimp only at hB_fb
        have hbd : (2 : ℝ) ^ (m + 1) *
            (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
                (0 * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) +
              ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
                (L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) * ε) =
            C_err * ε := by dsimp only [C_err]; ring
        rw [hbd] at hB_fb
        have hCε : C_err * ε ≤ η := by
          calc C_err * ε ≤ (C_err + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
            _ ≤ (C_err + 1) * (η / (C_err + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
            _ = η := mul_div_cancel₀ _ (by linarith)
        exact hB_fb.trans hCε
    exact norm_le_zero_iff.mp hnorm0
  have hzero := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL (f := fun x => a m x - b m x)
    ((ha_c m hm_mem).sub (hb_c m hm_mem)) hboxF
  intro x hx; linarith [hzero x hx]

/-- **HEADLINE THEOREM 2 (Simultaneous Inductive Uniqueness for Realizable Weak `H¹ ∩ C`
Polynomial Nonlinear Helmholtz in 3D at ANY Single Spectral-Gap Wavenumber `k`):**
For ANY spectral-gap wavenumber `k`, ANY degree `N ≥ 2`, and ANY two continuous signed polynomial
nonlinearities `a_2, …, a_N, b_2, …, b_N ∈ C(closedBox3 L)`, if their realizable weak `H¹`
nonlinear Helmholtz DtN maps agree on all small `C²` traces and `C²` tests, then
**`a_m x = b_m x` simultaneously for EVERY `2 ≤ m ≤ N` and EVERY `x ∈ closedBox3 L`**! -/
theorem nonlinear_helmholtz_simultaneous_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ m ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a m x = b m x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_mem
    have ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hm_mem
    have hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x := fun j hj2 hjm =>
      ih j hjm (Finset.mem_Icc.mpr ⟨hj2, le_trans hjm.le hmN⟩)
    exact nonlinear_helmholtz_step_uniqueness_3D hL hk hMa hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN

/-- **HEADLINE THEOREM 3 (Non-Vacuous Concrete 3D Scalar Kerr Witness Across the Unbounded
Spectral-Gap Sequence `k_M = π √(M + 1/2)` for ALL `M : ℕ`):**
On `Q_1` with `N = 3`, `M_a = 1`, take the genuine 3D scalar Kerr nonlinearity
`-Δ u - k_M² u + slBump3D(x) · u³ = 0` vs. the linear Helmholtz equation `-Δ u - k_M² u = 0`.
Then for **EVERY** `M : ℕ`:
1. `k_M = halfIntWavenumber 1 M` satisfies `IsHelmholtzSpectralGap 1 k_M` and `π √M ≤ k_M → ∞`,
   with `a_3 0 = 1 ≠ 0 = b_3 0`;
2. A nonzero rescaling `c * cornerSqTrace 1` (`c > 0`) of the corner-singularity trace admits a
   realizable weak `H¹(Q_1) ∩ C(closedBox3 1)` solution satisfying **BOTH** boundary realization AND
   full weak-`H¹` small-solution uniqueness;
3. The Kerr nonlinearity and zero nonlinearity produce **DISTINCT** nonlinear weak `H¹` Helmholtz
   DtN maps at every `k_M`! -/
theorem concrete_nonlinear_helmholtz_kerr_witness_3D (M : ℕ) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : ℕ → R3 → ℝ := fun j => if j = 3 then slBump3D else fun _ => 0
    let b : ℕ → R3 → ℝ := fun _ _ => 0
    let ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
      dsimp only [a]; split_ifs
      · exact slBump3D_contDiff.continuous
      · exact continuous_const
    let hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun _ _ => continuous_const
    let hsl_b : ∀ x ∈ closedBox3 1, |slBump3D x| ≤ 1 := fun x _ => by
      unfold slBump3D
      have h0 : 0 ≤ slBump1D (x 0) := slBump1D.nonneg
      have h1 : 0 ≤ slBump1D (x 1) := slBump1D.nonneg
      have h2 : 0 ≤ slBump1D (x 2) := slBump1D.nonneg
      have l0 : slBump1D (x 0) ≤ 1 := slBump1D.le_one
      have l1 : slBump1D (x 1) ≤ 1 := slBump1D.le_one
      have l2 : slBump1D (x 2) ≤ 1 := slBump1D.le_one
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2
        (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
    let ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |a j x| ≤ 1 := fun j _ x hx => by
      dsimp only [a]; split_ifs
      · exact hsl_b x hx
      · simp
    let hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |b j x| ≤ 1 := fun _ _ _ _ => by simp [b]
    (Real.pi * Real.sqrt (M : ℝ) ≤ k ∧ a 3 0 = 1 ∧ b 3 0 = 0) ∧
    (∃ c : ℝ, 0 < c ∧
      ∃ (hg : ContDiff ℝ 2 (fun x : R3 => c * cornerSqTrace 1 x))
        (hsm : ‖weakHelmLiftCB hL hk (fun x : R3 => c * cornerSqTrace 1 x) hg‖ ≤
          helmPolyRadius 1 1 3 k),
        weakHelmPolySolH1 hL hk hMa 3 ha_c ha_b hg hsm -
          embH1 1 hL (fun x : R3 => c * cornerSqTrace 1 x) (hg.of_le (by norm_num)) ∈
          H10Box3 1 hL ∧
        ∀ (w : H1Box3 1) (v : C(closedBox3 1, ℝ)),
          ‖v‖ ≤ 2 * helmPolyRadius 1 1 3 k →
          w - embH1 1 hL (fun x : R3 => c * cornerSqTrace 1 x) (hg.of_le (by norm_num)) ∈
            H10Box3 1 hL →
          h1ValLp 1 w =
            (memLp_two_μBox3_of_continuous 1 (continuous_extBox3 hL v)).toLp (extBox3 hL v) →
          (∀ φ : H10Box3 1 hL,
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪(memLp_two_μBox3_of_continuous 1
                (continuous_polyNonlin ha_c (continuous_extBox3 hL v))).toLp
                (polyNonlin 3 a (extBox3 hL v)), h1ValLp 1 φ.1⟫_ℝ = 0) →
          v = weakHelmPolySolC hL hk hMa 3 ha_c ha_b hg hsm ∧
          w = weakHelmPolySolH1 hL hk hMa 3 ha_c ha_b hg hsm) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
       (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius 1 1 3 k),
      weakHelmPolyDtN hL hk hMa 3 ha_c ha_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num))) ≠
        weakHelmPolyDtN hL hk hMa 3 hb_c hb_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk hMa a b ha_c hb_c hsl_b ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have hw0 : slBump3D 0 = 1 := by
    unfold slBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  have hk_ge : Real.pi * Real.sqrt (M : ℝ) ≤ k := by
    simpa [k] using halfIntWavenumber_ge_sqrt hL M
  refine ⟨⟨hk_ge, by simp [a, hw0], by simp [b]⟩, ?_, ?_⟩
  · have hcorn_cd : ContDiff ℝ 2 (cornerSqTrace 1) := (contDiff_cornerSqTrace 1).of_le (by simp)
    set M₀ : ℝ := ‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖
    set R₀ : ℝ := helmPolyRadius 1 1 3 k
    have hR₀_pos : 0 < R₀ := helmPolyRadius_pos hMa hk.1.le 3
    set c : ℝ := R₀ / (M₀ + 1)
    have hc_pos : 0 < c :=
      div_pos hR₀_pos (by linarith [norm_nonneg (weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd)])
    have hgc : ContDiff ℝ 2 (fun x : R3 => c * cornerSqTrace 1 x) := contDiff_const.mul hcorn_cd
    have hsm : ‖weakHelmLiftCB hL hk (fun x : R3 => c * cornerSqTrace 1 x) hgc‖ ≤ R₀ := by
      have hscale : weakHelmLiftCB hL hk (fun x : R3 => c * cornerSqTrace 1 x) hgc =
          c • weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd := by
        ext x
        simp only [weakHelmLiftCB, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, weakHelmLiftC]
        have hop : helmOpR k (fun y : R3 => c * cornerSqTrace 1 y) =
            fun y => c * helmOpR k (cornerSqTrace 1) y := by
          ext y
          have hdir : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun z =>
              c * cornerSqTrace 1 z)) y =
              c * dirDerivR b3 j (dirDerivR b3 j (cornerSqTrace 1)) y := fun j => by
            have hd1 : dirDerivR b3 j (fun z => c * cornerSqTrace 1 z) =
                fun z => c * dirDerivR b3 j (cornerSqTrace 1) z := by
              ext z; unfold dirDerivR
              have hfd := (hcorn_cd.differentiable (by norm_num) z).hasFDerivAt.const_mul c
              rw [hfd.fderiv]; simp
            rw [hd1]
            have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j (cornerSqTrace 1)) := by
              unfold dirDerivR
              exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
                (hcorn_cd.fderiv_right (by norm_num))
            have hfd2 := (hcd1.differentiable (by norm_num) y).hasFDerivAt.const_mul c
            change (fderiv ℝ (fun z => c * dirDerivR b3 j (cornerSqTrace 1) z) y) (b3 j) = _
            rw [hfd2.fderiv]; simp [dirDerivR]
          unfold helmOpR laplacianR
          simp_rw [hdir, ← Finset.mul_sum]; ring
        rw [hop, helmGreenC_smul]; ring
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c, M₀]
      have hM_nn : 0 ≤ ‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖ := norm_nonneg _
      have hle : R₀ / (‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖ + 1) *
          ‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖ ≤
          R₀ / (‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖ + 1) *
          (‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hR₀_pos.le (by linarith))
      rwa [div_mul_cancel₀ _
        (by linarith : ‖weakHelmLiftCB hL hk (cornerSqTrace 1) hcorn_cd‖ + 1 ≠ 0)] at hle
    exact ⟨c, hc_pos, hgc, hsm,
      weakHelmPolySolH1_sub_mem hL hk hMa 3 ha_c ha_b hgc hsm,
      fun w v hv hw_tr hw_val hw_pde =>
        weakHelmPolySolH1_unique_of_weak_pde hL hk hMa 3 ha_c ha_b hgc hsm hv hw_tr hw_val hw_pde⟩
  · by_contra hall
    push Not at hall
    have huniq := nonlinear_helmholtz_simultaneous_uniqueness_3D hL hk hMa 3 ha_c hb_c ha_b hb_b
      hall 3 (by decide)
    have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      boxSetND_subset_closedBox3 1 (fun j => by simp [b3]; norm_num)
    have h0_eq := huniq 0 h0_mem
    simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
