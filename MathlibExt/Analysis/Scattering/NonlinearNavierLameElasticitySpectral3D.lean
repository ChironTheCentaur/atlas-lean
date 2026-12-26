/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzProp3D

/-!
# Track J Rung 1 (Part 1): 3D Strongly Elliptic Nonlinear Isotropic Navier–Lamé
# Spectral Green's Operator, Physical Cauchy-Stress Form, Weak-`H¹` Solver & Navier-Slip Cauchy Map

This module establishes the complete forward spectral, Sobolev-`H¹`, and nonlinear Banach-ball
theory on the 3D cube `Q_L = (-L/2, L/2)³` (`L > 0`) for the 3D strongly elliptic isotropic
Navier–Lamé system with polynomial cubic-and-higher nonlinearity (`N ≥ 1`, `μ > 0`, `λ + 2μ > 0`,
covering arbitrary Poisson ratios `ν ∈ (-1, 1/2)` including auxetic media):
$$-\mu \Delta u - (\lambda + \mu)\nabla(\nabla \cdot u) - \omega^2 u
  + \sum_{j=1}^N q_j(x)\, \|u(x)\|^{2j} u(x) = 0 \quad \text{in } Q_L,$$
equipped with the exact physical Cauchy-stress bilinear form
$$a_{\lambda,\mu}(u, w) = \int_{Q_L} \Bigl(2\mu \sum_{i,j} \varepsilon_{ij}(u)\varepsilon_{ij}(w)
  + \lambda (\nabla \cdot u)(\nabla \cdot w)\Bigr)\, dx$$
and the weak-`H¹` Navier-slip Cauchy boundary measurement map `weakNavierCauchyMap` on `∂Q_L`.

Key components:
- `IsNavierLameSpectralGap L lam mu ω`: simultaneous integer spectral gap for both shear
  (`k_S = ω / √μ`) and compressional (`k_P = ω / √(λ + 2μ)`) wavenumbers, together with the
  explicit unbounded **Poisson-solid** sequence `poissonSolidFreq L mu M = (π/L) √(3μ (M + 1/2))`.
- Exact `3×3` block-diagonalization of the Navier–Lamé operator in the `CSS / SCS / SSC`
  orthonormal basis (`navierUseCos d j := decide (j = d)`): face modes (`n d = 0`) are pure
  divergence-free S-waves with eigenvalue `μ |ξ|² ≥ 2μ (π/L)²`; bulk modes (`m : Fin 3 → ℕ`)
  decompose orthogonally into a 1D longitudinal P-wave `(λ + 2μ)|ξ_m|²` and a 2D transverse
  S-wave `μ |ξ_m|²`, with explicit closed-form resolvent `navierRes3`.
- Continuous vector Green's operator `navierGreenC` / `navierGreenCB` with polynomial-in-`ω`
  supremum bound `navierGreenSupConst_le_poly`, weak-`H¹` Green's operator `navierGreenH1` in
  `H1Nav0Box3`, exact Cauchy-stress Green's identity `navierCauchyBilinH1_navierGreenH1_eq`,
  Banach fixed-point nonlinear solver `weakNavierPolySolC` / `weakNavierPolySolH1`, weak-`H¹`
  Navier-slip Cauchy map `weakNavierCauchyMap`, and exact zero-residual Alessandrini identity.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering
namespace NonlinearNavierLameElasticity3D

private abbrev R3 := Rd 3

/-! ### Section 1: Strongly Elliptic Lamé Spectral Gap & Poisson-Solid Frequency Sequence -/

/-- Integer spectral-gap condition for a scalar wavenumber `k > 0` on `Q_L`: every integer
eigenvalue `(π/L)² S` (`S : ℕ`) is separated from `k²` by at least `(π/L)² / 2`. This covers
both 3D bulk modes (`S = (m₀+1)²+(m₁+1)²+(m₂+1)²`) and 2D face modes (`S = (a+1)²+(b+1)²`). -/
def IsIntSpectralGap (L k : ℝ) : Prop :=
  0 < k ∧ ∀ S : ℕ, (Real.pi / L) ^ 2 / 2 ≤ |(Real.pi / L) ^ 2 * (S : ℝ) - k ^ 2|

/-- Simultaneous S-wave and P-wave spectral-gap condition for strongly elliptic isotropic
Navier–Lamé elasticity (`μ > 0`, `λ + 2μ > 0`) at frequency `ω > 0` on `Q_L`. -/
def IsNavierLameSpectralGap (L lam mu ω : ℝ) : Prop :=
  0 < ω ∧ 0 < mu ∧ 0 < lam + 2 * mu ∧
    IsIntSpectralGap L (ω / Real.sqrt mu) ∧
    IsIntSpectralGap L (ω / Real.sqrt (lam + 2 * mu))

/-- Canonical unbounded **Poisson-solid** (`λ = μ`, `c_P = √3 c_S`) spectral-gap frequency
sequence: `ω_M = (π/L) √(3 μ (M + 1/2))`, for which BOTH `k_P² / (π/L)² = M + 1/2` and
`k_S² / (π/L)² = (3M + 1) + 1/2` are exact half-integers! -/
noncomputable def poissonSolidFreq (L mu : ℝ) (M : ℕ) : ℝ :=
  (Real.pi / L) * Real.sqrt (3 * mu * ((M : ℝ) + 1 / 2))

lemma isIntSpectralGap_of_halfInt {L k : ℝ} (_hL : 0 < L) (hk_pos : 0 < k) (K : ℕ)
    (hsq : k ^ 2 = (Real.pi / L) ^ 2 * ((K : ℝ) + 1 / 2)) :
    IsIntSpectralGap L k := by
  refine ⟨hk_pos, fun S => ?_⟩
  rw [hsq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (Real.pi / L))]
  have hhalf : (1 / 2 : ℝ) ≤ |(S : ℝ) - ((K : ℝ) + 1 / 2)| := by
    by_cases hSK : S ≤ K
    · have hle : (S : ℝ) ≤ (K : ℝ) := by exact_mod_cast hSK
      rw [abs_of_neg (by linarith only [hle])]; linarith only [hle]
    · have hge : (K : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast (show K + 1 ≤ S by omega)
      rw [abs_of_nonneg (by linarith only [hge])]; linarith only [hge]
  have hmul := mul_le_mul_of_nonneg_left hhalf (sq_nonneg (Real.pi / L))
  linarith only [hmul]

/-- Every Poisson-solid frequency `ω_M = (π/L) √(3 μ (M + 1/2))` (`λ = μ > 0`) satisfies
`IsNavierLameSpectralGap L mu mu ω_M` for every `M : ℕ`! -/
theorem isNavierLameSpectralGap_poissonSolidFreq {L mu : ℝ} (hL : 0 < L) (hmu : 0 < mu) (M : ℕ) :
    IsNavierLameSpectralGap L mu mu (poissonSolidFreq L mu M) := by
  have hω_pos : 0 < poissonSolidFreq L mu M := by
    unfold poissonSolidFreq; positivity
  have hω_sq : poissonSolidFreq L mu M ^ 2 =
      (Real.pi / L) ^ 2 * (3 * mu * ((M : ℝ) + 1 / 2)) := by
    unfold poissonSolidFreq; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h3mu : 0 < mu + 2 * mu := by linarith only [hmu]
  refine ⟨hω_pos, hmu, h3mu, ?_, ?_⟩
  · refine isIntSpectralGap_of_halfInt hL (by positivity) (3 * M + 1) ?_
    rw [div_pow, Real.sq_sqrt hmu.le, hω_sq]
    push_cast; field_simp [hmu.ne']; ring
  · refine isIntSpectralGap_of_halfInt hL (by positivity) M ?_
    rw [div_pow, Real.sq_sqrt h3mu.le, hω_sq]
    have h3eq : mu + 2 * mu = 3 * mu := by ring
    rw [h3eq]; field_simp [hmu.ne']

lemma poissonSolidFreq_ge {L mu : ℝ} (hL : 0 < L) (hmu : 0 < mu) (M : ℕ) :
    (Real.pi / L) * Real.sqrt (3 * mu * (M : ℝ)) ≤ poissonSolidFreq L mu M := by
  unfold poissonSolidFreq
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (div_nonneg Real.pi_pos.le hL.le)
  nlinarith only [hmu]

lemma isIntSpectralGap_to_helmholtz {L k : ℝ} (hg : IsIntSpectralGap L k) :
    IsHelmholtzSpectralGap L k := by
  refine ⟨hg.1, fun n => ?_⟩
  set S : ℕ := (n 0 + 1) ^ 2 + (n 1 + 1) ^ 2 + (n 2 + 1) ^ 2
  have hS : dirEig3D L n = (Real.pi / L) ^ 2 * (S : ℝ) := by
    unfold dirEig3D; dsimp only [S]; push_cast; ring
  rw [hS]; exact hg.2 S

lemma navier_eig_gap_mul {L c ω : ℝ} {S : ℕ} (hc : 0 < c)
    (hgap : IsIntSpectralGap L (ω / Real.sqrt c)) :
    c * ((Real.pi / L) ^ 2 / 2) ≤ |c * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2| := by
  have h1 := hgap.2 S
  rw [div_pow ω, Real.sq_sqrt hc.le] at h1
  have hmul : c * ((Real.pi / L) ^ 2 / 2) ≤ |c| * |(Real.pi / L) ^ 2 * (S : ℝ) - ω ^ 2 / c| := by
    rw [abs_of_pos hc]; exact mul_le_mul_of_nonneg_left h1 hc.le
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hc.ne'] at hmul
  exact hmul

lemma navier_eig_diff_ne_zero {L c ω : ℝ} {S : ℕ} (hL : 0 < L) (hc : 0 < c)
    (hgap : IsIntSpectralGap L (ω / Real.sqrt c)) :
    c * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2 ≠ 0 := by
  have hpos : 0 < c * ((Real.pi / L) ^ 2 / 2) := by positivity
  exact abs_pos.mp (lt_of_lt_of_le hpos (navier_eig_gap_mul hc hgap))

/-! ### Section 2: `CSS/SCS/SSC` Navier Basis, Derivatives & `3×3` P/S-Wave Resolvent -/

/-- Component-wise cosine/sine selector for the 3D Navier-slip (`CSS / SCS / SSC`) basis:
component `d` uses Neumann cosines along axis `d` and Dirichlet sines along the two transverse
axes `j ≠ d`. -/
def navierUseCos (d : Fin 3) : Fin 3 → Bool := fun j => decide (j = d)

/-- Scalar `d`-th component basis function `φ_{d,n}(x) = mixBasis3D L (navierUseCos d) n x`. -/
noncomputable def navierMode (L : ℝ) (d : Fin 3) (n : Fin 3 → ℕ) (x : R3) : ℝ :=
  mixBasis3D L (navierUseCos d) n x

/-- Integer Laplacian index `S_{d,n} ∈ ℕ` satisfying
`mixBasisEig3D L (navierUseCos d) n = (π/L)² * S_{d,n}` and `S_{d,n} ≥ 2`. -/
def navierModeInt (d : Fin 3) (n : Fin 3 → ℕ) : ℕ :=
  ∑ j : Fin 3, (if j = d then n j else n j + 1) ^ 2

lemma mixBasisEig3D_navierUseCos_eq (L : ℝ) (d : Fin 3) (n : Fin 3 → ℕ) :
    mixBasisEig3D L (navierUseCos d) n = (Real.pi / L) ^ 2 * (navierModeInt d n : ℝ) := by
  unfold mixBasisEig3D navierUseCos navierModeInt
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases d <;> (simp; ring)

lemma navierModeInt_ge_two (d : Fin 3) (n : Fin 3 → ℕ) : 2 ≤ navierModeInt d n := by
  unfold navierModeInt
  rw [Fin.sum_univ_three]
  fin_cases d <;> simp [sq] <;> nlinarith

lemma mixBasisEig3D_navierUseCos_ge {L : ℝ} (_hL : 0 < L) (d : Fin 3) (n : Fin 3 → ℕ) :
    2 * (Real.pi / L) ^ 2 ≤ mixBasisEig3D L (navierUseCos d) n := by
  rw [mixBasisEig3D_navierUseCos_eq]
  have h2 : (2 : ℝ) ≤ (navierModeInt d n : ℝ) := by exact_mod_cast navierModeInt_ge_two d n
  nlinarith only [h2, sq_nonneg (Real.pi / L)]

lemma mixBasisEig3D_navierUseCos_pos {L : ℝ} (hL : 0 < L) (d : Fin 3) (n : Fin 3 → ℕ) :
    0 < mixBasisEig3D L (navierUseCos d) n :=
  lt_of_lt_of_le (by positivity) (mixBasisEig3D_navierUseCos_ge hL d n)

/-- Physical bulk wavevector `ξ_m(j) = π (m j + 1) / L` (`m : Fin 3 → ℕ`). -/
noncomputable def navierWaveVec (L : ℝ) (m : Fin 3 → ℕ) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => Real.pi * ((m j : ℝ) + 1) / L)

lemma navierWaveVec_sq_sum (L : ℝ) (m : Fin 3 → ℕ) :
    ∑ j : Fin 3, navierWaveVec L m j ^ 2 = dirEig3D L m := by
  unfold navierWaveVec dirEig3D
  rw [Fin.sum_univ_three]
  ring

lemma navierWaveVec_norm_sq (L : ℝ) (m : Fin 3 → ℕ) :
    ‖navierWaveVec L m‖ ^ 2 = dirEig3D L m := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  exact navierWaveVec_sq_sum L m

/-- Exact `3×3` bulk Navier–Lamé resolvent `(M_m - ω² I_3)⁻¹ a`, where
`M_m = μ |ξ_m|² I_3 + (λ + μ) ξ_m ξ_mᵀ` has 1D P-wave eigenvalue `(λ + 2μ)|ξ_m|²` along `ξ_m`
and 2D S-wave eigenvalue `μ |ξ_m|²` on `ξ_m^⊥`. -/
noncomputable def navierRes3 (L lam mu ω : ℝ) (m : Fin 3 → ℕ) (a : R3) : R3 :=
  let ξ := navierWaveVec L m
  let s := dirEig3D L m
  let proj := (⟪ξ, a⟫_ℝ / s) • ξ
  (1 / (mu * s - ω ^ 2)) • (a - proj) + (1 / ((lam + 2 * mu) * s - ω ^ 2)) • proj

/-- Exact `3×3` bulk Navier–Lamé matrix action `(M_m - ω² I_3) v`. -/
noncomputable def navierMat3 (L lam mu ω : ℝ) (m : Fin 3 → ℕ) (v : R3) : R3 :=
  let ξ := navierWaveVec L m
  let s := dirEig3D L m
  (mu * s - ω ^ 2) • v + ((lam + mu) * ⟪ξ, v⟫_ℝ) • ξ

/-- Exact algebraic inverse identity `(M_m - ω² I_3) (navierRes3 m a) = a` for every bulk mode `m`
and every spectral-gap frequency `ω`. -/
lemma navierMat3_navierRes3 {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) (m : Fin 3 → ℕ) (a : R3) :
    navierMat3 L lam mu ω m (navierRes3 L lam mu ω m a) = a := by
  set ξ := navierWaveVec L m
  set s := dirEig3D L m
  have hs_pos : 0 < s := dirEig3D_pos hL m
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hξ_sq : ⟪ξ, ξ⟫_ℝ = s := by
    rw [real_inner_self_eq_norm_sq]; exact navierWaveVec_norm_sq L m
  set S : ℕ := (m 0 + 1) ^ 2 + (m 1 + 1) ^ 2 + (m 2 + 1) ^ 2
  have hS : s = (Real.pi / L) ^ 2 * (S : ℝ) := by
    dsimp only [s, S]; unfold dirEig3D; push_cast; ring
  have hne_S : mu * s - ω ^ 2 ≠ 0 := by
    rw [hS]; exact navier_eig_diff_ne_zero hL hg.2.1 hg.2.2.2.1
  have hne_P : (lam + 2 * mu) * s - ω ^ 2 ≠ 0 := by
    rw [hS]; exact navier_eig_diff_ne_zero hL hg.2.2.1 hg.2.2.2.2
  set proj := (⟪ξ, a⟫_ℝ / s) • ξ
  have horth : ⟪ξ, a - proj⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, hξ_sq, div_mul_cancel₀ _ hs_ne, sub_self]
  have hpar : ⟪ξ, proj⟫_ℝ = ⟪ξ, a⟫_ℝ := by
    dsimp only [proj]; rw [inner_smul_right, hξ_sq, div_mul_cancel₀ _ hs_ne]
  have hξ_res : ⟪ξ, navierRes3 L lam mu ω m a⟫_ℝ =
      (1 / ((lam + 2 * mu) * s - ω ^ 2)) * ⟪ξ, a⟫_ℝ := by
    unfold navierRes3
    change ⟪ξ, (1 / (mu * s - ω ^ 2)) • (a - proj) +
      (1 / ((lam + 2 * mu) * s - ω ^ 2)) • proj⟫_ℝ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth, hpar, mul_zero, zero_add]
  unfold navierMat3
  change (mu * s - ω ^ 2) • navierRes3 L lam mu ω m a +
    ((lam + mu) * ⟪ξ, navierRes3 L lam mu ω m a⟫_ℝ) • ξ = a
  rw [hξ_res]
  have hres : navierRes3 L lam mu ω m a =
      (1 / (mu * s - ω ^ 2)) • (a - proj) + (1 / ((lam + 2 * mu) * s - ω ^ 2)) • proj := rfl
  rw [hres, smul_add, smul_smul, smul_smul, mul_one_div_cancel hne_S, one_smul]
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, proj]
  set P : ℝ := (lam + 2 * mu) * s - ω ^ 2
  have hP_ne : P ≠ 0 := hne_P
  have hmul : (s * P) * (a j - ⟪ξ, a⟫_ℝ / s * ξ j +
      (mu * s - ω ^ 2) * (1 / P) * (⟪ξ, a⟫_ℝ / s * ξ j) +
      (lam + mu) * (1 / P * ⟪ξ, a⟫_ℝ) * ξ j) = (s * P) * a j := by
    have h1 : P * (1 / P) = 1 := mul_one_div_cancel hP_ne
    have h2 : s * (⟪ξ, a⟫_ℝ / s) = ⟪ξ, a⟫_ℝ := mul_div_cancel₀ _ hs_ne
    have hP_def : P = (lam + 2 * mu) * s - ω ^ 2 := rfl
    calc (s * P) * (a j - ⟪ξ, a⟫_ℝ / s * ξ j +
          (mu * s - ω ^ 2) * (1 / P) * (⟪ξ, a⟫_ℝ / s * ξ j) +
          (lam + mu) * (1 / P * ⟪ξ, a⟫_ℝ) * ξ j)
        = (s * P) * a j - P * (s * (⟪ξ, a⟫_ℝ / s)) * ξ j +
          (mu * s - ω ^ 2) * (P * (1 / P)) * (s * (⟪ξ, a⟫_ℝ / s)) * ξ j +
          (lam + mu) * s * (P * (1 / P)) * ⟪ξ, a⟫_ℝ * ξ j := by ring
      _ = (s * P) * a j - P * ⟪ξ, a⟫_ℝ * ξ j +
          (mu * s - ω ^ 2) * 1 * ⟪ξ, a⟫_ℝ * ξ j +
          (lam + mu) * s * 1 * ⟪ξ, a⟫_ℝ * ξ j := by rw [h1, h2]
      _ = (s * P) * a j := by rw [hP_def]; ring
  exact mul_left_cancel₀ (mul_ne_zero hs_ne hP_ne) hmul

/-- Exact left inverse identity `navierRes3 m (M_m - ω² I_3) v = v` (needed for weak-`H¹`
uniqueness!). -/
lemma navierRes3_navierMat3 {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) (m : Fin 3 → ℕ) (v : R3) :
    navierRes3 L lam mu ω m (navierMat3 L lam mu ω m v) = v := by
  set ξ := navierWaveVec L m
  set s := dirEig3D L m
  have hs_pos : 0 < s := dirEig3D_pos hL m
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hξ_sq : ⟪ξ, ξ⟫_ℝ = s := by
    rw [real_inner_self_eq_norm_sq]; exact navierWaveVec_norm_sq L m
  set S : ℕ := (m 0 + 1) ^ 2 + (m 1 + 1) ^ 2 + (m 2 + 1) ^ 2
  have hS : s = (Real.pi / L) ^ 2 * (S : ℝ) := by
    dsimp only [s, S]; unfold dirEig3D; push_cast; ring
  have hne_S : mu * s - ω ^ 2 ≠ 0 := by
    rw [hS]; exact navier_eig_diff_ne_zero hL hg.2.1 hg.2.2.2.1
  have hne_P : (lam + 2 * mu) * s - ω ^ 2 ≠ 0 := by
    rw [hS]; exact navier_eig_diff_ne_zero hL hg.2.2.1 hg.2.2.2.2
  have hξ_mat : ⟪ξ, navierMat3 L lam mu ω m v⟫_ℝ = ((lam + 2 * mu) * s - ω ^ 2) * ⟪ξ, v⟫_ℝ := by
    unfold navierMat3
    change ⟪ξ, (mu * s - ω ^ 2) • v + ((lam + mu) * ⟪ξ, v⟫_ℝ) • ξ⟫_ℝ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right, hξ_sq]; ring
  unfold navierRes3
  change (1 / (mu * s - ω ^ 2)) •
      (navierMat3 L lam mu ω m v - (⟪ξ, navierMat3 L lam mu ω m v⟫_ℝ / s) • ξ) +
    (1 / ((lam + 2 * mu) * s - ω ^ 2)) •
      ((⟪ξ, navierMat3 L lam mu ω m v⟫_ℝ / s) • ξ) = v
  rw [hξ_mat]
  have hmat : navierMat3 L lam mu ω m v =
      (mu * s - ω ^ 2) • v + ((lam + mu) * ⟪ξ, v⟫_ℝ) • ξ := rfl
  rw [hmat]
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  set S_d : ℝ := mu * s - ω ^ 2
  set P_d : ℝ := (lam + 2 * mu) * s - ω ^ 2
  have hmul : (s * S_d * P_d) *
      (1 / S_d * (S_d * v j + (lam + mu) * ⟪ξ, v⟫_ℝ * ξ j - P_d * ⟪ξ, v⟫_ℝ / s * ξ j) +
       1 / P_d * (P_d * ⟪ξ, v⟫_ℝ / s * ξ j)) = (s * S_d * P_d) * v j := by
    have hS1 : S_d * (1 / S_d) = 1 := mul_one_div_cancel hne_S
    have hP1 : P_d * (1 / P_d) = 1 := mul_one_div_cancel hne_P
    have hs1 : s * (P_d * ⟪ξ, v⟫_ℝ / s) = P_d * ⟪ξ, v⟫_ℝ := mul_div_cancel₀ _ hs_ne
    have hSd : S_d = mu * s - ω ^ 2 := rfl
    have hPd : P_d = (lam + 2 * mu) * s - ω ^ 2 := rfl
    calc (s * S_d * P_d) *
          (1 / S_d * (S_d * v j + (lam + mu) * ⟪ξ, v⟫_ℝ * ξ j - P_d * ⟪ξ, v⟫_ℝ / s * ξ j) +
           1 / P_d * (P_d * ⟪ξ, v⟫_ℝ / s * ξ j))
        = (S_d * (1 / S_d)) * P_d * (s * S_d * v j + s * (lam + mu) * ⟪ξ, v⟫_ℝ * ξ j -
            (s * (P_d * ⟪ξ, v⟫_ℝ / s)) * ξ j) +
          (P_d * (1 / P_d)) * S_d * (s * (P_d * ⟪ξ, v⟫_ℝ / s)) * ξ j := by ring
      _ = 1 * P_d * (s * S_d * v j + s * (lam + mu) * ⟪ξ, v⟫_ℝ * ξ j - P_d * ⟪ξ, v⟫_ℝ * ξ j) +
          1 * S_d * (P_d * ⟪ξ, v⟫_ℝ) * ξ j := by rw [hS1, hP1, hs1]
      _ = (s * S_d * P_d) * v j := by rw [hSd, hPd]; ring
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs_ne hne_S) hne_P) hmul

/-- Exact Pythagorean `ℓ²` norm bound on `navierRes3`:
`‖navierRes3 m a‖² ≤ ((μ s - ω²)⁻² + ((λ + 2μ) s - ω²)⁻²) ‖a‖²`. -/
lemma navierRes3_norm_sq_le {L lam mu ω : ℝ} (hL : 0 < L) (m : Fin 3 → ℕ) (a : R3) :
    ‖navierRes3 L lam mu ω m a‖ ^ 2 ≤
      ((mu * dirEig3D L m - ω ^ 2) ^ 2)⁻¹ * ‖a‖ ^ 2 +
      (((lam + 2 * mu) * dirEig3D L m - ω ^ 2) ^ 2)⁻¹ * ‖a‖ ^ 2 := by
  set ξ := navierWaveVec L m
  set s := dirEig3D L m
  have hs_pos : 0 < s := dirEig3D_pos hL m
  have hξ_sq : ⟪ξ, ξ⟫_ℝ = s := by
    rw [real_inner_self_eq_norm_sq]; exact navierWaveVec_norm_sq L m
  set proj := (⟪ξ, a⟫_ℝ / s) • ξ
  have horth : ⟪a - proj, proj⟫_ℝ = 0 := by
    dsimp only [proj]
    rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_comm a ξ, hξ_sq,
      conj_trivial, div_mul_cancel₀ _ hs_pos.ne', sub_self, mul_zero]
  have hpyth_a : ‖a - proj‖ ^ 2 + ‖proj‖ ^ 2 = ‖a‖ ^ 2 := by
    have h1 := norm_add_sq_real (a - proj) proj
    rw [sub_add_cancel, horth, mul_zero, add_zero] at h1
    exact h1.symm
  have hnorm_res : ‖navierRes3 L lam mu ω m a‖ ^ 2 =
      ((mu * s - ω ^ 2) ^ 2)⁻¹ * ‖a - proj‖ ^ 2 +
      (((lam + 2 * mu) * s - ω ^ 2) ^ 2)⁻¹ * ‖proj‖ ^ 2 := by
    unfold navierRes3
    change ‖(1 / (mu * s - ω ^ 2)) • (a - proj) +
      (1 / ((lam + 2 * mu) * s - ω ^ 2)) • proj‖ ^ 2 = _
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, one_div_pow, one_div_pow,
      one_div, one_div]
  rw [hnorm_res]
  have hle1 : ‖a - proj‖ ^ 2 ≤ ‖a‖ ^ 2 := by linarith only [hpyth_a, sq_nonneg ‖proj‖]
  have hle2 : ‖proj‖ ^ 2 ≤ ‖a‖ ^ 2 := by linarith only [hpyth_a, sq_nonneg ‖a - proj‖]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 (by positivity))
    (mul_le_mul_of_nonneg_left hle2 (by positivity))

/-! ### Section 2b: Exact 1D & 3D Derivatives of `mixBasis1D` and `navierMode` -/

lemma hasDerivAt_neuCos1D (L : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (neuCos1D L n)
      (-Real.sqrt (neuWeight n / L) * (Real.pi * (n : ℝ) / L) *
        Real.sin (Real.pi * (n : ℝ) * (t + L / 2) / L)) t := by
  unfold neuCos1D
  have hlin : HasDerivAt (fun s => Real.pi * (n : ℝ) * (s + L / 2) / L)
      (Real.pi * (n : ℝ) / L) t := by
    have h1 : HasDerivAt (fun s => s + L / 2) 1 t := (hasDerivAt_id t).add_const (L / 2)
    have h2 := (h1.const_mul (Real.pi * (n : ℝ))).div_const L
    simpa only [mul_one] using h2
  have hcos := (Real.hasDerivAt_cos _).comp t hlin
  have hmul := hcos.const_mul (Real.sqrt (neuWeight n / L))
  simpa only [Function.comp_apply] using hmul.congr_deriv (by ring)

lemma hasDerivAt_dirSine1D (L : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (dirSine1D L k)
      ((Real.pi * ((k : ℝ) + 1) / L) * neuCos1D L (k + 1) t) t := by
  unfold dirSine1D neuCos1D neuWeight
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hlin : HasDerivAt (fun s => Real.pi * ((k : ℝ) + 1) * (s + L / 2) / L)
      (Real.pi * ((k : ℝ) + 1) / L) t := by
    have h1 : HasDerivAt (fun s => s + L / 2) 1 t := (hasDerivAt_id t).add_const (L / 2)
    have h2 := (h1.const_mul (Real.pi * ((k : ℝ) + 1))).div_const L
    simpa only [mul_one] using h2
  have hsin := (Real.hasDerivAt_sin _).comp t hlin
  have hmul := hsin.const_mul (Real.sqrt (2 / L))
  simpa only [Function.comp_apply] using hmul.congr_deriv (by ring)

lemma deriv_neuCos1D_zero (L t : ℝ) : deriv (neuCos1D L 0) t = 0 := by
  rw [(hasDerivAt_neuCos1D L 0 t).deriv]; simp

lemma deriv_neuCos1D_succ (L : ℝ) (k : ℕ) (t : ℝ) :
    deriv (neuCos1D L (k + 1)) t = -(Real.pi * ((k : ℝ) + 1) / L) * dirSine1D L k t := by
  rw [(hasDerivAt_neuCos1D L (k + 1) t).deriv]
  unfold dirSine1D neuWeight
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

lemma deriv_dirSine1D (L : ℝ) (k : ℕ) (t : ℝ) :
    deriv (dirSine1D L k) t = (Real.pi * ((k : ℝ) + 1) / L) * neuCos1D L (k + 1) t :=
  (hasDerivAt_dirSine1D L k t).deriv

lemma dirSine1D_endpoints {L : ℝ} (hL : 0 < L) (k : ℕ) :
    dirSine1D L k (-L / 2) = 0 ∧ dirSine1D L k (L / 2) = 0 := by
  unfold dirSine1D
  constructor
  · have : -L / 2 + L / 2 = 0 := by ring
    rw [this, mul_zero, zero_div, Real.sin_zero, mul_zero]
  · have h1 : Real.pi * ((k : ℝ) + 1) * (L / 2 + L / 2) / L = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']; ring
    rw [h1, Real.sin_nat_mul_pi, mul_zero]

/-- Exact 1D orthogonality of derivatives of `mixBasis1D`:
`∫_{-L/2}^{L/2} (mixBasis1D L c a)' (mixBasis1D L c b)' = (if a = b then ω_a² else 0)`. -/
lemma integral_deriv_mixBasis1D_mul {L : ℝ} (hL : 0 < L) (isCos : Bool) (a b : ℕ) :
    ∫ t in (-L / 2)..(L / 2),
      deriv (mixBasis1D L isCos a) t * deriv (mixBasis1D L isCos b) t =
      if a = b then (Real.pi * (if isCos then (a : ℝ) else (a : ℝ) + 1) / L) ^ 2 else 0 := by
  cases isCos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpt : ∀ t : ℝ, deriv (mixBasis1D L false a) t * deriv (mixBasis1D L false b) t =
        ((Real.pi * ((a : ℝ) + 1) / L) * (Real.pi * ((b : ℝ) + 1) / L)) *
          (neuCos1D L (a + 1) t * neuCos1D L (b + 1) t) := fun t => by
      have hm : ∀ k, mixBasis1D L false k = dirSine1D L k := fun _ => rfl
      rw [hm a, hm b, deriv_dirSine1D, deriv_dirSine1D]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, integral_neuCos1D_mul hL]
    by_cases hab : a = b
    · subst hab; simp [sq]
    · have hab' : a + 1 ≠ b + 1 := by omega
      simp [hab]
  · simp only [↓reduceIte]
    have hm : ∀ k, mixBasis1D L true k = neuCos1D L k := fun _ => rfl
    cases a with
    | zero =>
      have h0 : ∀ t, deriv (mixBasis1D L true 0) t * deriv (mixBasis1D L true b) t = 0 :=
        fun t => by
        rw [hm 0, deriv_neuCos1D_zero, zero_mul]
      simp_rw [h0]; simp
    | succ a' =>
      cases b with
      | zero =>
        have h0 : ∀ t, deriv (mixBasis1D L true (a' + 1)) t * deriv (mixBasis1D L true 0) t = 0 :=
          fun t => by rw [hm 0, deriv_neuCos1D_zero, mul_zero]
        simp_rw [h0]; simp
      | succ b' =>
        have hpt : ∀ t : ℝ,
            deriv (mixBasis1D L true (a' + 1)) t * deriv (mixBasis1D L true (b' + 1)) t =
            ((Real.pi * ((a' : ℝ) + 1) / L) * (Real.pi * ((b' : ℝ) + 1) / L)) *
              (dirSine1D L a' t * dirSine1D L b' t) := fun t => by
          rw [hm (a' + 1), hm (b' + 1), deriv_neuCos1D_succ, deriv_neuCos1D_succ]; ring
        simp_rw [hpt, intervalIntegral.integral_const_mul, integral_dirSine1D_mul hL]
        by_cases hab : a' = b'
        · subst hab; simp [sq]
        · have hab' : a' + 1 ≠ b' + 1 := by omega
          simp [hab]

/-- Exact partial derivative `dirDerivR b3 j (mixBasis3D L useCos n) x`. -/
lemma dirDerivR_mixBasis3D (L : ℝ) (useCos : Fin 3 → Bool) (n : Fin 3 → ℕ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (mixBasis3D L useCos n) x =
      deriv (mixBasis1D L (useCos j) (n j)) (x j) *
        ∏ i ∈ Finset.univ.erase j, mixBasis1D L (useCos i) (n i) (x i) := by
  have hd : ∀ i : Fin 3,
      HasFDerivAt (fun y : R3 => mixBasis1D L (useCos i) (n i) (y i))
        (deriv (mixBasis1D L (useCos i) (n i)) (x i) •
          (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toContinuousLinearMap) x := fun i => by
    have h1 : HasDerivAt (mixBasis1D L (useCos i) (n i))
        (deriv (mixBasis1D L (useCos i) (n i)) (x i)) (x i) :=
      ((mixBasis1D_contDiff L (useCos i) (n i)).differentiable (by simp) (x i)).hasDerivAt
    exact h1.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hprod : mixBasis3D L useCos n =
      ((fun y : R3 => mixBasis1D L (useCos 0) (n 0) (y 0)) *
       (fun y : R3 => mixBasis1D L (useCos 1) (n 1) (y 1))) *
      (fun y : R3 => mixBasis1D L (useCos 2) (n 2) (y 2)) := funext fun y => by
    unfold mixBasis3D; rw [Fin.prod_univ_three]; rfl
  have hf := ((hd 0).mul (hd 1)).mul (hd 2)
  unfold dirDerivR
  rw [hprod, hf.fderiv]
  have hproj : ∀ (k i : Fin 3),
      (LinearMap.toContinuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) k : R3 →ₗ[ℝ] ℝ)) (b3 i) =
        b3 i k := fun _ _ => rfl
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply, hproj]
  match j with
  | 0 =>
    have h0 : b3 (0 : Fin 3) 0 = 1 := by simp [b3]
    have h1 : b3 (0 : Fin 3) 1 = 0 := by simp [b3]
    have h2 : b3 (0 : Fin 3) 2 = 0 := by simp [b3]
    have he : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have hne : (1 : Fin 3) ≠ 2 := by decide
    rw [h0, h1, h2, he, Finset.prod_pair hne]; ring
  | 1 =>
    have h0 : b3 (1 : Fin 3) 0 = 0 := by simp [b3]
    have h1 : b3 (1 : Fin 3) 1 = 1 := by simp [b3]
    have h2 : b3 (1 : Fin 3) 2 = 0 := by simp [b3]
    have he : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have hne : (0 : Fin 3) ≠ 2 := by decide
    rw [h0, h1, h2, he, Finset.prod_pair hne]; ring
  | 2 =>
    have h0 : b3 (2 : Fin 3) 0 = 0 := by simp [b3]
    have h1 : b3 (2 : Fin 3) 1 = 0 := by simp [b3]
    have h2 : b3 (2 : Fin 3) 2 = 1 := by simp [b3]
    have he : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    have hne : (0 : Fin 3) ≠ 1 := by decide
    rw [h0, h1, h2, he, Finset.prod_pair hne]; ring

/-! ### Section 3: 2D Face & 3D Bulk Mode Summability + Continuous Vector Green's Operator -/

/-- Exact 2D face-mode eigenvalue sum bound:
`∑_{a,b : ℕ} ((π/L)² ((a+1)² + (b+1)²) - k²)⁻² ≤ C_face(L, k)`. -/
noncomputable def faceEigSumConst (L k : ℝ) : ℝ :=
  (L / Real.pi) ^ 4 * (16 + 4 * (2 * L * k / Real.pi + 1) ^ 2)

lemma faceEigSumConst_nonneg {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) :
    0 ≤ faceEigSumConst L k := by
  unfold faceEigSumConst; positivity

lemma summable_and_tsum_inv_faceEig_sq {L k : ℝ} (hL : 0 < L) (hg : IsIntSpectralGap L k) :
    Summable (fun p : ℕ × ℕ =>
      (((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - k ^ 2) ^ 2)⁻¹) ∧
    (∑' p : ℕ × ℕ,
      (((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - k ^ 2) ^ 2)⁻¹) ≤
      faceEigSumConst L k := by
  have hk : 0 ≤ k := hg.1.le
  set M_lo : ℕ := Nat.floor (2 * L * k / Real.pi) + 1
  set S_lo : Finset (ℕ × ℕ) := Finset.range M_lo ×ˢ Finset.range M_lo
  have h1d_sq : Summable (fun a : ℕ => ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine (h.comp_injective Nat.succ_injective).congr fun a => ?_
    simp
  have h1d_le : (∑' a : ℕ, ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤ 2 := by
    have hpar : ∀ N : ℕ, (∑ a ∈ Finset.range N, ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤ 2 := by
      intro N
      have hbound : ∀ k : ℕ, (∑ a ∈ Finset.range (k + 1), ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤
          2 - 1 / ((k : ℝ) + 1) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hstep : ((((k + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
              1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
            push_cast
            have hsub : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
                1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
              field_simp [hk1.ne', hk2.ne']; ring
            rw [hsub, ← one_div]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hk1])
          have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          rw [hcast] at hstep ⊢; linarith only [ih, hstep]
      cases N with
      | zero => simp
      | succ k =>
        have hk1 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith only [hbound k, hk1]
    exact h1d_sq.tsum_le_of_sum_range_le hpar
  have h2d_sum : Summable (fun p : ℕ × ℕ =>
      ((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ)) :=
    h1d_sq.mul_of_nonneg h1d_sq (fun _ => by positivity) (fun _ => by positivity)
  have h2d_le : (∑' p : ℕ × ℕ,
      ((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤ 4 := by
    rw [← tsum_mul_tsum_of_summable_norm h1d_sq.norm h1d_sq.norm]
    have hnn : 0 ≤ ∑' a : ℕ, ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ) := tsum_nonneg fun _ => by positivity
    nlinarith only [h1d_le, hnn]
  -- Pointwise split: `p ∈ S_lo` vs `p ∉ S_lo` (where `λ_p ≥ 2 k²`)
  set g : ℕ × ℕ → ℝ := fun p =>
    (4 * (L / Real.pi) ^ 4) * (if p ∈ S_lo then 1 else 0) +
    (4 * (L / Real.pi) ^ 4) * (((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ))
  have hg_sum : Summable g := by
    refine Summable.add ?_ (h2d_sum.mul_left _)
    exact (summable_of_ne_finset_zero (s := S_lo) fun p hp => by simp [hp]).mul_left _
  have hpt : ∀ p : ℕ × ℕ,
      (((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - k ^ 2) ^ 2)⁻¹ ≤ g p := by
    intro p
    set lam_p : ℝ := (Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ)
    by_cases hp : p ∈ S_lo
    · have hgap := hg.2 ((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2)
      have hsq : ((Real.pi / L) ^ 2 / 2) ^ 2 ≤ (lam_p - k ^ 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hgap 2; rwa [sq_abs] at h1
      have hinv : ((lam_p - k ^ 2) ^ 2)⁻¹ ≤ (((Real.pi / L) ^ 2 / 2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hsq
      have heq : (((Real.pi / L) ^ 2 / 2) ^ 2)⁻¹ = 4 * (L / Real.pi) ^ 4 := by
        field_simp [hL.ne', Real.pi_ne_zero]; ring
      dsimp only [g]; simp only [hp, ↓reduceIte, mul_one]
      have hnn : 0 ≤ (4 * (L / Real.pi) ^ 4) *
          (((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ)) := by positivity
      linarith only [hinv, heq, hnn]
    · have hnot : M_lo ≤ p.1 ∨ M_lo ≤ p.2 := by
        by_contra hlt; push Not at hlt
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩)
      have hge_M : 2 * L * k / Real.pi ≤ (M_lo : ℝ) := by
        dsimp only [M_lo]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hhi : 2 * k ^ 2 ≤ lam_p := by
        have hsq_big : (2 * L * k / Real.pi) ^ 2 ≤ (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) := by
          push_cast
          rcases hnot with h1 | h2
          · have : 2 * L * k / Real.pi ≤ (p.1 : ℝ) + 1 := by
              have h1r : (M_lo : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
              linarith only [hge_M, h1r]
            nlinarith only [this, show (0 : ℝ) ≤ 2 * L * k / Real.pi by positivity,
              sq_nonneg ((p.2 : ℝ) + 1)]
          · have : 2 * L * k / Real.pi ≤ (p.2 : ℝ) + 1 := by
              have h2r : (M_lo : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
              linarith only [hge_M, h2r]
            nlinarith only [this, show (0 : ℝ) ≤ 2 * L * k / Real.pi by positivity,
              sq_nonneg ((p.1 : ℝ) + 1)]
        have hm := mul_le_mul_of_nonneg_left hsq_big (sq_nonneg (Real.pi / L))
        have h4 : (Real.pi / L) ^ 2 * (2 * L * k / Real.pi) ^ 2 = 4 * k ^ 2 := by
          field_simp [hL.ne', Real.pi_ne_zero]; ring
        dsimp only [lam_p]; nlinarith only [hm, h4, sq_nonneg k]
      have hlam_pos : 0 < lam_p := by
        dsimp only [lam_p]; push_cast
        have : (1 : ℝ) ≤ ((p.1 : ℝ) + 1) ^ 2 + ((p.2 : ℝ) + 1) ^ 2 := by
          nlinarith only [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
        positivity
      have hdiff : lam_p / 2 ≤ lam_p - k ^ 2 := by linarith only [hhi]
      have hsq_ge : lam_p ^ 2 / 4 ≤ (lam_p - k ^ 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hdiff 2
        linarith only [h1, show (lam_p / 2) ^ 2 = lam_p ^ 2 / 4 by ring]
      have ham : 2 * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ≤
          (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; nlinarith only [sq_nonneg (((p.1 : ℝ) + 1) - ((p.2 : ℝ) + 1))]
      have ham_sq : 4 * ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 ≤
          ((((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) ham 2
        linarith only [h1, show (2 * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ 2 =
          4 * ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 by ring]
      have hlam2_ge : (Real.pi / L) ^ 4 * ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 ≤
          lam_p ^ 2 / 4 := by
        dsimp only [lam_p]
        rw [mul_pow, show ((Real.pi / L) ^ 2) ^ 2 = (Real.pi / L) ^ 4 by ring]
        have h1 := mul_le_mul_of_nonneg_left ham_sq (by positivity : 0 ≤ (Real.pi / L) ^ 4)
        linarith only [h1]
      have hinv : ((lam_p - k ^ 2) ^ 2)⁻¹ ≤
          ((Real.pi / L) ^ 4 * ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (hlam2_ge.trans hsq_ge)
      have heq : ((Real.pi / L) ^ 4 * ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ =
          (L / Real.pi) ^ 4 * (((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ)) := by
        field_simp [hL.ne', Real.pi_ne_zero]
      dsimp only [g]; simp only [hp, ↓reduceIte, mul_zero, zero_add]
      have hnn : 0 ≤ (L / Real.pi) ^ 4 *
          (((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ)) := by positivity
      linarith only [hinv, heq, hnn]
  refine ⟨Summable.of_nonneg_of_le (fun _ => by positivity) hpt hg_sum, ?_⟩
  refine (Summable.tsum_le_tsum hpt
    (Summable.of_nonneg_of_le (fun _ => by positivity) hpt hg_sum) hg_sum).trans ?_
  have hs1 : Summable (fun p : ℕ × ℕ =>
      (4 * (L / Real.pi) ^ 4) * (if p ∈ S_lo then (1 : ℝ) else 0)) :=
    (summable_of_ne_finset_zero (s := S_lo) fun p hp => by simp [hp]).mul_left _
  have hs2 : Summable (fun p : ℕ × ℕ => (4 * (L / Real.pi) ^ 4) *
      (((((p.1 : ℝ) + 1) ^ 2)⁻¹ : ℝ) * ((((p.2 : ℝ) + 1) ^ 2)⁻¹ : ℝ))) := h2d_sum.mul_left _
  have hts1 : (∑' p : ℕ × ℕ, if p ∈ S_lo then (1 : ℝ) else 0) = (S_lo.card : ℝ) := by
    rw [tsum_eq_sum (s := S_lo) (fun p hp => by simp [hp])]
    have hsum1 : (∑ p ∈ S_lo, if p ∈ S_lo then (1 : ℝ) else 0) = ∑ _p ∈ S_lo, (1 : ℝ) :=
      Finset.sum_congr rfl fun p hp => by simp [hp]
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
  dsimp only [g]
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, hts1]
  have hcard : (S_lo.card : ℝ) ≤ (2 * L * k / Real.pi + 1) ^ 2 := by
    dsimp only [S_lo, M_lo]
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfl : (Nat.floor (2 * L * k / Real.pi) : ℝ) ≤ 2 * L * k / Real.pi :=
      Nat.floor_le (by positivity)
    nlinarith only [hfl, show (0 : ℝ) ≤ 2 * L * k / Real.pi by positivity]
  have h1 := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 4 * (L / Real.pi) ^ 4)
  have h2 := mul_le_mul_of_nonneg_left h2d_le (by positivity : 0 ≤ 4 * (L / Real.pi) ^ 4)
  unfold faceEigSumConst
  linarith only [h1, h2]

/-- Spectral coefficients of the 3D Navier–Lamé Green's operator `navierGreenC L lam mu ω f`
in the `CSS/SCS/SSC` basis (`d : Fin 3`, `n : Fin 3 → ℕ`).
- Face modes (`n d = 0`): pure S-wave division `c_{d,n}(f_d) / (μ λ_{d,n} - ω²)`.
- Bulk modes (`n d = k + 1`, `m = Function.update n d k`): exact `3×3` P/S-wave resolvent
  `(navierRes3 L lam mu ω m a_m) d`. -/
noncomputable def navierGreenCoeff (L lam mu ω : ℝ) (f : R3 → R3)
    (d : Fin 3) (n : Fin 3 → ℕ) : ℝ :=
  if _h0 : n d = 0 then
    mixBasisCoeff L (navierUseCos d) (fun x => f x d) n /
      (mu * mixBasisEig3D L (navierUseCos d) n - ω ^ 2)
  else
    let m : Fin 3 → ℕ := Function.update n d (n d - 1)
    let a : R3 := WithLp.toLp 2 (fun j : Fin 3 =>
      mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)))
    navierRes3 L lam mu ω m a d

/-- Simpler explicit supremum constant built directly from `helmGreenSupConst` and
`faceEigSumConst` — zero new 3D series constants needed! -/
noncomputable def navierGreenBoundConst (L lam mu ω : ℝ) : ℝ :=
  let kS := ω / Real.sqrt mu
  let kP := ω / Real.sqrt (lam + 2 * mu)
  Real.sqrt 3 * Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3) *
    (mu⁻¹ * Real.sqrt (faceEigSumConst L kS) +
      mu⁻¹ * (helmGreenLinfConst L kS / Real.sqrt (2 / L) ^ 3) +
      (lam + 2 * mu)⁻¹ * (helmGreenLinfConst L kP / Real.sqrt (2 / L) ^ 3))

lemma navierGreenBoundConst_nonneg {L lam mu ω : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) (hω : 0 ≤ ω) :
    0 ≤ navierGreenBoundConst L lam mu ω := by
  unfold navierGreenBoundConst
  have h1 := helmGreenLinfConst_nonneg L (by positivity : 0 ≤ ω / Real.sqrt mu)
  have h2 := helmGreenLinfConst_nonneg L (by positivity : 0 ≤ ω / Real.sqrt (lam + 2 * mu))
  positivity

/-- Explicit polynomial-in-`ω` upper bound on `navierGreenBoundConst L lam mu ω`:
`navierGreenBoundConst L lam mu ω ≤ C_0 (1 + ω)²`! -/
lemma exists_navierGreenBoundConst_poly {L lam mu : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ ω : ℝ, 0 ≤ ω →
      navierGreenBoundConst L lam mu ω ≤ C_G * (1 + ω) ^ 2 := by
  set c_S : ℝ := 1 / Real.sqrt mu
  set c_P : ℝ := 1 / Real.sqrt (lam + 2 * mu)
  have hcS_pos : 0 < c_S := by positivity
  have hcP_pos : 0 < c_P := by positivity
  set C_face : ℝ := (L / Real.pi) ^ 2 * (4 + 2 * (2 * L * c_S / Real.pi + 1))
  set C_H : ℝ := helmGreenPolyCoeff L
  have hCH_nn : 0 ≤ C_H := helmGreenPolyCoeff_nonneg L
  set pre : ℝ := Real.sqrt 3 * Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3)
  set C_G : ℝ := pre * (mu⁻¹ * C_face +
      (mu⁻¹ * (1 + c_S) ^ 2 + (lam + 2 * mu)⁻¹ * (1 + c_P) ^ 2) *
        (C_H / (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3)))) + 1
  refine ⟨C_G, by positivity, fun ω hω => ?_⟩
  set kS := ω / Real.sqrt mu
  set kP := ω / Real.sqrt (lam + 2 * mu)
  have hkS_nn : 0 ≤ kS := by positivity
  have hkP_nn : 0 ≤ kP := by positivity
  have hface_le : Real.sqrt (faceEigSumConst L kS) ≤ C_face * (1 + ω) ^ 2 := by
    have h1 : faceEigSumConst L kS ≤ (C_face * (1 + ω)) ^ 2 := by
      unfold faceEigSumConst
      have hlin : 2 * L * kS / Real.pi + 1 ≤ (2 * L * c_S / Real.pi + 1) * (1 + ω) := by
        have hkSeq : kS = c_S * ω := by dsimp only [kS, c_S]; ring
        have hq : 0 ≤ 2 * L * c_S / Real.pi := by positivity
        have heq : 2 * L * (c_S * ω) / Real.pi = (2 * L * c_S / Real.pi) * ω := by ring
        rw [hkSeq, heq]; nlinarith only [hq, hω]
      have hsq : 16 + 4 * (2 * L * kS / Real.pi + 1) ^ 2 ≤
          ((4 + 2 * (2 * L * c_S / Real.pi + 1)) * (1 + ω)) ^ 2 := by
        have h2 := pow_le_pow_left₀ (by positivity) hlin 2
        have hq : 0 ≤ 2 * L * c_S / Real.pi + 1 := by positivity
        have h1ω : 1 ≤ (1 + ω) ^ 2 := by nlinarith only [hω]
        have hdiff : ((4 + 2 * (2 * L * c_S / Real.pi + 1)) * (1 + ω)) ^ 2 -
            16 * (1 + ω) ^ 2 - 4 * ((2 * L * c_S / Real.pi + 1) * (1 + ω)) ^ 2 =
            16 * (2 * L * c_S / Real.pi + 1) * (1 + ω) ^ 2 := by ring
        have hdiff_nn : 0 ≤ 16 * (2 * L * c_S / Real.pi + 1) * (1 + ω) ^ 2 := by positivity
        have hprod : 4 * ((2 * L * c_S / Real.pi + 1) * (1 + ω)) ^ 2 ≤
            ((4 + 2 * (2 * L * c_S / Real.pi + 1)) * (1 + ω)) ^ 2 - 16 * (1 + ω) ^ 2 := by
          linarith only [hdiff, hdiff_nn]
        nlinarith only [h2, h1ω, hprod]
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (L / Real.pi) ^ 4)
      refine hm.trans_eq ?_
      dsimp only [C_face]; ring
    have hrt := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    exact hrt.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hω]) (by positivity))
  have hlinf_le : ∀ k c : ℝ, 0 ≤ k → 0 < c → k = c * ω →
      helmGreenLinfConst L k / Real.sqrt (2 / L) ^ 3 ≤
        (1 + c) ^ 2 * (C_H / (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3))) * (1 + ω) ^ 2 := by
    intro k c hk_nn hc_pos hkc
    have hsup := helmGreenSupConst_le_poly hL hk_nn
    have hdef : helmGreenSupConst L k = helmGreenLinfConst L k * Real.sqrt (L ^ 3) := rfl
    rw [hdef] at hsup
    have h1 : helmGreenLinfConst L k ≤ C_H * (1 + k) ^ 2 / Real.sqrt (L ^ 3) := by
      rw [le_div_iff₀ (by positivity)]; exact hsup
    have h1k : 1 + k ≤ (1 + c) * (1 + ω) := by rw [hkc]; nlinarith only [hc_pos, hω]
    have h1k2 : (1 + k) ^ 2 ≤ (1 + c) ^ 2 * (1 + ω) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1k 2
      rwa [mul_pow] at this
    calc helmGreenLinfConst L k / Real.sqrt (2 / L) ^ 3
        ≤ (C_H * (1 + k) ^ 2 / Real.sqrt (L ^ 3)) / Real.sqrt (2 / L) ^ 3 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (C_H / (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3))) * (1 + k) ^ 2 := by
          field_simp [(by positivity : (0 : ℝ) < Real.sqrt (2 / L) ^ 3).ne',
            (by positivity : 0 < Real.sqrt (L ^ 3)).ne']
      _ ≤ (C_H / (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3))) * ((1 + c) ^ 2 * (1 + ω) ^ 2) :=
          mul_le_mul_of_nonneg_left h1k2 (by positivity)
      _ = (1 + c) ^ 2 * (C_H / (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3))) * (1 + ω) ^ 2 := by
          ring
  have hS_b := hlinf_le kS c_S hkS_nn hcS_pos (by dsimp only [kS, c_S]; ring)
  have hP_b := hlinf_le kP c_P hkP_nn hcP_pos (by dsimp only [kP, c_P]; ring)
  unfold navierGreenBoundConst
  have hcomb : pre * (mu⁻¹ * Real.sqrt (faceEigSumConst L kS) +
        mu⁻¹ * (helmGreenLinfConst L kS / Real.sqrt (2 / L) ^ 3) +
        (lam + 2 * mu)⁻¹ * (helmGreenLinfConst L kP / Real.sqrt (2 / L) ^ 3)) ≤
      (C_G - 1) * (1 + ω) ^ 2 := by
    have hinner : mu⁻¹ * Real.sqrt (faceEigSumConst L kS) +
          mu⁻¹ * (helmGreenLinfConst L kS / Real.sqrt (2 / L) ^ 3) +
          (lam + 2 * mu)⁻¹ * (helmGreenLinfConst L kP / Real.sqrt (2 / L) ^ 3) ≤
        (mu⁻¹ * C_face +
          (mu⁻¹ * (1 + c_S) ^ 2 + (lam + 2 * mu)⁻¹ * (1 + c_P) ^ 2) *
            (C_H / (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L ^ 3)))) * (1 + ω) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hface_le (inv_nonneg.mpr hmu.le)
      have hb := mul_le_mul_of_nonneg_left hS_b (inv_nonneg.mpr hmu.le)
      have hc := mul_le_mul_of_nonneg_left hP_b (inv_nonneg.mpr hl2m.le)
      linarith only [ha, hb, hc]
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp only [C_G]; ring)
  have h1w : (0 : ℝ) ≤ (1 + ω) ^ 2 := sq_nonneg _
  change pre * _ ≤ C_G * (1 + ω) ^ 2
  linarith only [hcomb, h1w]

/-- Continuous 3D Navier–Lamé spectral Green's operator `navierGreenC L lam mu ω f : R3 → R3`. -/
noncomputable def navierGreenC (L lam mu ω : ℝ) (f : R3 → R3) (x : R3) : R3 :=
  WithLp.toLp 2 (fun d : Fin 3 =>
    ∑' n : Fin 3 → ℕ, navierGreenCoeff L lam mu ω f d n * navierMode L d n x)

private lemma navier_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 := Real.sq_sqrt (add_nonneg ha hb)
  have h2 := Real.sq_sqrt ha
  have h3 := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (a + b)]

private lemma navier_tsum_comp_le {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) (hs : Summable g) :
    (∑' a, g (f a)) ≤ ∑' b, g b :=
  (hs.comp_injective hf).tsum_le_of_sum_le fun s => by
    have hmap : ∑ a ∈ s, g (f a) = ∑ b ∈ s.map ⟨f, hf⟩, g b := by
      rw [Finset.sum_map]; rfl
    change ∑ a ∈ s, g (f a) ≤ _
    rw [hmap]
    exact hs.sum_le_tsum _ fun b _ => hg b

/-! ### Section 3b: Absolute Convergence, Continuity & Uniform Bound for `navierGreenC` -/

private lemma navier_tsum_inv_succ_sq_le_two :
    Summable (fun a : ℕ => ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ∧
    (∑' a : ℕ, ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤ 2 := by
  have hs : Summable (fun a : ℕ => ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine (h.comp_injective Nat.succ_injective).congr fun a => ?_
    simp
  refine ⟨hs, ?_⟩
  have hpar : ∀ N : ℕ, (∑ a ∈ Finset.range N, ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤ 2 := by
    intro N
    have hbound : ∀ k : ℕ, (∑ a ∈ Finset.range (k + 1), ((((a : ℝ) + 1) ^ 2)⁻¹ : ℝ)) ≤
        2 - 1 / ((k : ℝ) + 1) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : ((((k + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
            1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          push_cast
          have hsub : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            field_simp [hk1.ne', hk2.ne']; ring
          rw [hsub, ← one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith only [hk1]
        have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast] at hstep ⊢; linarith only [ih, hstep]
    cases N with
    | zero => simp
    | succ k =>
      have hk1 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith only [hbound k, hk1]
  exact hs.tsum_le_of_sum_range_le hpar

/-- Component-wise Parseval / Bessel bound for a continuous vector field `f : R3 → R3` in the
`CSS/SCS/SSC` basis: `∑_n mixBasisCoeff L (navierUseCos d) (f · d) n ^ 2 = ∫ f_d²`. -/
lemma navier_mixBasis_hasSum_sq {L : ℝ} (hL : 0 < L) (d : Fin 3) {f : R3 → R3}
    (hf : Continuous f) :
    HasSum (fun n : Fin 3 → ℕ => mixBasisCoeff L (navierUseCos d) (fun x => f x d) n ^ 2)
      (∫ x in boxSetND b3 L, (f x d) ^ 2) := by
  have hfd : Continuous (fun x : R3 => f x d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp hf
  have hp := mixBasis3D_parseval hL (navierUseCos d) hfd hfd
  simpa only [sq] using hp

/-- Helper bounding `√(2/L)³ * √(∑_m (dirEig3D L m - k²)⁻²) ≤ helmGreenLinfConst L k`. -/
lemma sqrt_two_div_L_cubed_mul_sqrt_tsum_inv_helmEig_sq_le {L k : ℝ} (hL : 0 < L)
    (hk : IsHelmholtzSpectralGap L k) :
    Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m - k ^ 2)⁻¹ ^ 2) ≤
      helmGreenLinfConst L k := by
  have htsum := tsum_inv_helmEig_sq_le hL hk
  have h1 : Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m - k ^ 2)⁻¹ ^ 2) ≤
      2 * Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m)⁻¹ ^ 2) +
        2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 := by
    have ha : 0 ≤ 4 * (∑' m : Fin 3 → ℕ, (dirEig3D L m)⁻¹ ^ 2) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
    have hlow_le : (2 * L * k / Real.pi + 1) ^ 3 ≤ (2 * L * k / Real.pi + 1) ^ 4 := by
      have hge1 : (1 : ℝ) ≤ 2 * L * k / Real.pi + 1 := by
        have hk0 : 0 ≤ k := hk.1.le
        have : 0 ≤ 2 * L * k / Real.pi := by positivity
        linarith only [this]
      calc (2 * L * k / Real.pi + 1) ^ 3
          = (2 * L * k / Real.pi + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (2 * L * k / Real.pi + 1) ^ 3 * (2 * L * k / Real.pi + 1) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = (2 * L * k / Real.pi + 1) ^ 4 := by ring
    have htsum' : ∑' m : Fin 3 → ℕ, (dirEig3D L m - k ^ 2)⁻¹ ^ 2 ≤
        4 * (∑' m : Fin 3 → ℕ, (dirEig3D L m)⁻¹ ^ 2) +
          (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2 := by
      refine htsum.trans (add_le_add le_rfl ?_)
      have hm := mul_le_mul_of_nonneg_left hlow_le (by positivity : 0 ≤ 4 * (L / Real.pi) ^ 4)
      refine hm.trans_eq ?_; ring
    refine (Real.sqrt_le_sqrt htsum').trans ?_
    have hadd := navier_sqrt_add_le ha
      (sq_nonneg (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2))
    refine hadd.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (by positivity)]
  have hdir : Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m)⁻¹ ^ 2) =
      dirGreenLinfConst L := by
    unfold dirGreenLinfConst; rfl
  unfold helmGreenLinfConst
  calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m - k ^ 2)⁻¹ ^ 2)
      ≤ Real.sqrt (2 / L) ^ 3 *
          (2 * Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m)⁻¹ ^ 2) +
            2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' m : Fin 3 → ℕ, (dirEig3D L m)⁻¹ ^ 2)) +
          Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) := by
        ring
    _ = 2 * dirGreenLinfConst L +
          Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) := by
        rw [hdir]

/-- Pointwise bound on `|navierMode L d n x| ≤ √(2/L)³`. -/
lemma abs_navierMode_le {L : ℝ} (hL : 0 < L) (d : Fin 3) (n : Fin 3 → ℕ) (x : R3) :
    |navierMode L d n x| ≤ Real.sqrt (2 / L) ^ 3 := by
  unfold navierMode mixBasis3D
  rw [Fin.prod_univ_three, abs_mul, abs_mul]
  have h0 := abs_mixBasis1D_le hL (navierUseCos d 0) (n 0) (x 0)
  have h1 := abs_mixBasis1D_le hL (navierUseCos d 1) (n 1) (x 1)
  have h2 := abs_mixBasis1D_le hL (navierUseCos d 2) (n 2) (x 2)
  have h01 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
  exact (mul_le_mul h01 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Embedding a 2D face index `(a, b)` into `Fin 3 → ℕ` with coordinate `d` equal to `0`. -/
def faceIdx (d : Fin 3) (p : ℕ × ℕ) : Fin 3 → ℕ :=
  match d with
  | ⟨0, _⟩ => ![0, p.1, p.2]
  | ⟨1, _⟩ => ![p.1, 0, p.2]
  | ⟨2, _⟩ => ![p.1, p.2, 0]

lemma faceIdx_apply_self (d : Fin 3) (p : ℕ × ℕ) : faceIdx d p d = 0 := by
  fin_cases d <;> rfl

lemma faceIdx_injective (d : Fin 3) : Function.Injective (faceIdx d) := by
  intro p q hpq
  fin_cases d
  · have h1 := congrFun hpq 1; have h2 := congrFun hpq 2
    dsimp [faceIdx] at h1 h2; exact Prod.ext h1 h2
  · have h0 := congrFun hpq 0; have h2 := congrFun hpq 2
    dsimp [faceIdx] at h0 h2; exact Prod.ext h0 h2
  · have h0 := congrFun hpq 0; have h1 := congrFun hpq 1
    dsimp [faceIdx] at h0 h1; exact Prod.ext h0 h1

lemma navierModeInt_faceIdx (d : Fin 3) (p : ℕ × ℕ) :
    navierModeInt d (faceIdx d p) = (p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 := by
  unfold navierModeInt faceIdx
  rw [Fin.sum_univ_three]
  fin_cases d <;> simp

/-- `navierGreenCoeff` split sum of `|c_{d,n}|` over ALL `n : Fin 3 → ℕ` (face modes `n d = 0` +
bulk modes `n d ≥ 1`), proving absolute summability and an explicit `L² → ℓ¹` bound! -/
theorem summable_and_tsum_abs_navierGreenCoeff {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f) (d : Fin 3) :
    Summable (fun n : Fin 3 → ℕ => |navierGreenCoeff L lam mu ω f d n|) ∧
    Real.sqrt (2 / L) ^ 3 * (∑' n : Fin 3 → ℕ, |navierGreenCoeff L lam mu ω f d n|) ≤
      (Real.sqrt (2 / L) ^ 3 * mu⁻¹ * Real.sqrt (faceEigSumConst L (ω / Real.sqrt mu)) +
        mu⁻¹ * helmGreenLinfConst L (ω / Real.sqrt mu) +
        (lam + 2 * mu)⁻¹ * helmGreenLinfConst L (ω / Real.sqrt (lam + 2 * mu))) *
        Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2) := by
  have hmu : 0 < mu := hg.2.1
  have hl2m : 0 < lam + 2 * mu := hg.2.2.1
  set kS := ω / Real.sqrt mu
  set kP := ω / Real.sqrt (lam + 2 * mu)
  have hkS_gap : IsIntSpectralGap L kS := hg.2.2.2.1
  have hkP_gap : IsIntSpectralGap L kP := hg.2.2.2.2
  -- Total `L²` norm squared of `f`: `B = ∫ ‖f‖² = ∑_j ∫ f_j²`
  set B : ℝ := ∫ x in boxSetND b3 L, ‖f x‖ ^ 2
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hB_eq : B = ∑ j : Fin 3, ∫ x in boxSetND b3 L, (f x j) ^ 2 := by
    dsimp only [B]
    have hpt : ∀ x : R3, ‖f x‖ ^ 2 = ∑ j : Fin 3, (f x j) ^ 2 := fun x => by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      sl_integral_finset_sum Finset.univ (f := fun j x => (f x j) ^ 2) fun j _ =>
        integrableOn_boxSetND_of_continuousR b3 L
          (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hf).pow 2)]
  have hBd_le : ∫ x in boxSetND b3 L, (f x d) ^ 2 ≤ B := by
    rw [hB_eq]
    exact Finset.single_le_sum (f := fun j => ∫ x in boxSetND b3 L, (f x j) ^ 2)
      (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ d)
  -- Split `n` into `face` (`n d = 0`) and `bulk` (`n d ≠ 0`) via indicator functions!
  set faceTerm : (Fin 3 → ℕ) → ℝ := fun n =>
    if n d = 0 then |navierGreenCoeff L lam mu ω f d n| else 0
  set bulkTerm : (Fin 3 → ℕ) → ℝ := fun n =>
    if n d = 0 then 0 else |navierGreenCoeff L lam mu ω f d n|
  have hsplit : ∀ n, |navierGreenCoeff L lam mu ω f d n| = faceTerm n + bulkTerm n := fun n => by
    dsimp only [faceTerm, bulkTerm]; split_ifs <;> ring
  -- Part A: Face modes (`n d = 0`), indexed by `p : ℕ × ℕ` via `faceIdx d p`
  have hface_eig := summable_and_tsum_inv_faceEig_sq hL hkS_gap
  have hface_sq_b : Summable (fun p : ℕ × ℕ =>
        mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p) ^ 2) ∧
      (∑' p : ℕ × ℕ, mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p) ^ 2) ≤ B := by
    have hall := navier_mixBasis_hasSum_sq hL d hf
    have hcomp := hall.summable.comp_injective (faceIdx_injective d)
    refine ⟨hcomp, ?_⟩
    have hle := navier_tsum_comp_le (faceIdx_injective d) (fun _ => sq_nonneg _) hall.summable
    exact hle.trans (hall.tsum_eq.le.trans hBd_le)
  have hface_p : Summable (fun p : ℕ × ℕ => |navierGreenCoeff L lam mu ω f d (faceIdx d p)|) ∧
      (∑' p : ℕ × ℕ, |navierGreenCoeff L lam mu ω f d (faceIdx d p)|) ≤
        mu⁻¹ * Real.sqrt (faceEigSumConst L kS) * Real.sqrt B := by
    have hrew : ∀ p : ℕ × ℕ, |navierGreenCoeff L lam mu ω f d (faceIdx d p)| =
        mu⁻¹ * (|((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - kS ^ 2)|⁻¹ *
          |mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p)|) := fun p => by
      unfold navierGreenCoeff
      simp only [faceIdx_apply_self d p, ↓reduceDIte]; rw [ abs_div, mixBasisEig3D_navierUseCos_eq,
        navierModeInt_faceIdx]
      have hmul : mu * ((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ)) - ω ^ 2 =
          mu * ((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - kS ^ 2) := by
        dsimp only [kS]; rw [div_pow ω, Real.sq_sqrt hmu.le]; field_simp [hmu.ne']
      rw [hmul, abs_mul, abs_of_pos hmu, div_eq_mul_inv, mul_inv]; ring
    have hcs := (dfh_tsum_mul_le_sqrt_mul_sqrt
      (a := fun p : ℕ × ℕ => |((Real.pi / L) ^ 2 *
        (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - kS ^ 2)|⁻¹)
      (b := fun p : ℕ × ℕ => |mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p)|)
      (fun _ => by positivity) (fun _ => abs_nonneg _)
      (by simpa [sq_abs, inv_pow] using hface_eig.1)
      (by simpa [sq_abs] using hface_sq_b.1)).2
    have hsum_fg : Summable (fun p : ℕ × ℕ =>
        |((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - kS ^ 2)|⁻¹ *
        |mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p)|) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
        ((hface_eig.1.add hface_sq_b.1).mul_left (1 / 2 : ℝ))
      have ham := two_mul_le_add_sq
        (|((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - kS ^ 2)|⁻¹)
        (|mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p)|)
      rw [inv_pow, sq_abs, sq_abs] at ham
      linarith only [ham]
    refine ⟨(hsum_fg.mul_left mu⁻¹).congr (fun p => (hrew p).symm), ?_⟩
    simp_rw [hrew, tsum_mul_left]
    have h1 : Real.sqrt (∑' p : ℕ × ℕ,
          (|((Real.pi / L) ^ 2 * (((p.1 + 1) ^ 2 + (p.2 + 1) ^ 2 : ℕ) : ℝ) - kS ^ 2)|⁻¹) ^ 2) ≤
        Real.sqrt (faceEigSumConst L kS) := by
      refine Real.sqrt_le_sqrt ?_
      simpa only [inv_pow, sq_abs] using hface_eig.2
    have h2 : Real.sqrt (∑' p : ℕ × ℕ,
          |mixBasisCoeff L (navierUseCos d) (fun x => f x d) (faceIdx d p)| ^ 2) ≤ Real.sqrt B := by
      refine Real.sqrt_le_sqrt ?_
      simpa only [sq_abs] using hface_sq_b.2
    have hprod := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hcs.trans hprod) (inv_nonneg.mpr hmu.le)).trans_eq
      (by ring)
  -- Transfer `faceTerm` sum over `Fin 3 → ℕ` to `p : ℕ × ℕ` via `faceIdx d`
  have hface_all : Summable faceTerm ∧ (∑' n, faceTerm n) ≤
      mu⁻¹ * Real.sqrt (faceEigSumConst L kS) * Real.sqrt B := by
    have hsupp : Function.support faceTerm ⊆ Set.range (faceIdx d) := by
      intro n hn
      have h0 : n d = 0 := by
        by_contra hne; exact hn (by dsimp only [faceTerm]; simp [hne])
      fin_cases d
      · refine ⟨(n 1, n 2), ?_⟩
        ext j; fin_cases j <;> (dsimp only [faceIdx]; first | rfl | exact h0.symm)
      · refine ⟨(n 0, n 2), ?_⟩
        ext j; fin_cases j <;> (dsimp only [faceIdx]; first | rfl | exact h0.symm)
      · refine ⟨(n 0, n 1), ?_⟩
        ext j; fin_cases j <;> (dsimp only [faceIdx]; first | rfl | exact h0.symm)
    have hcomp_eq : faceTerm ∘ faceIdx d =
        fun p : ℕ × ℕ => |navierGreenCoeff L lam mu ω f d (faceIdx d p)| := funext fun p => by
      dsimp only [Function.comp_apply, faceTerm]; simp [faceIdx_apply_self d p]
    have hsupp' : ∀ n, n ∉ Set.range (faceIdx d) → faceTerm n = 0 :=
      fun n hn => by_contra fun h => hn (hsupp h)
    have hsum : Summable faceTerm := by
      rw [← (faceIdx_injective d).summable_iff hsupp', hcomp_eq]; exact hface_p.1
    have hteq : (∑' n, faceTerm n) =
        ∑' p : ℕ × ℕ, |navierGreenCoeff L lam mu ω f d (faceIdx d p)| := by
      have hhs := ((faceIdx_injective d).hasSum_iff hsupp').mpr hsum.hasSum
      rw [hcomp_eq] at hhs
      exact hhs.tsum_eq.symm
    exact ⟨hsum, hteq.le.trans hface_p.2⟩
  -- Part B: Bulk modes (`n d ≥ 1`), indexed by `m : Fin 3 → ℕ`
  let bulkIdx : (Fin 3 → ℕ) → (Fin 3 → ℕ) := fun m => Function.update m d (m d + 1)
  have hbulk_inj : Function.Injective bulkIdx := by
    intro m₁ m₂ hm
    ext j
    by_cases hjd : j = d
    · subst hjd
      have h1 := congrFun hm j
      dsimp only [bulkIdx] at h1; simp only [Function.update_self] at h1; omega
    · have h1 := congrFun hm j
      dsimp only [bulkIdx] at h1; simp only [Function.update_of_ne hjd] at h1; exact h1
  let aVec : (Fin 3 → ℕ) → R3 := fun m => WithLp.toLp 2 (fun j : Fin 3 =>
    mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)))
  have ha_sq_sum : Summable (fun m : Fin 3 → ℕ => ‖aVec m‖ ^ 2) ∧
      (∑' m : Fin 3 → ℕ, ‖aVec m‖ ^ 2) ≤ B := by
    have hj_sum : ∀ j : Fin 3,
        Summable (fun m : Fin 3 → ℕ =>
          mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)) ^ 2) ∧
        (∑' m : Fin 3 → ℕ,
          mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)) ^ 2) ≤
          ∫ x in boxSetND b3 L, (f x j) ^ 2 := fun j => by
      have hall := navier_mixBasis_hasSum_sq hL j hf
      have hinj : Function.Injective (fun m : Fin 3 → ℕ => Function.update m j (m j + 1)) := by
        intro m₁ m₂ hm; ext i
        by_cases hij : i = j
        · subst hij; have h1 := congrFun hm i; simp only [Function.update_self] at h1; omega
        · have h1 := congrFun hm i; simp only [Function.update_of_ne hij] at h1; exact h1
      have hcomp := hall.summable.comp_injective hinj
      exact ⟨hcomp,
        (navier_tsum_comp_le hinj (fun _ => sq_nonneg _) hall.summable).trans hall.tsum_eq.le⟩
    have hpt : ∀ m : Fin 3 → ℕ, ‖aVec m‖ ^ 2 =
        ∑ j : Fin 3, mixBasisCoeff L (navierUseCos j) (fun x => f x j)
          (Function.update m j (m j + 1)) ^ 2 := fun m => by
      rw [EuclideanSpace.norm_sq_eq]; simp [aVec, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    refine ⟨summable_sum fun j _ => (hj_sum j).1, ?_⟩
    rw [Summable.tsum_finsetSum (fun j _ => (hj_sum j).1), hB_eq]
    exact Finset.sum_le_sum fun j _ => (hj_sum j).2
  have hS_inv := summable_inv_helmEig_sq hL (isIntSpectralGap_to_helmholtz hkS_gap)
  have hP_inv := summable_inv_helmEig_sq hL (isIntSpectralGap_to_helmholtz hkP_gap)
  have hbulk_m : Summable (fun m : Fin 3 → ℕ => |navierGreenCoeff L lam mu ω f d (bulkIdx m)|) ∧
      Real.sqrt (2 / L) ^ 3 * (∑' m : Fin 3 → ℕ, |navierGreenCoeff L lam mu ω f d (bulkIdx m)|) ≤
        (mu⁻¹ * helmGreenLinfConst L kS + (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP) *
          Real.sqrt B := by
    have hpt_b : ∀ m : Fin 3 → ℕ, |navierGreenCoeff L lam mu ω f d (bulkIdx m)| ≤
        (mu⁻¹ * |dirEig3D L m - kS ^ 2|⁻¹ + (lam + 2 * mu)⁻¹ * |dirEig3D L m - kP ^ 2|⁻¹) *
          ‖aVec m‖ := fun m => by
      have hcoeff : navierGreenCoeff L lam mu ω f d (bulkIdx m) =
          navierRes3 L lam mu ω m (aVec m) d := by
        unfold navierGreenCoeff
        have hne : bulkIdx m d ≠ 0 := by dsimp only [bulkIdx]; simp
        simp only [hne, ↓reduceDIte]
        have hupd : Function.update (bulkIdx m) d (bulkIdx m d - 1) = m := by
          ext j; by_cases hjd : j = d
          · subst hjd; simp [bulkIdx]
          · simp [bulkIdx, hjd]
        rw [hupd]
      rw [hcoeff]
      have h1 : |navierRes3 L lam mu ω m (aVec m) d| ≤ ‖navierRes3 L lam mu ω m (aVec m)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (navierRes3 L lam mu ω m (aVec m)) d
      have hsq := navierRes3_norm_sq_le (lam := lam) (mu := mu) (ω := ω) hL m (aVec m)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _)] at hrt
      refine h1.trans (hrt.trans ?_)
      have hadd := navier_sqrt_add_le (a := ((mu * dirEig3D L m - ω ^ 2) ^ 2)⁻¹ * ‖aVec m‖ ^ 2)
        (b := (((lam + 2 * mu) * dirEig3D L m - ω ^ 2) ^ 2)⁻¹ * ‖aVec m‖ ^ 2)
        (by positivity) (by positivity)
      refine hadd.trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv, Real.sqrt_inv,
        Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
      have hS_eq : |mu * dirEig3D L m - ω ^ 2|⁻¹ = mu⁻¹ * |dirEig3D L m - kS ^ 2|⁻¹ := by
        have h1 : mu * dirEig3D L m - ω ^ 2 = mu * (dirEig3D L m - kS ^ 2) := by
          dsimp only [kS]; rw [div_pow ω, Real.sq_sqrt hmu.le]; field_simp [hmu.ne']
        rw [h1, abs_mul, abs_of_pos hmu, mul_inv]
      have hP_eq : |(lam + 2 * mu) * dirEig3D L m - ω ^ 2|⁻¹ =
          (lam + 2 * mu)⁻¹ * |dirEig3D L m - kP ^ 2|⁻¹ := by
        have h1 : (lam + 2 * mu) * dirEig3D L m - ω ^ 2 =
            (lam + 2 * mu) * (dirEig3D L m - kP ^ 2) := by
          dsimp only [kP]; rw [div_pow, Real.sq_sqrt hl2m.le]; field_simp [hl2m.ne']
        rw [h1, abs_mul, abs_of_pos hl2m, mul_inv]
      rw [hS_eq, hP_eq]; ring
    have hsum_S : Summable (fun m : Fin 3 → ℕ => |dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        ((hS_inv.add ha_sq_sum.1).mul_left (1 / 2 : ℝ))
      have ham := two_mul_le_add_sq (|dirEig3D L m - kS ^ 2|⁻¹) ‖aVec m‖
      rw [inv_pow, sq_abs, ← inv_pow] at ham
      linarith only [ham]
    have hsum_P : Summable (fun m : Fin 3 → ℕ => |dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        ((hP_inv.add ha_sq_sum.1).mul_left (1 / 2 : ℝ))
      have ham := two_mul_le_add_sq (|dirEig3D L m - kP ^ 2|⁻¹) ‖aVec m‖
      rw [inv_pow, sq_abs, ← inv_pow] at ham
      linarith only [ham]
    have hdom : Summable (fun m : Fin 3 → ℕ =>
        (mu⁻¹ * |dirEig3D L m - kS ^ 2|⁻¹ + (lam + 2 * mu)⁻¹ * |dirEig3D L m - kP ^ 2|⁻¹) *
          ‖aVec m‖) := by
      refine ((hsum_S.mul_left mu⁻¹).add (hsum_P.mul_left (lam + 2 * mu)⁻¹)).congr fun m => by ring
    have hsum_b : Summable (fun m : Fin 3 → ℕ => |navierGreenCoeff L lam mu ω f d (bulkIdx m)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_b hdom
    refine ⟨hsum_b, ?_⟩
    have hle1 := Summable.tsum_le_tsum hpt_b hsum_b hdom
    have hdom_eq : (∑' m : Fin 3 → ℕ,
        (mu⁻¹ * |dirEig3D L m - kS ^ 2|⁻¹ + (lam + 2 * mu)⁻¹ * |dirEig3D L m - kP ^ 2|⁻¹) *
          ‖aVec m‖) =
        mu⁻¹ * (∑' m : Fin 3 → ℕ, |dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖) +
        (lam + 2 * mu)⁻¹ * (∑' m : Fin 3 → ℕ, |dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖) := by
      have hrew : (fun m : Fin 3 → ℕ =>
          (mu⁻¹ * |dirEig3D L m - kS ^ 2|⁻¹ + (lam + 2 * mu)⁻¹ * |dirEig3D L m - kP ^ 2|⁻¹) *
            ‖aVec m‖) = fun m =>
          mu⁻¹ * (|dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖) +
          (lam + 2 * mu)⁻¹ * (|dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖) := funext fun _ => by ring
      rw [hrew, (hsum_S.mul_left mu⁻¹).tsum_add (hsum_P.mul_left (lam + 2 * mu)⁻¹),
        tsum_mul_left, tsum_mul_left]
    rw [hdom_eq] at hle1
    have hcsS := (dfh_tsum_mul_le_sqrt_mul_sqrt
      (a := fun m : Fin 3 → ℕ => |dirEig3D L m - kS ^ 2|⁻¹)
      (b := fun m : Fin 3 → ℕ => ‖aVec m‖)
      (fun _ => by positivity) (fun _ => norm_nonneg _)
      (by simpa [inv_pow, sq_abs] using hS_inv) ha_sq_sum.1).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_sq_sum.2) (Real.sqrt_nonneg _))
    have hcsP := (dfh_tsum_mul_le_sqrt_mul_sqrt
      (a := fun m : Fin 3 → ℕ => |dirEig3D L m - kP ^ 2|⁻¹)
      (b := fun m : Fin 3 → ℕ => ‖aVec m‖)
      (fun _ => by positivity) (fun _ => norm_nonneg _)
      (by simpa [inv_pow, sq_abs] using hP_inv) ha_sq_sum.1).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_sq_sum.2) (Real.sqrt_nonneg _))
    have hS_linf : Real.sqrt (2 / L) ^ 3 *
        Real.sqrt (∑' m : Fin 3 → ℕ, (|dirEig3D L m - kS ^ 2|⁻¹) ^ 2) ≤
        helmGreenLinfConst L kS := by
      simpa [inv_pow, sq_abs] using
        sqrt_two_div_L_cubed_mul_sqrt_tsum_inv_helmEig_sq_le hL
          (isIntSpectralGap_to_helmholtz hkS_gap)
    have hP_linf : Real.sqrt (2 / L) ^ 3 *
        Real.sqrt (∑' m : Fin 3 → ℕ, (|dirEig3D L m - kP ^ 2|⁻¹) ^ 2) ≤
        helmGreenLinfConst L kP := by
      simpa [inv_pow, sq_abs] using
        sqrt_two_div_L_cubed_mul_sqrt_tsum_inv_helmEig_sq_le hL
          (isIntSpectralGap_to_helmholtz hkP_gap)
    have hS_tot : Real.sqrt (2 / L) ^ 3 * (mu⁻¹ * ∑' m, |dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖) ≤
        mu⁻¹ * helmGreenLinfConst L kS * Real.sqrt B := by
      calc Real.sqrt (2 / L) ^ 3 * (mu⁻¹ * ∑' m, |dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖)
          ≤ Real.sqrt (2 / L) ^ 3 * (mu⁻¹ *
              (Real.sqrt (∑' m, (|dirEig3D L m - kS ^ 2|⁻¹) ^ 2) * Real.sqrt B)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcsS (inv_nonneg.mpr hmu.le))
              (by positivity)
        _ = mu⁻¹ * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' m, (|dirEig3D L m - kS ^ 2|⁻¹) ^ 2)) *
              Real.sqrt B := by ring
        _ ≤ mu⁻¹ * helmGreenLinfConst L kS * Real.sqrt B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_linf (inv_nonneg.mpr hmu.le)) (Real.sqrt_nonneg _)
    have hP_tot : Real.sqrt (2 / L) ^ 3 *
        ((lam + 2 * mu)⁻¹ * ∑' m, |dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖) ≤
        (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP * Real.sqrt B := by
      calc Real.sqrt (2 / L) ^ 3 *
            ((lam + 2 * mu)⁻¹ * ∑' m, |dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖)
          ≤ Real.sqrt (2 / L) ^ 3 * ((lam + 2 * mu)⁻¹ *
              (Real.sqrt (∑' m, (|dirEig3D L m - kP ^ 2|⁻¹) ^ 2) * Real.sqrt B)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcsP (inv_nonneg.mpr hl2m.le))
              (by positivity)
        _ = (lam + 2 * mu)⁻¹ *
              (Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' m, (|dirEig3D L m - kP ^ 2|⁻¹) ^ 2)) *
              Real.sqrt B := by ring
        _ ≤ (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP * Real.sqrt B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP_linf (inv_nonneg.mpr hl2m.le)) (Real.sqrt_nonneg _)
    calc Real.sqrt (2 / L) ^ 3 * (∑' m, |navierGreenCoeff L lam mu ω f d (bulkIdx m)|)
        ≤ Real.sqrt (2 / L) ^ 3 *
            (mu⁻¹ * (∑' m, |dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖) +
             (lam + 2 * mu)⁻¹ * (∑' m, |dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖)) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = Real.sqrt (2 / L) ^ 3 * (mu⁻¹ * ∑' m, |dirEig3D L m - kS ^ 2|⁻¹ * ‖aVec m‖) +
          Real.sqrt (2 / L) ^ 3 *
            ((lam + 2 * mu)⁻¹ * ∑' m, |dirEig3D L m - kP ^ 2|⁻¹ * ‖aVec m‖) := by ring
      _ ≤ (mu⁻¹ * helmGreenLinfConst L kS + (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP) *
            Real.sqrt B := by linarith only [hS_tot, hP_tot]
  -- Transfer `bulkTerm` to `Fin 3 → ℕ` via `bulkIdx`
  have hbulk_all : Summable bulkTerm ∧
      Real.sqrt (2 / L) ^ 3 * (∑' n, bulkTerm n) ≤
        (mu⁻¹ * helmGreenLinfConst L kS + (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP) *
          Real.sqrt B := by
    have hsupp : Function.support bulkTerm ⊆ Set.range bulkIdx := by
      intro n hn
      have hne : n d ≠ 0 := by
        intro h0; exact hn (by dsimp only [bulkTerm]; simp [h0])
      refine ⟨Function.update n d (n d - 1), ?_⟩
      ext j; by_cases hjd : j = d
      · subst hjd; dsimp only [bulkIdx]; simp; omega
      · dsimp only [bulkIdx]; simp [hjd]
    have hcomp_eq : bulkTerm ∘ bulkIdx =
        fun m => |navierGreenCoeff L lam mu ω f d (bulkIdx m)| := funext fun m => by
      have hne : bulkIdx m d ≠ 0 := by dsimp only [bulkIdx]; simp
      dsimp only [Function.comp_apply, bulkTerm]; simp [hne]
    have hsupp' : ∀ n, n ∉ Set.range bulkIdx → bulkTerm n = 0 :=
      fun n hn => by_contra fun h => hn (hsupp h)
    have hsum : Summable bulkTerm := by
      rw [← hbulk_inj.summable_iff hsupp', hcomp_eq]; exact hbulk_m.1
    have hteq : (∑' n, bulkTerm n) = ∑' m, |navierGreenCoeff L lam mu ω f d (bulkIdx m)| := by
      have hhs := (hbulk_inj.hasSum_iff hsupp').mpr hsum.hasSum
      rw [hcomp_eq] at hhs
      exact hhs.tsum_eq.symm
    exact ⟨hsum, hteq ▸ hbulk_m.2⟩
  -- Combine face + bulk!
  have hsum_all : Summable (fun n => |navierGreenCoeff L lam mu ω f d n|) :=
    (hface_all.1.add hbulk_all.1).congr fun n => (hsplit n).symm
  refine ⟨hsum_all, ?_⟩
  simp_rw [hsplit]
  rw [hface_all.1.tsum_add hbulk_all.1, mul_add]
  have hf_le := mul_le_mul_of_nonneg_left hface_all.2 (by positivity : 0 ≤ Real.sqrt (2 / L) ^ 3)
  linarith only [hf_le, hbulk_all.2]

/-- Continuity of `navierGreenC L lam mu ω f : R3 → R3` via Weierstrass M-test. -/
theorem continuous_navierGreenC {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f) :
    Continuous (navierGreenC L lam mu ω f) := by
  have hcomp : ∀ d : Fin 3, Continuous (fun x : R3 =>
      ∑' n : Fin 3 → ℕ, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) := fun d => by
    refine continuous_tsum
      (fun n => continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous)
      ((summable_and_tsum_abs_navierGreenCoeff hL hg hf d).1.mul_right (Real.sqrt (2 / L) ^ 3))
      fun n x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n x) (abs_nonneg _)
  have hpi : Continuous (fun x : R3 => fun d : Fin 3 =>
      ∑' n : Fin 3 → ℕ, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
    continuous_pi hcomp
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

/-- Pointwise `ℝ³` norm bound `‖navierGreenC L lam mu ω f x‖ ≤ navierGreenBoundConst L lam mu ω * M`
whenever `‖f y‖ ≤ M` on `closedBox3 L`! -/
theorem norm_navierGreenC_le {L lam mu ω M : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) (hM : 0 ≤ M)
    {f : R3 → R3} (hf : Continuous f) (hfb : ∀ y ∈ closedBox3 L, ‖f y‖ ≤ M) (x : R3) :
    ‖navierGreenC L lam mu ω f x‖ ≤ navierGreenBoundConst L lam mu ω * M := by
  have hmu : 0 < mu := hg.2.1
  have hl2m : 0 < lam + 2 * mu := hg.2.2.1
  set kS := ω / Real.sqrt mu
  set kP := ω / Real.sqrt (lam + 2 * mu)
  have hL2 : Real.sqrt (∫ y in boxSetND b3 L, ‖f y‖ ^ 2) ≤ Real.sqrt (L ^ 3) * M := by
    have hint : ∫ y in boxSetND b3 L, ‖f y‖ ^ 2 ≤ L ^ 3 * M ^ 2 := by
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L (hf.norm.pow 2))
        (integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => M ^ 2) continuous_const)
        (measurableSet_boxSetND b3 L) fun y hy => ?_).trans_eq ?_
      · exact pow_le_pow_left₀ (norm_nonneg _) (hfb y (boxSetND_subset_closedBox3 L hy)) 2
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
    have hrt := Real.sqrt_le_sqrt hint
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM] at hrt
    exact hrt
  set C_comp : ℝ :=
    (Real.sqrt (2 / L) ^ 3 * mu⁻¹ * Real.sqrt (faceEigSumConst L kS) +
      mu⁻¹ * helmGreenLinfConst L kS +
      (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP) * (Real.sqrt (L ^ 3) * M)
  have hCcomp_nn : 0 ≤ C_comp := by
    have h1 := helmGreenLinfConst_nonneg L hg.2.2.2.1.1.le
    have h2 := helmGreenLinfConst_nonneg L hg.2.2.2.2.1.le
    dsimp only [C_comp]; positivity
  have hcomp_le : ∀ d : Fin 3, |navierGreenC L lam mu ω f x d| ≤ C_comp := fun d => by
    have hsum_d := summable_and_tsum_abs_navierGreenCoeff hL hg hf d
    have habs_le : |∑' n : Fin 3 → ℕ, navierGreenCoeff L lam mu ω f d n * navierMode L d n x| ≤
        Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ, |navierGreenCoeff L lam mu ω f d n| := by
      have hterm : ∀ n, ‖navierGreenCoeff L lam mu ω f d n * navierMode L d n x‖ ≤
          Real.sqrt (2 / L) ^ 3 * |navierGreenCoeff L lam mu ω f d n| := fun n => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt (2 / L) ^ 3)]
        exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n x) (abs_nonneg _)
      have h1 := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        hterm (hsum_d.1.mul_left _))
      have h2 := Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_d.1.mul_left _))
        (hsum_d.1.mul_left _)
      rw [tsum_mul_left] at h2
      simpa [Real.norm_eq_abs] using h1.trans h2
    change |∑' n : Fin 3 → ℕ, navierGreenCoeff L lam mu ω f d n * navierMode L d n x| ≤ C_comp
    have hpre_nn : 0 ≤ Real.sqrt (2 / L) ^ 3 * mu⁻¹ * Real.sqrt (faceEigSumConst L kS) +
        mu⁻¹ * helmGreenLinfConst L kS + (lam + 2 * mu)⁻¹ * helmGreenLinfConst L kP := by
      have h1 := helmGreenLinfConst_nonneg L hg.2.2.2.1.1.le
      have h2 := helmGreenLinfConst_nonneg L hg.2.2.2.2.1.le
      positivity
    exact habs_le.trans (hsum_d.2.trans (mul_le_mul_of_nonneg_left hL2 hpre_nn))
  have hnorm_sq : ‖navierGreenC L lam mu ω f x‖ ^ 2 ≤ (Real.sqrt 3 * C_comp) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_le 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_le 1) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_le 2) 2
    rw [sq_abs] at h0 h1 h2
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [h0, h1, h2]
  have hnorm_le := (Real.sqrt_le_sqrt hnorm_sq).trans_eq (Real.sqrt_sq (by positivity))
  rw [Real.sqrt_sq (norm_nonneg _)] at hnorm_le
  refine hnorm_le.trans_eq ?_
  unfold navierGreenBoundConst; dsimp only [C_comp]
  have hrt_ne : Real.sqrt (2 / L) ^ 3 ≠ 0 := by positivity
  field_simp [hrt_ne]
  ring

/-- Linearity of `navierGreenCoeff` and `navierGreenC`: add, sub, smul, zero. -/
lemma navierGreenCoeff_add {L lam mu ω : ℝ} {f g : R3 → R3}
    (hf : Continuous f) (hg : Continuous g) (d : Fin 3) (n : Fin 3 → ℕ) :
    navierGreenCoeff L lam mu ω (fun x => f x + g x) d n =
      navierGreenCoeff L lam mu ω f d n + navierGreenCoeff L lam mu ω g d n := by
  have hmc : ∀ (j : Fin 3) (k : Fin 3 → ℕ),
      mixBasisCoeff L (navierUseCos j) (fun x => (f x + g x) j) k =
        mixBasisCoeff L (navierUseCos j) (fun x => f x j) k +
        mixBasisCoeff L (navierUseCos j) (fun x => g x j) k := fun j k => by
    unfold mixBasisCoeff
    have hpt : ∀ x, (f x + g x) j * mixBasis3D L (navierUseCos j) k x =
        f x j * mixBasis3D L (navierUseCos j) k x +
        g x j * mixBasis3D L (navierUseCos j) k x := fun x => by
      simp [PiLp.add_apply, add_mul]
    have hi1 : IntegrableOn (fun x => f x j * mixBasis3D L (navierUseCos j) k x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hf).mul
          (mixBasis3D_contDiff L (navierUseCos j) k).continuous)
    have hi2 : IntegrableOn (fun x => g x j * mixBasis3D L (navierUseCos j) k x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hg).mul
          (mixBasis3D_contDiff L (navierUseCos j) k).continuous)
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_add hi1 hi2]
  unfold navierGreenCoeff
  split_ifs with h0
  · rw [hmc d n, add_div]
  · simp_rw [hmc]
    set m : Fin 3 → ℕ := Function.update n d (n d - 1)
    set af : R3 := WithLp.toLp 2 (fun j : Fin 3 =>
      mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)))
    set ag : R3 := WithLp.toLp 2 (fun j : Fin 3 =>
      mixBasisCoeff L (navierUseCos j) (fun x => g x j) (Function.update m j (m j + 1)))
    have hsum_eq : WithLp.toLp 2 (fun j : Fin 3 =>
        mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)) +
        mixBasisCoeff L (navierUseCos j) (fun x => g x j) (Function.update m j (m j + 1))) =
        af + ag := by ext j; simp [af, ag]
    rw [hsum_eq]
    unfold navierRes3
    simp only [inner_add_right, add_div, add_smul, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

lemma navierGreenCoeff_smul {L lam mu ω c : ℝ} {f : R3 → R3} (d : Fin 3) (n : Fin 3 → ℕ) :
    navierGreenCoeff L lam mu ω (fun x => c • f x) d n =
      c * navierGreenCoeff L lam mu ω f d n := by
  have hmc : ∀ (j : Fin 3) (k : Fin 3 → ℕ),
      mixBasisCoeff L (navierUseCos j) (fun x => (c • f x) j) k =
        c * mixBasisCoeff L (navierUseCos j) (fun x => f x j) k := fun j k => by
    unfold mixBasisCoeff
    have hpt : ∀ x, (c • f x) j * mixBasis3D L (navierUseCos j) k x =
        c * (f x j * mixBasis3D L (navierUseCos j) k x) := fun x => by
      simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_const_mul]
  unfold navierGreenCoeff
  split_ifs with h0
  · rw [hmc d n, mul_div_assoc]
  · simp_rw [hmc]
    set m : Fin 3 → ℕ := Function.update n d (n d - 1)
    set af : R3 := WithLp.toLp 2 (fun j : Fin 3 =>
      mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)))
    have hsm_eq : WithLp.toLp 2 (fun j : Fin 3 =>
        c * mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1))) =
        c • af := by ext j; simp [af]
    rw [hsm_eq]
    unfold navierRes3
    simp only [inner_smul_right, mul_div_assoc, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

lemma navierGreenC_add {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f g : R3 → R3}
    (hf : Continuous f) (hg_c : Continuous g) (x : R3) :
    navierGreenC L lam mu ω (fun y => f y + g y) x =
      navierGreenC L lam mu ω f x + navierGreenC L lam mu ω g x := by
  ext d
  simp only [navierGreenC, PiLp.add_apply, WithLp.ofLp_toLp]
  have hs : ∀ (u : R3 → R3), Continuous u →
      Summable (fun n : Fin 3 → ℕ => navierGreenCoeff L lam mu ω u d n * navierMode L d n x) :=
    fun u hu => Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt (2 / L) ^ 3)]
        exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n x) (abs_nonneg _))
      ((summable_and_tsum_abs_navierGreenCoeff hL hg hu d).1.mul_left _))
  simp_rw [navierGreenCoeff_add hf hg_c, add_mul]
  exact (hs f hf).tsum_add (hs g hg_c)

lemma navierGreenC_smul {L lam mu ω c : ℝ} (f : R3 → R3) (x : R3) :
    navierGreenC L lam mu ω (fun y => c • f y) x = c • navierGreenC L lam mu ω f x := by
  ext d
  simp only [navierGreenC, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
  simp_rw [navierGreenCoeff_smul, mul_assoc, tsum_mul_left]

lemma navierGreenC_sub {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f g : R3 → R3}
    (hf : Continuous f) (hg_c : Continuous g) (x : R3) :
    navierGreenC L lam mu ω (fun y => f y - g y) x =
      navierGreenC L lam mu ω f x - navierGreenC L lam mu ω g x := by
  have heq : (fun y => f y - g y) = (fun y => f y + (fun z => (-1 : ℝ) • g z) y) :=
    funext fun y => by simp [sub_eq_add_neg]
  have hcg : Continuous (fun z => (-1 : ℝ) • g z) := hg_c.const_smul (-1 : ℝ)
  have h1 := navierGreenC_add hL hg hf hcg x
  have h2 := navierGreenC_smul (L := L) (lam := lam) (mu := mu) (ω := ω) (c := (-1 : ℝ)) g x
  rw [heq, h1, h2]
  simp [sub_eq_add_neg]

lemma navierGreenC_zero (L lam mu ω : ℝ) (x : R3) :
    navierGreenC L lam mu ω (fun _ => 0) x = 0 := by
  have h := navierGreenC_smul (L := L) (lam := lam) (mu := mu) (ω := ω) (c := 0) (fun _ => 0) x
  simpa using h

/-- `navierGreenC` restricted to `C(closedBox3 L, ℝ³)` (`ContinuousMap`). -/
noncomputable def navierGreenCB {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) (f : R3 → R3) (hf : Continuous f) :
    C(closedBox3 L, R3) :=
  ⟨fun x => navierGreenC L lam mu ω f x.1,
    (continuous_navierGreenC hL hg hf).comp continuous_subtype_val⟩

lemma norm_navierGreenCB_le {L lam mu ω M : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) (hM : 0 ≤ M)
    {f : R3 → R3} (hf : Continuous f) (hfb : ∀ y ∈ closedBox3 L, ‖f y‖ ≤ M) :
    ‖navierGreenCB hL hg f hf‖ ≤ navierGreenBoundConst L lam mu ω * M := by
  rw [ContinuousMap.norm_le _ (mul_nonneg
    (navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le) hM)]
  intro x
  exact norm_navierGreenC_le hL hg hM hf hfb x.1

/-! ### Section 4: `H¹_{Nav,0}(Q_L; ℝ³)`, Exact Physical Cauchy-Stress Form & Green's Identity -/

/-- Vector `H¹(Q_L; ℝ³)` Sobolev space as 3 scalar `H1Box3 L` components. -/
abbrev H1Box3Vec (L : ℝ) := Fin 3 → H1Box3 L

/-- Embed a `C¹` vector field `u : R3 → R3` into `H1Box3Vec L`. -/
noncomputable def embH1Vec (L : ℝ) (hL : 0 < L) (u : R3 → R3)
    (hu : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => u x d)) : H1Box3Vec L :=
  fun d => embH1 L hL (fun x => u x d) (hu d)

/-- `H1Box3 L` embedding of the scalar `CSS/SCS/SSC` mode `navierMode L d n`. -/
noncomputable def navierModeH1 {L : ℝ} (hL : 0 < L) (d : Fin 3) (n : Fin 3 → ℕ) : H1Box3 L :=
  embH1 L hL (navierMode L d n) ((mixBasis3D_contDiff L (navierUseCos d) n).of_le (by simp))

/-- Vector basis element `navierModeH1 hL d n • e_d` in `H1Box3Vec L`. -/
noncomputable def navierBasisVecH1 {L : ℝ} (hL : 0 < L) (d : Fin 3) (n : Fin 3 → ℕ) :
    H1Box3Vec L :=
  fun j => if j = d then navierModeH1 hL d n else 0

/-- Closed `H¹_{Nav,0}(Q_L; ℝ³)` subspace generated by the `CSS/SCS/SSC` Navier-slip modes. -/
noncomputable def H1Nav0Box3 (L : ℝ) (hL : 0 < L) : Submodule ℝ (H1Box3Vec L) :=
  (Submodule.span ℝ
    {v : H1Box3Vec L |
      ∃ (d : Fin 3) (n : Fin 3 → ℕ), v = navierBasisVecH1 hL d n}).topologicalClosure

/-- Polarization of `h1_norm_sq_eq`: `⟪u, v⟫_{H¹} = ⟪val u, val v⟫_{L²} + ⟪grad u, grad v⟫_{L²}`. -/
private lemma navier_h1_inner_eq (L : ℝ) (u v : H1Box3 L) :
    ⟪u, v⟫_ℝ = ⟪h1ValLp L u, h1ValLp L v⟫_ℝ + ⟪h1GradLp L u, h1GradLp L v⟫_ℝ := by
  have h1 := h1_norm_sq_eq L (u + v)
  have h2 := h1_norm_sq_eq L (u - v)
  simp only [h1ValNormSq, h1GradNormSq, map_add, map_sub] at h1 h2
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at h2
  linarith

/-- Exact `L²` value inner product of two embedded `C¹` functions. -/
lemma navier_h1ValLp_embH1_inner {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ⟪h1ValLp L (embH1 L hL u hu), h1ValLp L (embH1 L hL v hv)⟫_ℝ =
      ∫ x in boxSetND b3 L, u x * v x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h1ValLp_embH1_coeFn L hL u hu, h1ValLp_embH1_coeFn L hL v hv] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Exact `L²` gradient inner product of two embedded `C¹` functions. -/
private lemma navier_h1GradLp_embH1_inner {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ⟪h1GradLp L (embH1 L hL u hu), h1GradLp L (embH1 L hL v hv)⟫_ℝ =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDerivR b3 j u x * dirDerivR b3 j v x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h1GradLp_embH1_coeFn L hL u hu, h1GradLp_embH1_coeFn L hL v hv] with x h1 h2
  rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_trivial, gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
  exact mul_comm _ _

/-- `h1ValLp L (embH1 L hL u hu)` equals `toLp u` in `Lp ℝ 2 (μBox3 L)`. -/
lemma navier_h1ValLp_embH1 (L : ℝ) (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    h1ValLp L (embH1 L hL u hu) =
      (memLp_two_μBox3_of_continuous L hu.continuous).toLp u := by
  ext1
  filter_upwards [h1ValLp_embH1_coeFn L hL u hu,
    (memLp_two_μBox3_of_continuous L hu.continuous).coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- Squared `L²` distance between `toLp f` and `toLp g` for continuous `f, g`. -/
private lemma navier_lp_inner_sub_toLp_self (L : ℝ) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ⟪(memLp_two_μBox3_of_continuous L hf).toLp f - (memLp_two_μBox3_of_continuous L hg).toLp g,
      (memLp_two_μBox3_of_continuous L hf).toLp f -
        (memLp_two_μBox3_of_continuous L hg).toLp g⟫_ℝ =
      ∫ x in boxSetND b3 L, (f x - g x) ^ 2 := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_sub
      ((memLp_two_μBox3_of_continuous L hf).toLp f)
      ((memLp_two_μBox3_of_continuous L hg).toLp g),
    (memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L hg).coeFn_toLp] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial]; ring

/-- Exact `H1Box3 L` inner product of `navierModeH1`:
`⟪navierModeH1 d n, navierModeH1 d m⟫_{H¹} = (1 + mixBasisEig3D) δ_{n,m}`! -/
lemma inner_navierModeH1 {L : ℝ} (hL : 0 < L) (d : Fin 3) (n m : Fin 3 → ℕ) :
    ⟪navierModeH1 hL d n, navierModeH1 hL d m⟫_ℝ =
      if n = m then 1 + mixBasisEig3D L (navierUseCos d) n else 0 := by
  have hn_cd : ContDiff ℝ 1 (navierMode L d n) :=
    (mixBasis3D_contDiff L (navierUseCos d) n).of_le (by simp)
  have hm_cd : ContDiff ℝ 1 (navierMode L d m) :=
    (mixBasis3D_contDiff L (navierUseCos d) m).of_le (by simp)
  have hval : ⟪h1ValLp L (navierModeH1 hL d n), h1ValLp L (navierModeH1 hL d m)⟫_ℝ =
      if n = m then 1 else 0 := by
    unfold navierModeH1
    rw [navier_h1ValLp_embH1_inner hL hn_cd hm_cd]
    exact mixBasis3D_orthonormal hL (navierUseCos d) n m
  have hgrad : ⟪h1GradLp L (navierModeH1 hL d n), h1GradLp L (navierModeH1 hL d m)⟫_ℝ =
      if n = m then mixBasisEig3D L (navierUseCos d) n else 0 := by
    unfold navierModeH1
    rw [navier_h1GradLp_embH1_inner hL hn_cd hm_cd, sl_integral_finset_sum Finset.univ]
    · have hj : ∀ j : Fin 3,
          ∫ x in boxSetND b3 L,
            dirDerivR b3 j (navierMode L d n) x * dirDerivR b3 j (navierMode L d m) x =
          if n = m then
            (Real.pi * (if navierUseCos d j then (n j : ℝ) else (n j : ℝ) + 1) / L) ^ 2
          else 0 := fun j => by
        have hsep : ∀ x : R3,
            dirDerivR b3 j (navierMode L d n) x * dirDerivR b3 j (navierMode L d m) x =
            ((if j = 0 then deriv (mixBasis1D L (navierUseCos d 0) (n 0)) (x 0) *
                  deriv (mixBasis1D L (navierUseCos d 0) (m 0)) (x 0)
              else mixBasis1D L (navierUseCos d 0) (n 0) (x 0) *
                  mixBasis1D L (navierUseCos d 0) (m 0) (x 0)) *
             (if j = 1 then deriv (mixBasis1D L (navierUseCos d 1) (n 1)) (x 1) *
                  deriv (mixBasis1D L (navierUseCos d 1) (m 1)) (x 1)
              else mixBasis1D L (navierUseCos d 1) (n 1) (x 1) *
                  mixBasis1D L (navierUseCos d 1) (m 1) (x 1))) *
             (if j = 2 then deriv (mixBasis1D L (navierUseCos d 2) (n 2)) (x 2) *
                  deriv (mixBasis1D L (navierUseCos d 2) (m 2)) (x 2)
              else mixBasis1D L (navierUseCos d 2) (n 2) (x 2) *
                  mixBasis1D L (navierUseCos d 2) (m 2) (x 2)) := fun x => by
          unfold navierMode
          rw [dirDerivR_mixBasis3D, dirDerivR_mixBasis3D]
          match j with
          | 0 =>
            have he : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
            have hne : (1 : Fin 3) ≠ 2 := by decide
            rw [he, Finset.prod_pair hne, Finset.prod_pair hne]; simp; ring
          | 1 =>
            have he : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
            have hne : (0 : Fin 3) ≠ 2 := by decide
            rw [he, Finset.prod_pair hne, Finset.prod_pair hne]; simp; ring
          | 2 =>
            have he : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
            have hne : (0 : Fin 3) ≠ 1 := by decide
            rw [he, Finset.prod_pair hne, Finset.prod_pair hne]; simp; ring
        rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsep)]
        change (∫ x : Rd 3 in boxSetND b3 L, _) = _
        rw [boxIntegral_sep3 hL
          (f0 := fun t => if j = 0 then deriv (mixBasis1D L (navierUseCos d 0) (n 0)) t *
              deriv (mixBasis1D L (navierUseCos d 0) (m 0)) t
            else mixBasis1D L (navierUseCos d 0) (n 0) t *
              mixBasis1D L (navierUseCos d 0) (m 0) t)
          (f1 := fun t => if j = 1 then deriv (mixBasis1D L (navierUseCos d 1) (n 1)) t *
              deriv (mixBasis1D L (navierUseCos d 1) (m 1)) t
            else mixBasis1D L (navierUseCos d 1) (n 1) t *
              mixBasis1D L (navierUseCos d 1) (m 1) t)
          (f2 := fun t => if j = 2 then deriv (mixBasis1D L (navierUseCos d 2) (n 2)) t *
              deriv (mixBasis1D L (navierUseCos d 2) (m 2)) t
            else mixBasis1D L (navierUseCos d 2) (n 2) t *
              mixBasis1D L (navierUseCos d 2) (m 2) t)]
        have hstep : ∀ (a b c : ℝ),
            (if n 0 = m 0 then a else 0) * (if n 1 = m 1 then b else 0) *
              (if n 2 = m 2 then c else 0) = if n = m then a * b * c else 0 := by
          intro a b c
          by_cases hnm : n = m
          · subst hnm; simp
          · simp only [hnm, ↓reduceIte]
            have hex : ∃ i : Fin 3, n i ≠ m i := by
              by_contra hall; push Not at hall; exact hnm (funext hall)
            obtain ⟨i, hi⟩ := hex
            match i with
            | 0 => simp [hi]
            | 1 => simp [hi]
            | 2 => simp [hi]
        match j with
        | 0 =>
          simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
            integral_deriv_mixBasis1D_mul hL, integral_mixBasis1D_mul hL]
          rw [hstep]; simp
        | 1 =>
          simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
            integral_deriv_mixBasis1D_mul hL, integral_mixBasis1D_mul hL]
          rw [hstep]; simp
        | 2 =>
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
            integral_deriv_mixBasis1D_mul hL, integral_mixBasis1D_mul hL]
          rw [hstep]; simp
      simp_rw [hj]
      by_cases hnm : n = m
      · subst hnm; simp [mixBasisEig3D]
      · simp [hnm]
    · intro j _
      have hcd_j : ∀ k : Fin 3 → ℕ, Continuous (dirDerivR b3 j (navierMode L d k)) := fun k => by
        unfold dirDerivR
        exact (((mixBasis3D_contDiff L (navierUseCos d) k).continuous_fderiv
          (by simp)).clm_apply continuous_const)
      exact integrableOn_boxSetND_of_continuousR b3 L ((hcd_j n).mul (hcd_j m))
  have hinner_eq : ⟪navierModeH1 hL d n, navierModeH1 hL d m⟫_ℝ =
      ⟪h1ValLp L (navierModeH1 hL d n), h1ValLp L (navierModeH1 hL d m)⟫_ℝ +
      ⟪h1GradLp L (navierModeH1 hL d n), h1GradLp L (navierModeH1 hL d m)⟫_ℝ :=
    navier_h1_inner_eq L (navierModeH1 hL d n) (navierModeH1 hL d m)
  rw [hinner_eq, hval, hgrad]
  split_ifs <;> ring

/-- Orthogonal-series summability helper in a real Hilbert space. -/
private lemma navier_summable_of_orth_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} (v : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (hsq : Summable (fun i => ‖v i‖ ^ 2)) : Summable v := by
  classical
  have hsum_norm_sq : ∀ A : Finset ι, ‖∑ i ∈ A, v i‖ ^ 2 = ∑ i ∈ A, ‖v i‖ ^ 2 := by
    intro A
    induction A using Finset.induction with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.sum_insert ha, norm_add_sq_real, Finset.sum_insert ha, ih]
      have h0 : ⟪v a, ∑ i ∈ A, v i⟫_ℝ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun i hi => horth a i (fun h => ha (h ▸ hi))
      rw [h0, mul_zero, add_zero]
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2 / 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have hsum_nn : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ i ∈ t, ‖v i‖ ^ 2 < ε ^ 2 / 2 := by
    have h := hs t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg hsum_nn] at h
  have hnorm_sq : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by rw [hsum_norm_sq t]; nlinarith
  nlinarith [norm_nonneg (∑ i ∈ t, v i)]

/-- Weak-`H¹` 3D Navier–Lamé spectral Green's operator `navierGreenH1`. -/
noncomputable def navierGreenH1 {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ) (f : R3 → R3) :
    H1Box3Vec L :=
  fun d => ∑' n : Fin 3 → ℕ, navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n

/-- `H¹`-norm convergence of every component of `navierGreenH1 hL lam mu ω f`. -/
theorem hasSum_navierGreenH1 {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f) (d : Fin 3) :
    HasSum (fun n : Fin 3 → ℕ => navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n)
      (navierGreenH1 hL lam mu ω f d) := by
  have : CompleteSpace (H1Box3 L) := (isClosed_H1Box3 L).completeSpace_coe
  have hmu : 0 < mu := hg.2.1
  have hl2m : 0 < lam + 2 * mu := hg.2.2.1
  -- Uniform mode multiplier bound: `(1 + λ_{d,n}) * (navierGreenCoeff f d n)² ≤ C * (‖a‖² or f_d²)`
  have hmult_le : ∀ (c : ℝ) (hgap : IsIntSpectralGap L (ω / Real.sqrt c)), 0 < c →
      ∃ C_m : ℝ, 0 < C_m ∧ ∀ S : ℕ, 2 ≤ S →
        (1 + (Real.pi / L) ^ 2 * (S : ℝ)) /
          (c * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2) ^ 2 ≤ C_m := by
    intro c hgap hc
    set lam0 : ℝ := 2 * (Real.pi / L) ^ 2
    have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
    set C_m : ℝ := 4 / (c ^ 2 * lam0) * (lam0⁻¹ + 1) +
      4 * (L / Real.pi) ^ 4 / c ^ 2 * (1 + 2 * ω ^ 2 / c) + 1
    refine ⟨C_m, by positivity, fun S hS2 => ?_⟩
    set lamS : ℝ := (Real.pi / L) ^ 2 * (S : ℝ)
    have hlam_ge : lam0 ≤ lamS := by
      dsimp only [lam0, lamS]
      have h2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
      nlinarith only [h2, sq_nonneg (Real.pi / L)]
    have hlam_pos : 0 < lamS := lt_of_lt_of_le hlam0_pos hlam_ge
    by_cases hhi : 2 * ω ^ 2 ≤ c * lamS
    · have hdiff : c * lamS / 2 ≤ c * lamS - ω ^ 2 := by linarith only [hhi]
      have hsq : (c * lamS) ^ 2 / 4 ≤ (c * lamS - ω ^ 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hdiff 2
        linarith only [h1, show (c * lamS / 2) ^ 2 = (c * lamS) ^ 2 / 4 by ring]
      have h1 : (1 + lamS) / (c * lamS - ω ^ 2) ^ 2 ≤
          4 / (c ^ 2 * lamS) * (lamS⁻¹ + 1) := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq ?_
        field_simp [hc.ne', hlam_pos.ne']
      have hinv : lamS⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos hlam_ge
      have hdiv : 4 / (c ^ 2 * lamS) ≤ 4 / (c ^ 2 * lam0) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hlam_ge (sq_nonneg c))
      have hprod : (4 / (c ^ 2 * lamS)) * (lamS⁻¹ + 1) ≤ (4 / (c ^ 2 * lam0)) * (lam0⁻¹ + 1) :=
        mul_le_mul hdiv (by linarith only [hinv]) (by positivity) (by positivity)
      have hrest : 0 ≤ 4 * (L / Real.pi) ^ 4 / c ^ 2 * (1 + 2 * ω ^ 2 / c) + 1 := by positivity
      dsimp only [C_m]; linarith only [h1, hprod, hrest]
    · push Not at hhi
      have hgap_c := navier_eig_gap_mul (S := S) hc hgap
      have hsq : (c * ((Real.pi / L) ^ 2 / 2)) ^ 2 ≤ (c * lamS - ω ^ 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hgap_c 2; rwa [sq_abs] at h1
      have hlam_hi : lamS ≤ 2 * ω ^ 2 / c := by
        rw [le_div_iff₀ hc]; linarith only [hhi]
      have h1 : (1 + lamS) / (c * lamS - ω ^ 2) ^ 2 ≤
          (1 + 2 * ω ^ 2 / c) / (c * ((Real.pi / L) ^ 2 / 2)) ^ 2 := by
        calc (1 + lamS) / (c * lamS - ω ^ 2) ^ 2
            ≤ (1 + 2 * ω ^ 2 / c) / (c * lamS - ω ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith only [hlam_hi]) (sq_nonneg _)
          _ ≤ (1 + 2 * ω ^ 2 / c) / (c * ((Real.pi / L) ^ 2 / 2)) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      have heq : (1 + 2 * ω ^ 2 / c) / (c * ((Real.pi / L) ^ 2 / 2)) ^ 2 =
          4 * (L / Real.pi) ^ 4 / c ^ 2 * (1 + 2 * ω ^ 2 / c) := by
        field_simp [hL.ne', Real.pi_ne_zero, hc.ne']; ring
      have hrest : 0 ≤ 4 / (c ^ 2 * lam0) * (lam0⁻¹ + 1) + 1 := by positivity
      dsimp only [C_m]; linarith only [h1, heq, hrest]
  obtain ⟨C_S, hCS_pos, hCS⟩ := hmult_le mu hg.2.2.2.1 hmu
  obtain ⟨C_P, hCP_pos, hCP⟩ := hmult_le (lam + 2 * mu) hg.2.2.2.2 hl2m
  set C_tot : ℝ := C_S + C_P
  -- Construct a summable upper bound for `‖navierGreenCoeff f d n • navierModeH1 d n‖²`
  set fsq : (Fin 3 → ℕ) → ℝ := fun n =>
    if n d = 0 then
      C_tot * mixBasisCoeff L (navierUseCos d) (fun x => f x d) n ^ 2
    else
      let m := Function.update n d (n d - 1)
      C_tot * ∑ j : Fin 3,
        mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)) ^ 2
  have hfsq_sum : Summable fsq := by
    have hface : Summable (fun n : Fin 3 → ℕ =>
        if n d = 0 then C_tot * mixBasisCoeff L (navierUseCos d) (fun x => f x d) n ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> [exact le_rfl; positivity])
        ((navier_mixBasis_hasSum_sq hL d hf).summable.mul_left C_tot)
    have hbulk : Summable (fun n : Fin 3 → ℕ =>
        if n d = 0 then 0 else
          let m := Function.update n d (n d - 1)
          C_tot * ∑ j : Fin 3,
            mixBasisCoeff L (navierUseCos j) (fun x => f x j)
              (Function.update m j (m j + 1)) ^ 2) := by
      let bulkIdx : (Fin 3 → ℕ) → (Fin 3 → ℕ) := fun m => Function.update m d (m d + 1)
      have hbulk_inj : Function.Injective bulkIdx := by
        intro m₁ m₂ hm; ext j; by_cases hjd : j = d
        · subst hjd; have h1 := congrFun hm j; dsimp only [bulkIdx] at h1; simp at h1; omega
        · have h1 := congrFun hm j; dsimp only [bulkIdx] at h1
          rwa [Function.update_of_ne hjd, Function.update_of_ne hjd] at h1
      have hsupp : Function.support (fun n : Fin 3 → ℕ =>
          if n d = 0 then (0 : ℝ) else
            let m := Function.update n d (n d - 1)
            C_tot * ∑ j : Fin 3,
              mixBasisCoeff L (navierUseCos j) (fun x => f x j)
                (Function.update m j (m j + 1)) ^ 2) ⊆ Set.range bulkIdx := by
        intro n hn
        have hne : n d ≠ 0 := fun h0 => hn (by simp [h0])
        refine ⟨Function.update n d (n d - 1), ?_⟩
        ext j; by_cases hjd : j = d
        · subst hjd; dsimp only [bulkIdx]; simp; omega
        · dsimp only [bulkIdx]; simp [hjd]
      have hsupp' : ∀ n, n ∉ Set.range bulkIdx → (if n d = 0 then (0 : ℝ) else
          let m' := Function.update n d (n d - 1)
          C_tot * ∑ j : Fin 3, mixBasisCoeff L (navierUseCos j) (fun x => f x j)
            (Function.update m' j (m' j + 1)) ^ 2) = 0 :=
        fun n hn => by_contra fun h => hn (hsupp h)
      rw [← hbulk_inj.summable_iff hsupp']
      have hcomp_eq : ((fun n : Fin 3 → ℕ =>
          if n d = 0 then (0 : ℝ) else
            let m' := Function.update n d (n d - 1)
            C_tot * ∑ j : Fin 3,
              mixBasisCoeff L (navierUseCos j) (fun x => f x j)
                (Function.update m' j (m' j + 1)) ^ 2) ∘ bulkIdx) =
          fun m => C_tot * ∑ j : Fin 3,
            mixBasisCoeff L (navierUseCos j) (fun x => f x j)
              (Function.update m j (m j + 1)) ^ 2 := funext fun m => by
        dsimp only [Function.comp_apply]
        have hne : bulkIdx m d ≠ 0 := by dsimp only [bulkIdx]; simp
        have hupd : Function.update (bulkIdx m) d (bulkIdx m d - 1) = m := by
          ext j; by_cases hjd : j = d
          · subst hjd; simp [bulkIdx]
          · simp [bulkIdx, hjd]
        simp [hne, hupd]
      change Summable (fun m => _)
      rw [hcomp_eq]
      refine (summable_sum fun j _ => ?_).mul_left C_tot
      have hinj : Function.Injective (fun m : Fin 3 → ℕ => Function.update m j (m j + 1)) := by
        intro m₁ m₂ hm; ext i; by_cases hij : i = j
        · subst hij; have h1 := congrFun hm i; simp at h1; omega
        · have h1 := congrFun hm i
          dsimp only at h1
          rwa [Function.update_of_ne hij, Function.update_of_ne hij] at h1
      exact (navier_mixBasis_hasSum_sq hL j hf).summable.comp_injective hinj
    refine (hface.add hbulk).congr fun n => ?_
    dsimp only [fsq]; split_ifs <;> ring
  have hsum : Summable (fun n : Fin 3 → ℕ =>
      navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n) := by
    refine navier_summable_of_orth_sq _ (fun n m hnm => ?_) ?_
    · rw [inner_smul_left, inner_smul_right, inner_navierModeH1 hL d n m]; simp [hnm]
    · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hfsq_sum
      have hnorm : ‖navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n‖ ^ 2 =
          (1 + mixBasisEig3D L (navierUseCos d) n) * navierGreenCoeff L lam mu ω f d n ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          inner_navierModeH1 hL d n n]
        simp only [↓reduceIte]; ring
      rw [hnorm]
      dsimp only [fsq]
      by_cases h0 : n d = 0
      · simp only [h0, ↓reduceIte]
        unfold navierGreenCoeff
        simp only [h0, ↓reduceDIte]
        rw [div_pow, mixBasisEig3D_navierUseCos_eq]
        have h1 := hCS (navierModeInt d n) (navierModeInt_ge_two d n)
        have h2 : (1 + (Real.pi / L) ^ 2 * (navierModeInt d n : ℝ)) /
            (mu * ((Real.pi / L) ^ 2 * (navierModeInt d n : ℝ)) - ω ^ 2) ^ 2 ≤ C_tot := by
          dsimp only [C_tot]; linarith only [h1, hCP_pos]
        have h3 := mul_le_mul_of_nonneg_right h2
          (sq_nonneg (mixBasisCoeff L (navierUseCos d) (fun x => f x d) n))
        refine h3.trans_eq' ?_; ring
      · simp only [h0, ↓reduceIte]
        set m : Fin 3 → ℕ := Function.update n d (n d - 1)
        set a : R3 := WithLp.toLp 2 (fun j : Fin 3 =>
          mixBasisCoeff L (navierUseCos j) (fun x => f x j) (Function.update m j (m j + 1)))
        have hcoeff : navierGreenCoeff L lam mu ω f d n = navierRes3 L lam mu ω m a d := by
          unfold navierGreenCoeff; simp only [h0, ↓reduceDIte]; rfl
        have heig : mixBasisEig3D L (navierUseCos d) n = dirEig3D L m := by
          unfold mixBasisEig3D navierUseCos dirEig3D
          rw [Fin.sum_univ_three]
          have hnd : (m d : ℝ) + 1 = (n d : ℝ) := by
            dsimp only [m]; rw [Function.update_self]
            have : 1 ≤ n d := Nat.pos_of_ne_zero h0
            exact_mod_cast Nat.sub_add_cancel this
          fin_cases d
          · have h1 : m 1 = n 1 := by simp [m]
            have h2 : m 2 = n 2 := by simp [m]
            have hnd0 : (m 0 : ℝ) + 1 = (n 0 : ℝ) := hnd
            simp [h1, h2, ← hnd0]; ring
          · have h0' : m 0 = n 0 := by simp [m]
            have h2 : m 2 = n 2 := by simp [m]
            have hnd1 : (m 1 : ℝ) + 1 = (n 1 : ℝ) := hnd
            simp [h0', h2, ← hnd1]; ring
          · have h0' : m 0 = n 0 := by simp [m]
            have h1 : m 1 = n 1 := by simp [m]
            have hnd2 : (m 2 : ℝ) + 1 = (n 2 : ℝ) := hnd
            simp [h0', h1, ← hnd2]; ring
        rw [hcoeff, heig]
        have hd_le : navierRes3 L lam mu ω m a d ^ 2 ≤ ‖navierRes3 L lam mu ω m a‖ ^ 2 := by
          have h1 : |navierRes3 L lam mu ω m a d| ≤ ‖navierRes3 L lam mu ω m a‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (navierRes3 L lam mu ω m a) d
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
        have hres := hd_le.trans (navierRes3_norm_sq_le hL m a)
        set S : ℕ := (m 0 + 1) ^ 2 + (m 1 + 1) ^ 2 + (m 2 + 1) ^ 2
        have hS_eq : dirEig3D L m = (Real.pi / L) ^ 2 * (S : ℝ) := by
          unfold dirEig3D; dsimp only [S]; push_cast; ring
        have hS2 : 2 ≤ S := by
          dsimp only [S]
          have ha0 : 1 ≤ (m 0 + 1) ^ 2 := by
            rw [sq]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have ha1 : 1 ≤ (m 1 + 1) ^ 2 := by
            rw [sq]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        have hCS_m := hCS S hS2
        have hCP_m := hCP S hS2
        have hna : ‖a‖ ^ 2 = ∑ j : Fin 3,
            mixBasisCoeff L (navierUseCos j) (fun x => f x j)
              (Function.update m j (m j + 1)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [a, Real.norm_eq_abs, sq_abs]
        have hmul := mul_le_mul_of_nonneg_left hres
          (by have := dirEig3D_pos hL m; linarith only [this] : 0 ≤ 1 + dirEig3D L m)
        rw [hS_eq] at hmul ⊢
        refine hmul.trans ?_
        have hrhs : (1 + (Real.pi / L) ^ 2 * (S : ℝ)) *
            (((mu * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2) ^ 2)⁻¹ * ‖a‖ ^ 2 +
             (((lam + 2 * mu) * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2) ^ 2)⁻¹ * ‖a‖ ^ 2) =
            ((1 + (Real.pi / L) ^ 2 * (S : ℝ)) /
                (mu * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2) ^ 2 +
             (1 + (Real.pi / L) ^ 2 * (S : ℝ)) /
                ((lam + 2 * mu) * ((Real.pi / L) ^ 2 * (S : ℝ)) - ω ^ 2) ^ 2) * ‖a‖ ^ 2 := by
          simp only [div_eq_mul_inv]; ring
        rw [hrhs, hna]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith only [hCS_m, hCP_m])
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hsum.hasSum

/-- `navierGreenH1 hL lam mu ω f ∈ H1Nav0Box3 L hL` for every continuous `f : R3 → R3`. -/
theorem navierGreenH1_mem_H1Nav0 {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f) :
    navierGreenH1 hL lam mu ω f ∈ H1Nav0Box3 L hL := by
  have hcomp : ∀ d : Fin 3,
      (fun j => if j = d then navierGreenH1 hL lam mu ω f d else 0) ∈ H1Nav0Box3 L hL := by
    intro d
    let embD : H1Box3 L →L[ℝ] H1Box3Vec L :=
      ContinuousLinearMap.single ℝ (fun _ : Fin 3 => H1Box3 L) d
    have hhas : HasSum (fun n : Fin 3 → ℕ =>
        navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n)
        (embD (navierGreenH1 hL lam mu ω f d)) := by
      have h1 := (hasSum_navierGreenH1 hL hg hf d).map embD embD.continuous
      refine h1.congr_fun fun n => ?_
      ext j; simp only [embD, ContinuousLinearMap.single_apply, Pi.smul_apply, navierBasisVecH1]
      by_cases hjd : j = d
      · subst hjd; simp [Pi.single_eq_same]
      · simp [hjd]
    have hmem : ∀ s : Finset (Fin 3 → ℕ),
        (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n • navierBasisVecH1 hL d n) ∈
          H1Nav0Box3 L hL := fun s =>
      Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨d, n, rfl⟩))
    have hcl : IsClosed (H1Nav0Box3 L hL : Set (H1Box3Vec L)) :=
      Submodule.isClosed_topologicalClosure _
    have hlim := hcl.mem_of_tendsto hhas (Filter.Eventually.of_forall hmem)
    have heq_d : (fun j => if j = d then navierGreenH1 hL lam mu ω f d else 0) =
        embD (navierGreenH1 hL lam mu ω f d) := by
      ext j; simp only [embD, ContinuousLinearMap.single_apply]
      by_cases hjd : j = d
      · subst hjd; simp [Pi.single_eq_same]
      · simp [hjd]
    rw [heq_d]; exact hlim
  have hsum_eq : navierGreenH1 hL lam mu ω f =
      ∑ d : Fin 3, (fun j => if j = d then navierGreenH1 hL lam mu ω f d else 0) := by
    ext j; simp
  rw [hsum_eq]
  exact Submodule.sum_mem _ fun d _ => hcomp d

/-- Value consistency: `h1ValLp L (navierGreenH1 hL lam mu ω f d)` equals the `L²` function
`fun x => navierGreenC L lam mu ω f x d`! -/
theorem h1ValLp_navierGreenH1_eq {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) {f : R3 → R3} (hf : Continuous f) (d : Fin 3) :
    h1ValLp L (navierGreenH1 hL lam mu ω f d) =
      (memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierGreenC hL hg hf))).toLp (fun x => navierGreenC L lam mu ω f x d) := by
  have h1 := (hasSum_navierGreenH1 hL hg hf d).map (h1ValLp L) (h1ValLp L).continuous
  have h2 : HasSum (fun n : Fin 3 → ℕ =>
      h1ValLp L (navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n))
      ((memLp_two_μBox3_of_continuous L
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
          (continuous_navierGreenC hL hg hf))).toLp (fun x => navierGreenC L lam mu ω f x d)) := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hMsum :=
      (summable_and_tsum_abs_navierGreenCoeff hL hg hf d).1.mul_right (Real.sqrt (2 / L) ^ 3)
    have hV_pos : 0 < Real.sqrt (L ^ 3) := by positivity
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hMsum) (ε / (2 * Real.sqrt (L ^ 3)))
      (by positivity)
    refine ⟨s₀, fun s hs => ?_⟩
    have hpartial_eq : ∑ n ∈ s,
        h1ValLp L (navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n) =
        (memLp_two_μBox3_of_continuous L (sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous)).toLp
          (fun x => ∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) := by
      have hterm : ∀ n : Fin 3 → ℕ,
          h1ValLp L (navierGreenCoeff L lam mu ω f d n • navierModeH1 hL d n) =
          (memLp_two_μBox3_of_continuous L
            (continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous)).toLp
            (fun x => navierGreenCoeff L lam mu ω f d n * navierMode L d n x) := fun n => by
        rw [map_smul]; unfold navierModeH1
        have hcd_m : ContDiff ℝ 1 (navierMode L d n) :=
          (mixBasis3D_contDiff L (navierUseCos d) n).of_le (by simp)
        rw [navier_h1ValLp_embH1 L hL hcd_m]
        ext1
        have hcn : Continuous (navierMode L d n) :=
          (mixBasis3D_contDiff L (navierUseCos d) n).continuous
        have hcnm : Continuous (fun x => navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          continuous_const.mul hcn
        filter_upwards [MeasureTheory.Lp.coeFn_smul (navierGreenCoeff L lam mu ω f d n)
            ((memLp_two_μBox3_of_continuous L hcn).toLp (navierMode L d n)),
          (memLp_two_μBox3_of_continuous L hcn).coeFn_toLp,
          (memLp_two_μBox3_of_continuous L hcnm).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3]
      clear hs
      simp_rw [hterm]
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        ext1
        have hce : Continuous (fun x : R3 =>
            ∑ n ∈ (∅ : Finset (Fin 3 → ℕ)),
              navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          sl_cont_finset_sum ∅ fun n _ =>
            continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous
        filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (μBox3 L),
          (memLp_two_μBox3_of_continuous L hce).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]; simp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, ih]
        ext1
        have hca : Continuous (fun x : R3 =>
            navierGreenCoeff L lam mu ω f d a * navierMode L d a x) :=
          continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) a).continuous
        have hcs' : Continuous (fun x : R3 =>
            ∑ n ∈ s', navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          sl_cont_finset_sum s' fun n _ =>
            continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous
        have hcas : Continuous (fun x : R3 =>
            ∑ n ∈ insert a s', navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
          sl_cont_finset_sum (insert a s') fun n _ =>
            continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous
        filter_upwards [MeasureTheory.Lp.coeFn_add
            ((memLp_two_μBox3_of_continuous L hca).toLp
              (fun x => navierGreenCoeff L lam mu ω f d a * navierMode L d a x))
            ((memLp_two_μBox3_of_continuous L hcs').toLp
              (fun x => ∑ n ∈ s', navierGreenCoeff L lam mu ω f d n * navierMode L d n x)),
          (memLp_two_μBox3_of_continuous L hca).coeFn_toLp,
          (memLp_two_μBox3_of_continuous L hcs').coeFn_toLp,
          (memLp_two_μBox3_of_continuous L hcas).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4, Finset.sum_insert ha]
    rw [dist_eq_norm, hpartial_eq]
    -- Pointwise tail bound on `closedBox3 L`
    have hpt_tail : ∀ x : R3,
        |(∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) -
          navierGreenC L lam mu ω f x d| ≤ ε / (2 * Real.sqrt (L ^ 3)) := fun x => by
      have hsum_x : Summable (fun n : Fin 3 → ℕ =>
          navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n x) (abs_nonneg _))
          hMsum)
      have hsub : (∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) -
          navierGreenC L lam mu ω f x d =
          -(∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            navierGreenCoeff L lam mu ω f d n.1 * navierMode L d n.1 x) := by
        have htot := hsum_x.sum_add_tsum_compl (s := s)
        change (∑ n ∈ s, _) - (∑' n, _) = _
        linarith only [htot]
      rw [hsub, abs_neg]
      have htail_le : |∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            navierGreenCoeff L lam mu ω f d n.1 * navierMode L d n.1 x| ≤
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            |navierGreenCoeff L lam mu ω f d n.1| * Real.sqrt (2 / L) ^ 3 := by
        have hs1 : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
            |navierGreenCoeff L lam mu ω f d n.1| * Real.sqrt (2 / L) ^ 3) :=
          hMsum.subtype _
        have hpt1 : ∀ n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            ‖navierGreenCoeff L lam mu ω f d n.1 * navierMode L d n.1 x‖ ≤
              |navierGreenCoeff L lam mu ω f d n.1| * Real.sqrt (2 / L) ^ 3 := fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_navierMode_le hL d n.1 x) (abs_nonneg _)
        have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt1 hs1
        simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsm).trans
          (Summable.tsum_le_tsum hpt1 hsm hs1)
      refine htail_le.trans ?_
      refine (hMsum.subtype _).tsum_le_of_sum_le (fun t => ?_)
      have hdisj : Disjoint (t.map ⟨Subtype.val, Subtype.val_injective⟩) s₀ := by
        rw [Finset.disjoint_left]
        intro y hy hy0
        rcases Finset.mem_map.mp hy with ⟨⟨z, hz⟩, _, rfl⟩
        exact hz (hs hy0)
      have hlt := hs₀ (t.map ⟨Subtype.val, Subtype.val_injective⟩) hdisj
      rw [Finset.sum_map] at hlt
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hlt
      exact hlt.le
    have hlp_sq : ‖(memLp_two_μBox3_of_continuous L (sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous)).toLp
          (fun x => ∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) -
        (memLp_two_μBox3_of_continuous L
          ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
            (continuous_navierGreenC hL hg hf))).toLp
          (fun x => navierGreenC L lam mu ω f x d)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have hcs_tot : Continuous (fun x : R3 =>
          ∑ n ∈ s, navierGreenCoeff L lam mu ω f d n * navierMode L d n x) :=
        sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous
      have hcg_d : Continuous (fun x : R3 => navierGreenC L lam mu ω f x d) :=
        (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (continuous_navierGreenC hL hg hf)
      rw [← real_inner_self_eq_norm_sq, navier_lp_inner_sub_toLp_self L hcs_tot hcg_d]
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L
          (((sl_cont_finset_sum s fun n _ =>
              continuous_const.mul (mixBasis3D_contDiff L (navierUseCos d) n).continuous).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
              (continuous_navierGreenC hL hg hf))).pow 2))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun _ => (ε / (2 * Real.sqrt (L ^ 3))) ^ 2) continuous_const)
        (measurableSet_boxSetND b3 L) fun x _ => ?_).trans_eq ?_
      · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt_tail x) 2
        rwa [sq_abs] at h1
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity), div_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hL.ne']
    have hlp := (Real.sqrt_le_sqrt hlp_sq).trans_eq (Real.sqrt_sq (by positivity))
    rw [Real.sqrt_sq (norm_nonneg _)] at hlp
    linarith only [hlp, hε]
  exact h1.unique h2

/-! ### Section 4b: Exact Physical Cauchy-Stress Bilinear Form & Zero-Residual Green's Identity -/

/-- Component-wise partial derivative extracted from `h1GradLp L u` as an `L²(Q_L)` element
(via `ContinuousLinearMap.compLp` of `EuclideanSpace.proj j`). -/
noncomputable def h1PartLp (L : ℝ) (j : Fin 3) : H1Box3 L →L[ℝ] Lp ℝ 2 (μBox3 L) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 (μBox3 L)).comp (h1GradLp L)

/-- Symmetric strain tensor component `ε_{ij}(u) = (∂_i u_j + ∂_j u_i) / 2` in `L²(Q_L)`. -/
noncomputable def h1StrainLp (L : ℝ) (u : H1Box3Vec L) (i j : Fin 3) : Lp ℝ 2 (μBox3 L) :=
  (1 / 2 : ℝ) • (h1PartLp L i (u j) + h1PartLp L j (u i))

/-- Divergence `∇ · u = ∑_j ∂_j u_j` in `L²(Q_L)`. -/
noncomputable def h1DivLp (L : ℝ) (u : H1Box3Vec L) : Lp ℝ 2 (μBox3 L) :=
  ∑ j : Fin 3, h1PartLp L j (u j)

/-- **Exact Physical Cauchy-Stress Bilinear Form** on `H1Box3Vec L`:
$$a_{\lambda,\mu}(u, w) = \int_{Q_L} \Bigl(2\mu \sum_{i,j} \varepsilon_{ij}(u)\varepsilon_{ij}(w)
  + \lambda (\nabla \cdot u)(\nabla \cdot w)\Bigr)\, dx.$$ -/
noncomputable def navierCauchyBilinH1 (L lam mu : ℝ) (u w : H1Box3Vec L) : ℝ :=
  2 * mu * (∑ i : Fin 3, ∑ j : Fin 3, ⟪h1StrainLp L u i j, h1StrainLp L w i j⟫_ℝ) +
  lam * ⟪h1DivLp L u, h1DivLp L w⟫_ℝ

/-- `L²(Q_L; ℝ³)` inner product of two `H1Box3Vec L` elements. -/
noncomputable def navierL2InnerH1 (L : ℝ) (u w : H1Box3Vec L) : ℝ :=
  ∑ d : Fin 3, ⟪h1ValLp L (u d), h1ValLp L (w d)⟫_ℝ

/-- Classical 3D isotropic Navier–Lamé operator `(-μ Δ - (λ + μ) ∇(∇·) - ω²) w` for `C²` `w`. -/
noncomputable def navierLameOp (lam mu ω : ℝ) (w : R3 → R3) (x : R3) : R3 :=
  WithLp.toLp 2 (fun d : Fin 3 =>
    -mu * (∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => w y d)) x) -
    (lam + mu) * (∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => w y j)) x) -
    ω ^ 2 * w x d)

/-- Pointwise physical normal Cauchy stress `σ_{dd}(w)(x) = 2μ ∂_d w_d(x) + λ (∇·w)(x)` on faces
normal to axis `d`. -/
noncomputable def navierNormalStress (lam mu : ℝ) (w : R3 → R3) (d : Fin 3) (x : R3) : ℝ :=
  2 * mu * dirDerivR b3 d (fun y => w y d) x +
  lam * ∑ j : Fin 3, dirDerivR b3 j (fun y => w y j) x

/-- **Exact Physical Normal-Traction Boundary Pairing** `∫_{∂Q_L} σ_{νν}(w) v_ν dS` over all 6
faces of `∂Q_L` (parameterized canonically via `boxPoint b3 d (±L/2) y` over `y ∈ boxCube 2 L`)
for continuous `v : R3 → R3` and `C¹` `w : R3 → R3`. -/
noncomputable def navierNormalTractionPairing (L lam mu : ℝ) (w v : R3 → R3) : ℝ :=
  ∑ d : Fin 3,
    ∫ y in boxCube 2 L,
      (navierNormalStress lam mu w d (boxPoint b3 d (L / 2) y) * v (boxPoint b3 d (L / 2) y) d -
       navierNormalStress lam mu w d (boxPoint b3 d (-L / 2) y) * v (boxPoint b3 d (-L / 2) y) d)

end NonlinearNavierLameElasticity3D
end MathlibExt.Analysis.Scattering
