/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticityForward3D

/-!
# Track J Rung 1 (Part 3): 3D Nonlinear Isotropic Navier–Lamé Increasing Stability,
# Single-Log Evanescent Stability, Hybrid Stability, Zero-`C¹` Simultaneous Uniqueness
# & Concrete Poisson-Solid Witness

This module proves all **5 Headline Theorems** for the 3D strongly elliptic isotropic
Navier–Lamé elasticity system (`μ > 0`, `λ + 2μ > 0`, arbitrary Poisson ratio `ν ∈ (-1, 1/2)`
including auxetic media) with polynomial cubic-and-higher nonlinearity
`(-μ Δ - (λ + μ) ∇(∇·) - ω²) u + ∑_{j=1}^N q_j(x) ‖u(x)‖^{2j} u(x) = 0` on `Q_L`, measured via
the exact physical weak-`H¹` Navier-slip Cauchy boundary map `weakNavierCauchyMap`:

1. **`nonlinear_navier_lame_propagating_increasing_stability_3D`** (zero-`C¹`):
   High-frequency increasing stability
   `|∫ (q_m - p_m) φ| ≤ (C₁ (1 + ω)^4 δ^{1/(2m+3)} + C₂ ω⁻¹) ‖φ‖_{H¹}`.
2. **`nonlinear_navier_lame_evanescent_log_stability_3D`** (zero-`C¹`):
   All-frequency single-logarithmic stability
   `|∫ (q_m - p_m) φ| ≤ (C (1 + ω)^2 / log(1/δ)) ‖φ‖_{H¹}` for ALL `ω > 0`!
3. **`nonlinear_navier_lame_hybrid_increasing_stability_3D`** (zero-`C¹`):
   Uniform low-to-high frequency hybrid stability
   `|∫ (q_m - p_m) φ| ≤ (C₁ (1 + ω)^4 δ^{1/(2m+3)} + C₃ / (ω + log(1/δ))) ‖φ‖_{H¹}`.
4. **`nonlinear_navier_lame_simultaneous_uniqueness_3D`** (zero-`C¹`):
   Unconditional simultaneous inductive uniqueness `q_j = p_j` on `closedBox3 L` for ALL
   `j ∈ Finset.Icc 1 N` from equal weak-`H¹` Navier-slip Cauchy maps!
5. **`concrete_poisson_solid_nonlinear_navier_lame_witness_3D`**:
   Concrete non-vacuous **Poisson-solid** (`λ = μ = 1`, `c_P = √3`, `c_S = 1`,
   `ω_M = poissonSolidFreq L 1 M`)
   witness (`q_1 = 1` vs `p_1 = 0`) with realizable weak-`H¹` solution, weak-`H¹` PDE + uniqueness,
   and strictly separated weak-`H¹` Navier-slip Cauchy maps!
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

/-! ### Section 6: Exact Discrete Pythagorean-Cosine Averaging Identity -/

/-- **Exact Discrete Cosine Power Average:** for every `m : ℕ` and every `θ : ℝ`,
$$\frac{1}{m + 1} \sum_{\ell=0}^m \cos^{2m}\!\left(\theta - \frac{\pi \ell}{m + 1}\right)
  = \frac{1}{4^m} \binom{2m}{m}.$$ -/
theorem avg_cos_pow_two_mul_eq_centralBinom (m : ℕ) (θ : ℝ) :
    (1 / ((m : ℝ) + 1)) *
      ∑ ℓ : Fin (m + 1), Real.cos (θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) ^ (2 * m) =
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  -- Work in `ℂ` using `cos φ = (e^{iφ} + e^{-iφ}) / 2` and `geom_sum_eq`:
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  suffices hC : ∑ ℓ ∈ Finset.range (m + 1),
      ((Real.cos (θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) : ℂ)) ^ (2 * m) =
      ((m : ℂ) + 1) * ((Nat.choose (2 * m) m : ℂ) / (4 : ℂ) ^ m) by
    have hfin : (∑ ℓ : Fin (m + 1),
        Real.cos (θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) ^ (2 * m) : ℝ) =
        ((m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
      have hcast : ((∑ ℓ : Fin (m + 1),
          Real.cos (θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) ^ (2 * m) : ℝ) : ℂ) =
          ((((m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) : ℝ) : ℂ) := by
        rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ =>
          Real.cos (θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) ^ (2 * m))]
        simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_add,
          Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
        exact hC
      exact Complex.ofReal_injective hcast
    rw [hfin]
    have hm1_r : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1_r]
  -- Expand `cos(φ)^{2m}` via binomial theorem:
  have hcos_exp : ∀ φ : ℝ,
      ((Real.cos φ : ℂ)) ^ (2 * m) =
        (1 / (4 : ℂ) ^ m) * ∑ k ∈ Finset.range (2 * m + 1),
          (Nat.choose (2 * m) k : ℂ) *
            Complex.exp (Complex.I * (2 * ((k : ℂ) - (m : ℂ)) * (φ : ℂ))) := fun φ => by
    have hc : (Real.cos φ : ℂ) =
        (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    rw [hc, div_pow, add_pow, div_eq_mul_inv]
    have h4 : (2 : ℂ) ^ (2 * m) = (4 : ℂ) ^ m := by
      rw [pow_mul]; norm_num
    rw [h4, mul_comm, one_div]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm]
    congr 1; congr 1
    have hcast_sub : ((2 * m - k : ℕ) : ℂ) = 2 * (m : ℂ) - (k : ℂ) := by
      rw [Nat.cast_sub hk_le]; push_cast; ring
    rw [hcast_sub]; ring
  simp_rw [hcos_exp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  -- Evaluate the inner geometric sum over `ℓ ∈ range (m + 1)` for each `k ∈ range (2 * m + 1)`:
  have hinner : ∀ k ∈ Finset.range (2 * m + 1),
      ∑ ℓ ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) k : ℂ) *
          Complex.exp (Complex.I * (2 * ((k : ℂ) - (m : ℂ)) *
            ((θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ))) =
      if k = m then ((m : ℂ) + 1) * (Nat.choose (2 * m) m : ℂ) else 0 := fun k hk => by
    have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum]
    let z : ℂ := Complex.exp
      (-(2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - (m : ℂ)) / ((m : ℂ) + 1)))
    have hfactor : ∀ ℓ : ℕ,
        Complex.exp (Complex.I * (2 * ((k : ℂ) - (m : ℂ)) *
          ((θ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (2 * ((k : ℂ) - (m : ℂ)) * (θ : ℂ))) * z ^ ℓ := fun ℓ => by
      dsimp only [z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    by_cases hkm : k = m
    · subst hkm
      have hz1 : z = 1 := by simp [z]
      simp [hz1, mul_comm]
    · simp only [hkm, ↓reduceIte]
      have hz_ne1 : z ≠ 1 := by
        intro hz1
        rw [Complex.exp_eq_one_iff] at hz1
        obtain ⟨q, hq⟩ := hz1
        have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hrat : -(((k : ℂ) - (m : ℂ)) / ((m : ℂ) + 1)) = (q : ℂ) := by
          have h1 : -(2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - (m : ℂ)) / ((m : ℂ) + 1)) =
              (2 * (Real.pi : ℂ) * Complex.I) * (-(((k : ℂ) - (m : ℂ)) / ((m : ℂ) + 1))) := by ring
          have h2 : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by ring
          rw [h1, h2] at hq
          exact mul_left_cancel₀ hpiI hq
        have hint : -((k : ℤ) - (m : ℤ)) = q * ((m : ℤ) + 1) := by
          have hmul : -((k : ℂ) - (m : ℂ)) = (q : ℂ) * ((m : ℂ) + 1) := by
            have := congrArg (· * ((m : ℂ) + 1)) hrat
            rw [neg_mul, div_mul_cancel₀ _ hm1_ne] at this
            exact this
          exact_mod_cast hmul
        -- `0 < |(k : ℤ) - m| ≤ m < m + 1`, contradicting divisibility by `m + 1`!
        have hq_ne0 : q ≠ 0 := by
          intro hq0; subst hq0; simp at hint; omega
        have habs_q : 1 ≤ |q| := Int.one_le_abs hq_ne0
        have hm1_pos : (0 : ℤ) < (m : ℤ) + 1 := by omega
        have habs_lhs : |q * ((m : ℤ) + 1)| = |q| * ((m : ℤ) + 1) := by
          rw [abs_mul, abs_of_pos hm1_pos]
        have hle_m : |(-((k : ℤ) - (m : ℤ)))| ≤ (m : ℤ) := by
          rw [abs_neg, abs_le]; constructor <;> omega
        rw [hint, habs_lhs] at hle_m
        nlinarith
      have hz_pow : z ^ (m + 1) = 1 := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        have hexp : ((m + 1 : ℕ) : ℂ) *
            (-(2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) - (m : ℂ)) / ((m : ℂ) + 1))) =
            ((-((k : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [hm1_ne]
        rw [hexp, Complex.exp_eq_one_iff]
        exact ⟨-((k : ℤ) - (m : ℤ)), rfl⟩
      rw [geom_sum_eq hz_ne1, hz_pow, sub_self, zero_div, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (by omega : m < 2 * m + 1), ↓reduceIte]
  ring

/-! ### Section 7: Exact 2-Scale Odd-Difference + `(m+1)`-Angle Orthogonal-Wave Extraction -/

/-- Explicit polynomial-in-`(1 + ω)` extraction constant for `m`-th order nonlinearity recovery. -/
noncomputable def navierExtractConst (L lam mu M_q : ℝ) (N m : ℕ) (ω : ℝ) : ℝ :=
  4 ^ m * (2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
    ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (navierGreenBoundConst L lam mu ω + 1) * L ^ 3 +
    2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 +
    4 * M_q * L ^ 3 / navierPolyRadius L lam mu M_q N ω)

lemma navierExtractConst_pos {L lam mu M_q ω : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q) (N m : ℕ) (hω : 0 ≤ ω) :
    0 < navierExtractConst L lam mu M_q N m ω := by
  unfold navierExtractConst
  have hG := navierGreenBoundConst_nonneg hL hmu hl2m hω
  have hR := navierPolyRadius_pos hL hmu hl2m hMq N hω
  positivity

/-- Uniform quadratic `(1 + ω)^2` upper bound on `navierExtractConst L lam mu M_q N m ω`! -/
lemma exists_navierExtractConst_poly {L lam mu M_q : ℝ} (hL : 0 < L) (hmu : 0 < mu)
    (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q) (N m : ℕ) :
    ∃ C_ext : ℝ, 0 < C_ext ∧ ∀ ω : ℝ, 0 ≤ ω →
      navierExtractConst L lam mu M_q N m ω ≤ C_ext * (1 + ω) ^ 2 := by
  obtain ⟨C_G, hCG_pos, hCG⟩ := exists_navierGreenBoundConst_poly hL hmu hl2m
  obtain ⟨c_R, hcR_pos, hcR⟩ := exists_navierPolyRadius_poly_lower hL hmu hl2m hMq N
  set C_ext : ℝ := 4 ^ m * (2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
    ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 1) * L ^ 3 +
    2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / c_R)
  refine ⟨C_ext, by positivity, fun ω hω => ?_⟩
  have h1ω : 1 ≤ 1 + ω := by linarith
  have h1ω2 : 1 ≤ (1 + ω) ^ 2 := by nlinarith
  have h1ω_le2 : 1 + ω ≤ (1 + ω) ^ 2 := by nlinarith
  have hG1 : navierGreenBoundConst L lam mu ω + 1 ≤ (C_G + 1) * (1 + ω) ^ 2 := by
    have := hCG ω hω; nlinarith
  have hR_inv : 1 / navierPolyRadius L lam mu M_q N ω ≤ (1 / c_R) * (1 + ω) ^ 2 := by
    have hR_pos := navierPolyRadius_pos hL hmu hl2m hMq N hω
    have h1 := hcR ω hω
    have h2 : 1 / navierPolyRadius L lam mu M_q N ω ≤ (1 + ω) / c_R := by
      rw [div_le_div_iff₀ hR_pos hcR_pos]
      have h3 := (div_le_iff₀ (by linarith : 0 < 1 + ω)).mp h1
      linarith
    calc 1 / navierPolyRadius L lam mu M_q N ω ≤ (1 + ω) / c_R := h2
      _ = (1 / c_R) * (1 + ω) := by ring
      _ ≤ (1 / c_R) * (1 + ω) ^ 2 := mul_le_mul_of_nonneg_left h1ω_le2 (by positivity)
  unfold navierExtractConst
  dsimp only [C_ext]
  have hterm1 : (2 : ℝ) ≤ 2 * (1 + ω) ^ 2 := by nlinarith
  have hterm2 : 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
      ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (navierGreenBoundConst L lam mu ω + 1) * L ^ 3 ≤
      4 ^ (m + 3) * 2 ^ (2 * m + 4) *
      ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 1) * L ^ 3 * (1 + ω) ^ 2 := by
    have hcoeff : 0 ≤ 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
        ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * L ^ 3 := by positivity
    calc _ = (4 ^ (m + 3) * 2 ^ (2 * m + 4) *
          ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * L ^ 3) *
          (navierGreenBoundConst L lam mu ω + 1) := by ring
      _ ≤ (4 ^ (m + 3) * 2 ^ (2 * m + 4) *
          ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * L ^ 3) *
          ((C_G + 1) * (1 + ω) ^ 2) := mul_le_mul_of_nonneg_left hG1 hcoeff
      _ = _ := by ring
  have hterm3 : 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 ≤
      2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * (1 + ω) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1ω2
  have hterm4 : 4 * M_q * L ^ 3 / navierPolyRadius L lam mu M_q N ω ≤
      (4 * M_q * L ^ 3 / c_R) * (1 + ω) ^ 2 := by
    calc 4 * M_q * L ^ 3 / navierPolyRadius L lam mu M_q N ω
        = (4 * M_q * L ^ 3) * (1 / navierPolyRadius L lam mu M_q N ω) := by ring
      _ ≤ (4 * M_q * L ^ 3) * ((1 / c_R) * (1 + ω) ^ 2) :=
          mul_le_mul_of_nonneg_left hR_inv (by positivity)
      _ = (4 * M_q * L ^ 3 / c_R) * (1 + ω) ^ 2 := by ring
  have hsum : 2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
        ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
          (navierGreenBoundConst L lam mu ω + 1) * L ^ 3 +
        2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / navierPolyRadius L lam mu M_q N ω ≤
      (2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
        ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 1) * L ^ 3 +
        2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / c_R) * (1 + ω) ^ 2 := by
    linarith
  calc 4 ^ m * _ ≤ 4 ^ m * ((2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
        ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 1) * L ^ 3 +
        2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / c_R) * (1 + ω) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Linearity of `navierLameOp` on `C²` solutions: any linear combination of `C²` solutions to
`navierLameOp lam mu ω u = 0` at `x` again satisfies `navierLameOp lam mu ω = 0` at `x`. -/
lemma navierLameOp_linear_comb_zero {lam mu ω a b : ℝ} {u v : R3 → R3}
    (hu2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun y => u y d))
    (hv2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun y => v y d))
    {x : R3} (hu0 : navierLameOp lam mu ω u x = 0) (hv0 : navierLameOp lam mu ω v x = 0) :
    navierLameOp lam mu ω (fun y => a • u y + b • v y) x = 0 := by
  have hd1 : ∀ j d : Fin 3, dirDerivR b3 j (fun y => (a • u y + b • v y) d) =
      fun y => a * dirDerivR b3 j (fun z => u z d) y + b * dirDerivR b3 j (fun z => v z d) y := by
    intro j d; ext y
    change fderiv ℝ (fun z => a * u z d + b * v z d) y (b3 j) = _
    have hdu := (hu2 d).differentiable (by norm_num) y
    have hdv := (hv2 d).differentiable (by norm_num) y
    rw [fderiv_fun_add (hdu.const_mul a) (hdv.const_mul b),
      fderiv_const_mul hdu, fderiv_const_mul hdv]
    simp only [add_apply, smul_apply, smul_eq_mul, dirDerivR]
  have hd2 : ∀ k j d : Fin 3,
      dirDerivR b3 k (dirDerivR b3 j (fun y => (a • u y + b • v y) d)) x =
        a * dirDerivR b3 k (dirDerivR b3 j (fun y => u y d)) x +
        b * dirDerivR b3 k (dirDerivR b3 j (fun y => v y d)) x := by
    intro k j d
    rw [hd1 j d]
    have hdu1 : DifferentiableAt ℝ (dirDerivR b3 j (fun z => u z d)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
        ((hu2 d).fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num) x
    have hdv1 : DifferentiableAt ℝ (dirDerivR b3 j (fun z => v z d)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
        ((hv2 d).fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num) x
    change fderiv ℝ (fun y => a * dirDerivR b3 j (fun z => u z d) y +
      b * dirDerivR b3 j (fun z => v z d) y) x (b3 k) = _
    rw [fderiv_fun_add (hdu1.const_mul a) (hdv1.const_mul b),
      fderiv_const_mul hdu1, fderiv_const_mul hdv1]
    simp only [add_apply, smul_apply, smul_eq_mul, dirDerivR]
  ext d
  have hu_d : navierLameOp lam mu ω u x d = 0 := by rw [hu0]; rfl
  have hv_d : navierLameOp lam mu ω v x d = 0 := by rw [hv0]; rfl
  simp only [navierLameOp, PiLp.toLp_apply, PiLp.zero_apply] at hu_d hv_d ⊢
  simp_rw [hd2, Finset.sum_add_distrib, ← Finset.mul_sum]
  change -mu * (a * ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => u y d)) x +
        b * ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => v y d)) x) -
      (lam + mu) * (a * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => u y j)) x +
        b * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => v y j)) x) -
      ω ^ 2 * (a * u x d + b * v x d) = 0
  rw [show -mu * (a * ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => u y d)) x +
          b * ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => v y d)) x) -
        (lam + mu) * (a * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => u y j)) x +
          b * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => v y j)) x) -
        ω ^ 2 * (a * u x d + b * v x d) =
      a * (-mu * ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => u y d)) x -
        (lam + mu) * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => u y j)) x -
        ω ^ 2 * u x d) +
      b * (-mu * ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => v y d)) x -
        (lam + mu) * ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => v y j)) x -
        ω ^ 2 * v x d) by ring, hu_d, hv_d]
  ring

/-- Per-angle odd-difference integral bound for `g_ℓ^± = ε • v_ℓ ± (t * ε) • u₁`. -/
private lemma navier_extract_diff_ell
    {L lam mu ω M_q δ U₁ W : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hU₁ : 0 ≤ U₁) (_hW : 0 ≤ W)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    {u₁ w : R3 → R3}
    (hu₁2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₁ x d))
    (hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0)
    (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0)
    (hu₁_b : ∀ x ∈ closedBox3 L, ‖u₁ x‖ ≤ U₁)
    (hw_b : ∀ x ∈ closedBox3 L, ‖w x‖ ≤ W)
    {v : Fin (m + 1) → R3 → R3}
    (hv2 : ∀ ℓ : Fin (m + 1), ∀ d : Fin 3, ContDiff ℝ 2 (fun x => v ℓ x d))
    (hv_sol : ∀ ℓ : Fin (m + 1), ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (v ℓ) x = 0)
    (hv_orth_u : ∀ ℓ x, ⟪v ℓ x, u₁ x⟫_ℝ = 0)
    (hv_orth_w : ∀ ℓ x, ⟪v ℓ x, w x⟫_ℝ = 0)
    (hv_b : ∀ ℓ x, ‖v ℓ x‖ ≤ 1)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ navierPolyRadius L lam mu M_q N ω / 2)
    (ℓ : Fin (m + 1)) :
    let t : ℝ := ε / (U₁ + 1)
    let K_rem : ℝ := 4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
      (navierGreenBoundConst L lam mu ω + 1)
    |∫ x in boxSetND b3 L,
      (q m x - p m x) * (2 * t * ε ^ (2 * m + 1) *
        (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m * ⟪u₁ x, w x⟫_ℝ)| ≤
    2 * δ + 2 * K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) := by
  intro t K_rem
  set R : ℝ := navierPolyRadius L lam mu M_q N ω
  have h2R_le1 : 2 * R ≤ 1 := two_mul_navierPolyRadius_le_one L lam mu M_q N ω
  have hu₁_c : Continuous u₁ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hu₁2 d).continuous
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have hv_c : ∀ ℓ', Continuous (v ℓ') := fun ℓ' =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
      continuous_pi fun d => (hv2 ℓ' d).continuous
  have hG_nn : 0 ≤ navierGreenBoundConst L lam mu ω :=
    navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
  have hKrem_nn : 0 ≤ K_rem := by positivity
  have ht_pos : 0 < t := by positivity
  have htU_le : t * U₁ ≤ 1 := by
    have h1 : U₁ / (U₁ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hε1 : ε ≤ 1 := by linarith
    calc t * U₁ = ε * (U₁ / (U₁ + 1)) := by dsimp only [t]; ring
      _ ≤ 1 * 1 := mul_le_mul hε1 h1 (by positivity) (by norm_num)
      _ = 1 := by ring
  have h2ε_rad : 2 * ε ≤ R := by linarith
  let gp : R3 → R3 := fun x => ε • v ℓ x + (t * ε) • u₁ x
  let gm : R3 → R3 := fun x => ε • v ℓ x - (t * ε) • u₁ x
  have hgp2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => gp x d) := fun d =>
    (contDiff_const.mul (hv2 ℓ d)).add (contDiff_const.mul (hu₁2 d))
  have hgm2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => gm x d) := fun d =>
    (contDiff_const.mul (hv2 ℓ d)).sub (contDiff_const.mul (hu₁2 d))
  have hgp_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω gp x = 0 := fun x hx =>
    navierLameOp_linear_comb_zero (hv2 ℓ) hu₁2 (hv_sol ℓ x hx) (hu₁_sol x hx)
  have hgm_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω gm x = 0 := fun x hx => by
    have hrew : gm = fun y => ε • v ℓ y + (-(t * ε)) • u₁ y := funext fun y => by
      dsimp only [gm]; rw [neg_smul, sub_eq_add_neg]
    rw [hrew]
    exact navierLameOp_linear_comb_zero (hv2 ℓ) hu₁2 (hv_sol ℓ x hx) (hu₁_sol x hx)
  have hgp_c : Continuous gp := ((hv_c ℓ).const_smul ε).add (hu₁_c.const_smul (t * ε))
  have hgm_c : Continuous gm := ((hv_c ℓ).const_smul ε).sub (hu₁_c.const_smul (t * ε))
  have hgp_norm : ‖restrictBox3Vec L gp hgp_c‖ ≤ 2 * ε := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change ‖ε • v ℓ x.1 + (t * ε) • u₁ x.1‖ ≤ 2 * ε
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hε_pos, abs_of_pos (by positivity)]
    have h1 : ε * ‖v ℓ x.1‖ ≤ ε := by
      have := mul_le_mul_of_nonneg_left (hv_b ℓ x.1) hε_pos.le; linarith
    have h2 : t * ε * ‖u₁ x.1‖ ≤ ε := by
      have := mul_le_mul_of_nonneg_left (hu₁_b x.1 x.2) (by positivity : 0 ≤ t * ε)
      have h3 : t * ε * U₁ = (t * U₁) * ε := by ring
      nlinarith
    linarith
  have hgm_norm : ‖restrictBox3Vec L gm hgm_c‖ ≤ 2 * ε := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change ‖ε • v ℓ x.1 - (t * ε) • u₁ x.1‖ ≤ 2 * ε
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hε_pos, abs_of_pos (by positivity)]
    have h1 : ε * ‖v ℓ x.1‖ ≤ ε := by
      have := mul_le_mul_of_nonneg_left (hv_b ℓ x.1) hε_pos.le; linarith
    have h2 : t * ε * ‖u₁ x.1‖ ≤ ε := by
      have := mul_le_mul_of_nonneg_left (hu₁_b x.1 x.2) (by positivity : 0 ≤ t * ε)
      have h3 : t * ε * U₁ = (t * U₁) * ε := by ring
      nlinarith
    linarith
  have hgp_sm : ‖restrictBox3Vec L gp hgp_c‖ ≤ R := hgp_norm.trans h2ε_rad
  have hgm_sm : ‖restrictBox3Vec L gm hgm_c‖ ≤ R := hgm_norm.trans h2ε_rad
  -- Apply `weakNavierCauchyMap_sub_eq` + `norm_navierPolyNonlin_sub_main_le` to `gp`, `gm`:
  have hmain_bd : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hg_n : ‖restrictBox3Vec L g hg_c‖ ≤ 2 * ε),
      |∫ x in boxSetND b3 L, (q m x - p m x) * (‖g x‖ ^ (2 * m) * ⟪g x, w x⟫_ℝ)| ≤
        δ + K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) := by
    intro g hg2 hg_c hg_sol hg_n
    have hsm : ‖restrictBox3Vec L g hg_c‖ ≤ R := hg_n.trans h2ε_rad
    have hal := weakNavierCauchyMap_sub_eq hL hg hMq hq_c hq_b hp_c hp_b g
      (fun d => (hg2 d).of_le (by norm_num)) hg_c hsm hw2 hw_sol
    have hda := hdata g hg2 hg_c hg_sol hsm
    rw [hal] at hda
    have hrem_pt := norm_navierPolyNonlin_sub_main_le hL hg hMq hm hq_c hq_b hp_c hp_b hmatch
      g hg_c hg_n h2ε_rad
    have hint_diff : IntegrableOn (fun x =>
        ⟪(navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
          navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x) -
          (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x), w x⟫_ℝ) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((((continuous_navierPolyNonlin hq_c
              (continuous_weakNavierPolySolC _ _ _ _ _ _ _ _)).sub
            (continuous_navierPolyNonlin hp_c
              (continuous_weakNavierPolySolC _ _ _ _ _ _ _ _))).sub
          (((hq_c m hm).sub (hp_c m hm)).smul ((hg_c.norm.pow (2 * m)).smul hg_c))).inner hw_c)
    have hrem_int :
        |∫ x in boxSetND b3 L,
          ⟪(navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
            navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x) -
            (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x), w x⟫_ℝ| ≤
        K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
      refine (MeasureTheory.setIntegral_mono_on hint_diff.abs
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun _ => K_rem * (2 * ε) ^ (2 * m + 3) * W) continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
        calc |⟪_, w x⟫_ℝ| ≤ ‖_‖ * ‖w x‖ := abs_real_inner_le_norm _ _
          _ ≤ (K_rem * (2 * ε) ^ (2 * m + 3)) * W :=
              mul_le_mul (hrem_pt x hxcb) (hw_b x hxcb) (norm_nonneg _) (by positivity)
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]; ring
    have hmain_eq : (∫ x in boxSetND b3 L,
        (q m x - p m x) * (‖g x‖ ^ (2 * m) * ⟪g x, w x⟫_ℝ)) =
        (∫ x in boxSetND b3 L,
          ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
            navierPolyNonlin N p
              (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x, w x⟫_ℝ) -
        (∫ x in boxSetND b3 L,
          ⟪(navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
            navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x) -
            (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x), w x⟫_ℝ) := by
      rw [← MeasureTheory.integral_sub
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x =>
            ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
              navierPolyNonlin N p
                (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x, w x⟫_ℝ)
          (((continuous_navierPolyNonlin hq_c
              (continuous_weakNavierPolySolC _ _ _ _ _ _ _ _)).sub
            (continuous_navierPolyNonlin hp_c
              (continuous_weakNavierPolySolC _ _ _ _ _ _ _ _))).inner hw_c))
        hint_diff]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [← inner_sub_left, sub_sub_cancel, real_inner_smul_left, real_inner_smul_left]
    rw [hmain_eq]
    have htri := abs_sub
      (∫ x in boxSetND b3 L,
        ⟪navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
          navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x, w x⟫_ℝ)
      (∫ x in boxSetND b3 L,
        ⟪(navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsm) x -
          navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsm) x) -
          (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x), w x⟫_ℝ)
    linarith
  -- Compute the exact algebraic odd difference `(gp) - (gm)` using `v_ℓ ⊥ u₁` and `v_ℓ ⊥ w`!
  have hodd_pt : ∀ x : R3,
      (q m x - p m x) * (‖gp x‖ ^ (2 * m) * ⟪gp x, w x⟫_ℝ) -
      (q m x - p m x) * (‖gm x‖ ^ (2 * m) * ⟪gm x, w x⟫_ℝ) =
      (q m x - p m x) * (2 * t * ε ^ (2 * m + 1) *
        (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m * ⟪u₁ x, w x⟫_ℝ) := fun x => by
    have hgp_sq : ‖gp x‖ ^ 2 = ε ^ 2 * (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) := by
      dsimp only [gp]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hε_pos, abs_of_pos (by positivity),
        real_inner_smul_left, real_inner_smul_right, hv_orth_u ℓ x]
      ring
    have hgm_sq : ‖gm x‖ ^ 2 = ε ^ 2 * (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) := by
      dsimp only [gm]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hε_pos, abs_of_pos (by positivity),
        real_inner_smul_left, real_inner_smul_right, hv_orth_u ℓ x]
      ring
    have hgp_pow : ‖gp x‖ ^ (2 * m) =
        ε ^ (2 * m) * (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m := by
      rw [pow_mul, hgp_sq, mul_pow, ← pow_mul]
    have hgm_pow : ‖gm x‖ ^ (2 * m) =
        ε ^ (2 * m) * (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m := by
      rw [pow_mul, hgm_sq, mul_pow, ← pow_mul]
    have hgp_w : ⟪gp x, w x⟫_ℝ = (t * ε) * ⟪u₁ x, w x⟫_ℝ := by
      dsimp only [gp]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_orth_w ℓ x]; ring
    have hgm_w : ⟪gm x, w x⟫_ℝ = -(t * ε) * ⟪u₁ x, w x⟫_ℝ := by
      dsimp only [gm]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv_orth_w ℓ x]; ring
    rw [hgp_pow, hgm_pow, hgp_w, hgm_w, pow_succ]; ring
  have hodd_int :
      (∫ x in boxSetND b3 L,
        (q m x - p m x) * (2 * t * ε ^ (2 * m + 1) *
          (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m * ⟪u₁ x, w x⟫_ℝ)) =
      (∫ x in boxSetND b3 L, (q m x - p m x) * (‖gp x‖ ^ (2 * m) * ⟪gp x, w x⟫_ℝ)) -
      (∫ x in boxSetND b3 L, (q m x - p m x) * (‖gm x‖ ^ (2 * m) * ⟪gm x, w x⟫_ℝ)) := by
    rw [← MeasureTheory.integral_sub
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q m x - p m x) * (‖gp x‖ ^ (2 * m) * ⟪gp x, w x⟫_ℝ))
        (((hq_c m hm).sub (hp_c m hm)).mul ((hgp_c.norm.pow (2 * m)).mul (hgp_c.inner hw_c))))
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q m x - p m x) * (‖gm x‖ ^ (2 * m) * ⟪gm x, w x⟫_ℝ))
        (((hq_c m hm).sub (hp_c m hm)).mul
          ((hgm_c.norm.pow (2 * m)).mul (hgm_c.inner hw_c))))]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
      (hodd_pt x).symm
  rw [hodd_int]
  have h1 := hmain_bd gp hgp2 hgp_c hgp_sol hgp_norm
  have h2 := hmain_bd gm hgm2 hgm_c hgm_sol hgm_norm
  have htri := abs_sub
    (∫ x in boxSetND b3 L, (q m x - p m x) * (‖gp x‖ ^ (2 * m) * ⟪gp x, w x⟫_ℝ))
    (∫ x in boxSetND b3 L, (q m x - p m x) * (‖gm x‖ ^ (2 * m) * ⟪gm x, w x⟫_ℝ))
  linarith


/-- Parameterized `ε`-scale bound extracting `∫ (q_m - p_m) ⟨u₁, w⟩` via `(m+1)`-angle averaging. -/
private lemma navier_extract_eps_bound
    {L lam mu ω M_q δ U₁ W : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (_hδ : 0 ≤ δ) (hU₁ : 0 ≤ U₁) (hW : 0 ≤ W)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    {u₁ w : R3 → R3}
    (hu₁2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₁ x d))
    (hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0)
    (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0)
    (hu₁_b : ∀ x ∈ closedBox3 L, ‖u₁ x‖ ≤ U₁)
    (hw_b : ∀ x ∈ closedBox3 L, ‖w x‖ ≤ W)
    {v : Fin (m + 1) → R3 → R3}
    (hv2 : ∀ ℓ : Fin (m + 1), ∀ d : Fin 3, ContDiff ℝ 2 (fun x => v ℓ x d))
    (hv_sol : ∀ ℓ : Fin (m + 1), ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (v ℓ) x = 0)
    (hv_orth_u : ∀ ℓ x, ⟪v ℓ x, u₁ x⟫_ℝ = 0)
    (hv_orth_w : ∀ ℓ x, ⟪v ℓ x, w x⟫_ℝ = 0)
    (hv_b : ∀ ℓ x, ‖v ℓ x‖ ≤ 1)
    (hv_avg : ∀ x : R3, (1 / ((m : ℝ) + 1)) * ∑ ℓ : Fin (m + 1), ‖v ℓ x‖ ^ (2 * m) =
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ navierPolyRadius L lam mu M_q N ω / 2) :
    let K_rem : ℝ := 4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
      (navierGreenBoundConst L lam mu ω + 1)
    |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
      4 ^ m * (U₁ + 1) * (δ / ε ^ (2 * m + 2) +
        (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε) := by
  intro K_rem
  set R : ℝ := navierPolyRadius L lam mu M_q N ω
  have h2R_le1 : 2 * R ≤ 1 := two_mul_navierPolyRadius_le_one L lam mu M_q N ω
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hu₁_c : Continuous u₁ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hu₁2 d).continuous
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have hv_c : ∀ ℓ, Continuous (v ℓ) := fun ℓ =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
      continuous_pi fun d => (hv2 ℓ d).continuous
  have hG_nn : 0 ≤ navierGreenBoundConst L lam mu ω :=
    navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
  have hKrem_nn : 0 ≤ K_rem := by positivity
  set t : ℝ := ε / (U₁ + 1)
  have ht_pos : 0 < t := by positivity
  have htU_le : t * U₁ ≤ 1 := by
    have h1 : U₁ / (U₁ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hε1 : ε ≤ 1 := by linarith
    calc t * U₁ = ε * (U₁ / (U₁ + 1)) := by dsimp only [t]; ring
      _ ≤ 1 * 1 := mul_le_mul hε1 h1 (by positivity) (by norm_num)
      _ = 1 := by ring
  have hdiff_ell := fun ℓ =>
    navier_extract_diff_ell hL hg hMq hU₁ hW hm hq_c hq_b hp_c hp_b hmatch
      hu₁2 hu₁_sol hw2 hw_sol hu₁_b hw_b hv2 hv_sol hv_orth_u hv_orth_w hv_b hdata hε_pos hε_le ℓ
  -- Replace `(‖v_ℓ‖^2 + t^2 ‖u₁‖^2)^m` by `‖v_ℓ‖^{2m}`, average over `ℓ`, and divide:
  have hpow_err : ∀ (ℓ : Fin (m + 1)) (x : R3), x ∈ closedBox3 L →
      |(‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - ‖v ℓ x‖ ^ (2 * m)| ≤
        (m : ℝ) * 2 ^ m * (t ^ 2 * U₁ ^ 2) := fun ℓ x hx => by
    have ha : 0 ≤ ‖v ℓ x‖ ^ 2 := sq_nonneg _
    have hb : ‖v ℓ x‖ ^ 2 ≤ ‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    have hb_le2 : ‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2 ≤ 2 := by
      have hv1 : ‖v ℓ x‖ ^ 2 ≤ 1 := by nlinarith [hv_b ℓ x, norm_nonneg (v ℓ x)]
      have hu1 : t ^ 2 * ‖u₁ x‖ ^ 2 ≤ 1 := by
        have h1 : t * ‖u₁ x‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_left (hu₁_b x hx) ht_pos.le).trans htU_le
        have h2 : (t * ‖u₁ x‖) ^ 2 ≤ 1 := by
          nlinarith [h1, mul_nonneg ht_pos.le (norm_nonneg (u₁ x))]
        linarith [show t ^ 2 * ‖u₁ x‖ ^ 2 = (t * ‖u₁ x‖) ^ 2 by ring]
      linarith
    have hpow_eq : ‖v ℓ x‖ ^ (2 * m) = (‖v ℓ x‖ ^ 2) ^ m := by rw [pow_mul]
    rw [hpow_eq]
    have hnn : 0 ≤ (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - (‖v ℓ x‖ ^ 2) ^ m :=
      sub_nonneg.mpr (pow_le_pow_left₀ ha hb m)
    rw [abs_of_nonneg hnn]
    have hgeom : (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - (‖v ℓ x‖ ^ 2) ^ m =
        (t ^ 2 * ‖u₁ x‖ ^ 2) * ∑ r ∈ Finset.range m,
          (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ r * (‖v ℓ x‖ ^ 2) ^ (m - 1 - r) := by
      have h1 := geom_sum₂_mul (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) (‖v ℓ x‖ ^ 2) m
      have h2 : ‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2 - ‖v ℓ x‖ ^ 2 = t ^ 2 * ‖u₁ x‖ ^ 2 := by ring
      rw [h2] at h1; linarith
    rw [hgeom]
    have hsum_le : ∑ r ∈ Finset.range m,
        (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ r * (‖v ℓ x‖ ^ 2) ^ (m - 1 - r) ≤
        (m : ℝ) * 2 ^ m := by
      calc ∑ r ∈ Finset.range m,
            (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ r * (‖v ℓ x‖ ^ 2) ^ (m - 1 - r)
          ≤ ∑ r ∈ Finset.range m, (2 : ℝ) ^ r * (2 : ℝ) ^ (m - 1 - r) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul (pow_le_pow_left₀ (by positivity) hb_le2 r)
                (pow_le_pow_left₀ ha (by linarith) _) (by positivity) (by positivity)
        _ = ∑ r ∈ Finset.range m, (2 : ℝ) ^ (m - 1) :=
            Finset.sum_congr rfl fun r hr => by
              rw [← pow_add]; congr 1
              have := Finset.mem_range.mp hr; omega
        _ = (m : ℝ) * (2 : ℝ) ^ (m - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg m)
    have hu_sq : t ^ 2 * ‖u₁ x‖ ^ 2 ≤ t ^ 2 * U₁ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu₁_b x hx) 2) (sq_nonneg _)
    calc (t ^ 2 * ‖u₁ x‖ ^ 2) * _ ≤ (t ^ 2 * U₁ ^ 2) * ((m : ℝ) * 2 ^ m) :=
          mul_le_mul hu_sq hsum_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (m : ℝ) * 2 ^ m * (t ^ 2 * U₁ ^ 2) := by ring
  -- Bound the clean `‖v_ℓ‖^{2m}` integral for each `ℓ`:
  have hclean_ell : ∀ ℓ : Fin (m + 1),
      |∫ x in boxSetND b3 L, (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ)| ≤
      δ / (t * ε ^ (2 * m + 1)) +
        K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) / (t * ε ^ (2 * m + 1)) +
      2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2 := fun ℓ => by
    have hscale : 2 * t * ε ^ (2 * m + 1) > 0 := by positivity
    have hclean_eq :
        (2 * t * ε ^ (2 * m + 1)) *
          (∫ x in boxSetND b3 L, (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ)) =
        (∫ x in boxSetND b3 L, (q m x - p m x) * (2 * t * ε ^ (2 * m + 1) *
          (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m * ⟪u₁ x, w x⟫_ℝ)) -
        (2 * t * ε ^ (2 * m + 1)) * (∫ x in boxSetND b3 L, (q m x - p m x) *
          (((‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - ‖v ℓ x‖ ^ (2 * m)) * ⟪u₁ x, w x⟫_ℝ)) := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => (q m x - p m x) * (2 * t * ε ^ (2 * m + 1) *
              (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m * ⟪u₁ x, w x⟫_ℝ))
            (((hq_c m hm).sub (hp_c m hm)).mul
              ((continuous_const.mul ((((hv_c ℓ).norm.pow 2).add
                (continuous_const.mul (hu₁_c.norm.pow 2))).pow m)).mul (hu₁_c.inner hw_c))))
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun a => 2 * t * ε ^ (2 * m + 1) * ((q m a - p m a) *
              (((‖v ℓ a‖ ^ 2 + t ^ 2 * ‖u₁ a‖ ^ 2) ^ m - ‖v ℓ a‖ ^ (2 * m)) * ⟪u₁ a, w a⟫_ℝ)))
            (continuous_const.mul (((hq_c m hm).sub (hp_c m hm)).mul
              ((((((hv_c ℓ).norm.pow 2).add
                (continuous_const.mul (hu₁_c.norm.pow 2))).pow m).sub
                ((hv_c ℓ).norm.pow (2 * m))).mul (hu₁_c.inner hw_c)))))]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
    have herr_int :
        |∫ x in boxSetND b3 L, (q m x - p m x) *
          (((‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - ‖v ℓ x‖ ^ (2 * m)) * ⟪u₁ x, w x⟫_ℝ)| ≤
        2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2 := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => |(q m x - p m x) *
            (((‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - ‖v ℓ x‖ ^ (2 * m)) * ⟪u₁ x, w x⟫_ℝ)|)
          ((((hq_c m hm).sub (hp_c m hm)).mul
            ((((((hv_c ℓ).norm.pow 2).add
              (continuous_const.mul (hu₁_c.norm.pow 2))).pow m).sub
              ((hv_c ℓ).norm.pow (2 * m))).mul (hu₁_c.inner hw_c))).abs))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun _ => (2 * M_q) * ((m : ℝ) * 2 ^ m * (t ^ 2 * U₁ ^ 2)) * (U₁ * W))
          continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
        rw [abs_mul, abs_mul]
        have hqp : |q m x - p m x| ≤ 2 * M_q := by
          have := abs_sub (q m x) (p m x); linarith [hq_b m hm x hxcb, hp_b m hm x hxcb]
        have huw : |⟪u₁ x, w x⟫_ℝ| ≤ U₁ * W :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hu₁_b x hxcb) (hw_b x hxcb) (norm_nonneg _) hU₁)
        have h1 := mul_le_mul (hpow_err ℓ x hxcb) huw (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul hqp h1 (by positivity) (by positivity)
        linarith
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]; ring
    have habs := congrArg abs hclean_eq
    rw [abs_mul, abs_of_pos hscale] at habs
    have htri := abs_sub
      (∫ x in boxSetND b3 L, (q m x - p m x) * (2 * t * ε ^ (2 * m + 1) *
        (‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m * ⟪u₁ x, w x⟫_ℝ))
      ((2 * t * ε ^ (2 * m + 1)) * (∫ x in boxSetND b3 L, (q m x - p m x) *
        (((‖v ℓ x‖ ^ 2 + t ^ 2 * ‖u₁ x‖ ^ 2) ^ m - ‖v ℓ x‖ ^ (2 * m)) * ⟪u₁ x, w x⟫_ℝ)))
    rw [abs_mul, abs_of_pos hscale] at htri
    have htot : (2 * t * ε ^ (2 * m + 1)) *
          |∫ x in boxSetND b3 L, (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ)| ≤
        (2 * δ + 2 * K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3)) +
        (2 * t * ε ^ (2 * m + 1)) * (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_left herr_int hscale.le
      linarith [hdiff_ell ℓ]
    have hdiv := (le_div_iff₀' hscale).mpr htot
    refine hdiv.trans_eq ?_
    have hte : t * ε ^ (2 * m + 1) ≠ 0 := by positivity
    field_simp [hte]
  -- Average over `ℓ : Fin (m + 1)` and apply `hv_avg`:
  have havg_eq : ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) *
      (∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ) =
      (1 / ((m : ℝ) + 1)) * ∑ ℓ : Fin (m + 1),
        ∫ x in boxSetND b3 L, (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ) := by
    rw [← sl_integral_finset_sum _ fun ℓ _ =>
          integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ))
            (((hq_c m hm).sub (hp_c m hm)).mul
              (((hv_c ℓ).norm.pow (2 * m)).mul (hu₁_c.inner hw_c))),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have hsum : ∑ ℓ : Fin (m + 1), (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ) =
        (∑ ℓ : Fin (m + 1), ‖v ℓ x‖ ^ (2 * m)) * ((q m x - p m x) * ⟪u₁ x, w x⟫_ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hsum, ← mul_assoc (1 / ((m : ℝ) + 1)), hv_avg x]
  have hbin_ge1 : (1 : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show m ≤ 2 * m by omega))
  have havg_bd : ((1 : ℝ) / (4 : ℝ) ^ m) *
      |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
      δ / (t * ε ^ (2 * m + 1)) +
        K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) / (t * ε ^ (2 * m + 1)) +
      2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2 := by
    have h1 : ((1 : ℝ) / (4 : ℝ) ^ m) * |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
        ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) *
          |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| := by
      gcongr
    refine h1.trans ?_
    rw [← abs_of_pos (show (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m by positivity),
      ← abs_mul, havg_eq, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    calc (1 / ((m : ℝ) + 1)) * ∑ ℓ : Fin (m + 1),
          |∫ x in boxSetND b3 L, (q m x - p m x) * (‖v ℓ x‖ ^ (2 * m) * ⟪u₁ x, w x⟫_ℝ)|
        ≤ (1 / ((m : ℝ) + 1)) * ∑ _ℓ : Fin (m + 1),
            (δ / (t * ε ^ (2 * m + 1)) +
              K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) / (t * ε ^ (2 * m + 1)) +
              2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hclean_ell ℓ) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm1_r : (m : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hm1_r]
  -- Substitute `t = ε / (U₁ + 1)` and simplify!
  have hU1_pos : 0 < U₁ + 1 := by positivity
  have hterm_d : δ / (t * ε ^ (2 * m + 1)) = (U₁ + 1) * (δ / ε ^ (2 * m + 2)) := by
    dsimp only [t]
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ ε (2 * m + 1)]
    field_simp [hU1_pos.ne', hε_pos.ne']
  have hterm_r : K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) / (t * ε ^ (2 * m + 1)) ≤
      (U₁ + 1) * (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W * ε) := by
    have heq : K_rem * L ^ 3 * W * (2 * ε) ^ (2 * m + 3) / (t * ε ^ (2 * m + 1)) =
        (U₁ + 1) * (K_rem * 2 ^ (2 * m + 3) * L ^ 3 * W * ε) := by
      dsimp only [t]
      rw [mul_pow, show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add ε (2 * m + 1) 2]
      field_simp [hU1_pos.ne', hε_pos.ne']
    rw [heq]
    have h2le : (2 : ℝ) ^ (2 * m + 3) ≤ 2 ^ (2 * m + 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  have hterm_t : 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2 ≤
      (U₁ + 1) * (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W * ε) := by
    have hU_rat : U₁ ^ 3 / (U₁ + 1) ^ 2 ≤ U₁ + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : U₁ ^ 3 ≤ (U₁ + 1) ^ 3 := pow_le_pow_left₀ hU₁ (by linarith) 3
      linarith
    have hε2 : ε ^ 2 ≤ ε := by nlinarith [show ε ≤ 1 by linarith]
    have hrewrite : 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * U₁ ^ 3 * W * t ^ 2 =
        (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * (U₁ ^ 3 / (U₁ + 1) ^ 2) * ε ^ 2 := by
      dsimp only [t]; rw [div_pow]; ring
    rw [hrewrite]
    calc (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * (U₁ ^ 3 / (U₁ + 1) ^ 2) * ε ^ 2
        ≤ (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * (U₁ + 1) * ε := by
          have h1 := mul_le_mul_of_nonneg_left hU_rat
            (by positivity : 0 ≤ 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W)
          exact mul_le_mul h1 hε2 (sq_nonneg _) (by positivity)
      _ = (U₁ + 1) * (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W * ε) := by ring
  have h4m_pos : (0 : ℝ) < 4 ^ m := pow_pos (by norm_num) m
  rw [hterm_d] at havg_bd
  have hcomb : ((1 : ℝ) / 4 ^ m) * |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
      (U₁ + 1) * (δ / ε ^ (2 * m + 2) +
        (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε) := by
    have hrhs : (U₁ + 1) * (δ / ε ^ (2 * m + 2)) +
        (U₁ + 1) * (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W * ε) +
        (U₁ + 1) * (2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W * ε) =
        (U₁ + 1) * (δ / ε ^ (2 * m + 2) +
          (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε) := by
      ring
    linarith only [havg_bd, hterm_r, hterm_t, hrhs]
  have hmul := mul_le_mul_of_nonneg_left hcomb h4m_pos.le
  calc |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ|
      = 4 ^ m * ((1 / 4 ^ m) * |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ|) := by
        field_simp [h4m_pos.ne']
    _ ≤ 4 ^ m * ((U₁ + 1) * (δ / ε ^ (2 * m + 2) +
        (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε)) :=
        hmul
    _ = 4 ^ m * (U₁ + 1) * (δ / ε ^ (2 * m + 2) +
        (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε) := by
        ring


/-- **Core 2-Scale Odd-Difference + `(m+1)`-Angle Extraction Theorem:**
given `C²` Navier–Lamé solutions `u₁, w` (bounded on `closedBox3 L` by `U₁, W ≥ 0`), an auxiliary
orthogonal `C²` Navier–Lamé wave family `v : Fin (m + 1) → R3 → R3` with `v_ℓ ⊥ u₁`, `v_ℓ ⊥ w`,
`‖v_ℓ‖ ≤ 1`, and `(1/(m+1)) ∑ ‖v_ℓ‖^{2m} = binom(2m,m)/4^m`, and a Cauchy-map discrepancy `δ ≥ 0`
across all small `C²` linear Navier–Lamé solutions `g`, we extract the exact linear integral of
`(q_m - p_m) ⟨u₁, w⟩` at rate `δ^{1 / (2m + 3)}`! -/
theorem navier_extract_main_bound
    {L lam mu ω M_q δ U₁ W : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hδ : 0 ≤ δ) (hU₁ : 0 ≤ U₁) (hW : 0 ≤ W)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    {u₁ w : R3 → R3}
    (hu₁2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₁ x d))
    (hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0)
    (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0)
    (hu₁_b : ∀ x ∈ closedBox3 L, ‖u₁ x‖ ≤ U₁)
    (hw_b : ∀ x ∈ closedBox3 L, ‖w x‖ ≤ W)
    {v : Fin (m + 1) → R3 → R3}
    (hv2 : ∀ ℓ : Fin (m + 1), ∀ d : Fin 3, ContDiff ℝ 2 (fun x => v ℓ x d))
    (hv_sol : ∀ ℓ : Fin (m + 1), ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (v ℓ) x = 0)
    (hv_orth_u : ∀ ℓ x, ⟪v ℓ x, u₁ x⟫_ℝ = 0)
    (hv_orth_w : ∀ ℓ x, ⟪v ℓ x, w x⟫_ℝ = 0)
    (hv_b : ∀ ℓ x, ‖v ℓ x‖ ≤ 1)
    (hv_avg : ∀ x : R3, (1 / ((m : ℝ) + 1)) * ∑ ℓ : Fin (m + 1), ‖v ℓ x‖ ^ (2 * m) =
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ) :
    |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
      navierExtractConst L lam mu M_q N m ω * (U₁ + 1) * (W + 1) *
        δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by
  set R : ℝ := navierPolyRadius L lam mu M_q N ω
  have hR_pos : 0 < R := navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hg.1.le
  have h2R_le1 : 2 * R ≤ 1 := two_mul_navierPolyRadius_le_one L lam mu M_q N ω
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hu₁_c : Continuous u₁ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hu₁2 d).continuous
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have hv_c : ∀ ℓ, Continuous (v ℓ) := fun ℓ =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
      continuous_pi fun d => (hv2 ℓ d).continuous
  have hG_nn : 0 ≤ navierGreenBoundConst L lam mu ω :=
    navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
  set K_rem : ℝ := 4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
    (navierGreenBoundConst L lam mu ω + 1)
  have hKrem_nn : 0 ≤ K_rem := by positivity
  -- Step 1: Parameterized bound for ANY `0 < ε ≤ R / 2`:
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε ≤ R / 2 →
      |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
        4 ^ m * (U₁ + 1) * (δ / ε ^ (2 * m + 2) +
          (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε) :=
    fun _ε hε_pos hε_le =>
      navier_extract_eps_bound hL hg hMq hδ hU₁ hW hm hq_c hq_b hp_c hp_b hmatch
        hu₁2 hu₁_sol hw2 hw_sol hu₁_b hw_b hv2 hv_sol hv_orth_u hv_orth_w hv_b hv_avg hdata
        hε_pos hε_le
  -- Step 2: Optimize `ε` for `δ = 0`, `0 < δ^{1/(2m+3)} ≤ R/2`, and `δ^{1/(2m+3)} > R/2`:
  by_cases hδ0 : δ = 0
  · subst hδ0
    rw [Real.zero_rpow (div_ne_zero one_ne_zero (by positivity)), mul_zero]
    -- Show `|I| ≤ C * ε` for all arbitrarily small `ε > 0`, hence `|I| = 0`!
    by_contra hpos
    push Not at hpos
    set B : ℝ := 4 ^ m * (U₁ + 1) *
      (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W)
    have hB_nn : 0 ≤ B := by
      refine mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) m) (by linarith only [hU₁])) ?_
      refine add_nonneg ?_ ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg hKrem_nn (pow_nonneg (by norm_num) _))
          (pow_nonneg hL.le 3)) hW
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (Nat.cast_nonneg m)) (pow_nonneg (by norm_num) m)) hMq) (pow_nonneg hL.le 3)) hW
    set A : ℝ := B + 1
    have hA_pos : 0 < A := by linarith only [hB_nn]
    set I_val : ℝ := |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ|
    set ε₀ : ℝ := min (R / 2) (I_val / (2 * A))
    have hε₀_pos : 0 < ε₀ :=
      lt_min (div_pos hR_pos (by norm_num)) (div_pos hpos (mul_pos (by norm_num) hA_pos))
    have hbd := hstep_eps ε₀ hε₀_pos (min_le_left _ _)
    rw [zero_div, zero_add] at hbd
    have h1 : 4 ^ m * (U₁ + 1) *
        ((K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε₀) ≤
        A * ε₀ := by
      have heq : 4 ^ m * (U₁ + 1) *
          ((K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * ε₀) =
          B * ε₀ := by dsimp only [B]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only) hε₀_pos.le
    have h2 : A * ε₀ ≤ I_val / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (R / 2) (I_val / (2 * A))) hA_pos.le
      calc A * ε₀ ≤ A * (I_val / (2 * A)) := this
        _ = I_val / 2 := by field_simp [hA_pos.ne']
    change I_val ≤ _ at hbd
    linarith only [hbd, h1, h2, hpos]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    set s : ℝ := δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ_pos _
    by_cases hs_le : s ≤ R / 2
    · have hbd := hstep_eps s hs_pos hs_le
      have hpow_s' : δ / s ^ (2 * m + 2) = s := by
        rw [div_eq_iff (pow_pos hs_pos _).ne']
        symm
        calc s * s ^ (2 * m + 2) = s ^ (2 * m + 3) := by rw [← pow_succ']
          _ = (δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3))) ^ ((2 * m + 3 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
          _ = δ ^ (((1 : ℝ) / (2 * (m : ℝ) + 3)) * ((2 * m + 3 : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul hδ_pos.le]
          _ = δ ^ (1 : ℝ) := by
              congr 1; push_cast; field_simp [show (2 * (m : ℝ) + 3) ≠ 0 by positivity]
          _ = δ := Real.rpow_one δ
      rw [hpow_s'] at hbd
      have hW_le : W ≤ W + 1 := by linarith
      have hinner_le : 1 + K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W +
          2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W ≤
          (2 + K_rem * 2 ^ (2 * m + 4) * L ^ 3 + 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 +
            4 * M_q * L ^ 3 / R) * (W + 1) := by
        have h1 : K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W ≤
            K_rem * 2 ^ (2 * m + 4) * L ^ 3 * (W + 1) := by gcongr
        have h2 : 2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W ≤
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * (W + 1) := by gcongr
        have h3 : (1 : ℝ) ≤ 2 * (W + 1) := by linarith
        have h4 : 0 ≤ (4 * M_q * L ^ 3 / R) * (W + 1) := by positivity
        linarith
      refine hbd.trans ?_
      unfold navierExtractConst
      have hrew : s + (K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W +
          2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * s =
          (1 + K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * s := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinner_le (show 0 ≤ 4 ^ m * (U₁ + 1) by positivity)) hs_pos.le
      calc 4 ^ m * (U₁ + 1) * ((1 + K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * s)
          = 4 ^ m * (U₁ + 1) * (1 + K_rem * 2 ^ (2 * m + 4) * L ^ 3 * W +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 * W) * s := by ring
        _ ≤ 4 ^ m * (U₁ + 1) * ((2 + K_rem * 2 ^ (2 * m + 4) * L ^ 3 +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / R) * (W + 1)) * s := hmul
        _ = _ := by dsimp only [K_rem, R, s]; ring
    · -- Trivial bound when `s > R / 2` (so `1 < 2 * s / R`):
      push Not at hs_le
      have htriv : |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ| ≤
          2 * M_q * L ^ 3 * U₁ * W := by
        refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
        refine (MeasureTheory.setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun x => |(q m x - p m x) * ⟪u₁ x, w x⟫_ℝ|)
            ((((hq_c m hm).sub (hp_c m hm)).mul (hu₁_c.inner hw_c)).abs))
          (integrableOn_boxSetND_of_continuousR b3 L
            (f := fun _ => 2 * M_q * (U₁ * W)) continuous_const)
          (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
        · have hxcb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
          rw [abs_mul]
          have hqp : |q m x - p m x| ≤ 2 * M_q := by
            have := abs_sub (q m x) (p m x); linarith [hq_b m hm x hxcb, hp_b m hm x hxcb]
          have huw : |⟪u₁ x, w x⟫_ℝ| ≤ U₁ * W :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hu₁_b x hxcb) (hw_b x hxcb) (norm_nonneg _) hU₁)
          exact mul_le_mul hqp huw (abs_nonneg _) (by positivity)
        · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
            volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]; ring
      have h1_lt : (1 : ℝ) ≤ 2 * s / R := by
        rw [one_le_div hR_pos]; linarith
      have h4m_ge1 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hU_le : U₁ ≤ U₁ + 1 := by linarith
      have hW_le : W ≤ W + 1 := by linarith
      have hconst_le : 4 * M_q * L ^ 3 / R ≤ navierExtractConst L lam mu M_q N m ω := by
        unfold navierExtractConst
        have hrest : 0 ≤ 2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
            ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1) * L ^ 3 +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 := by positivity
        have h1 : 4 * M_q * L ^ 3 / R ≤
            2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
            ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1) * L ^ 3 +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / R := by linarith
        calc 4 * M_q * L ^ 3 / R = 1 * (4 * M_q * L ^ 3 / R) := by ring
          _ ≤ 4 ^ m * (2 + 4 ^ (m + 3) * 2 ^ (2 * m + 4) *
            ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1) * L ^ 3 +
            2 * (m : ℝ) * 2 ^ m * M_q * L ^ 3 + 4 * M_q * L ^ 3 / R) :=
            mul_le_mul h4m_ge1 h1 (by positivity) (by positivity)
      calc |∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ|
          ≤ (2 * M_q * L ^ 3 * U₁ * W) * 1 := by linarith
        _ ≤ (2 * M_q * L ^ 3 * U₁ * W) * (2 * s / R) :=
            mul_le_mul_of_nonneg_left h1_lt (by positivity)
        _ = (4 * M_q * L ^ 3 / R) * U₁ * W * s := by ring
        _ ≤ navierExtractConst L lam mu M_q N m ω * (U₁ + 1) * (W + 1) * s := by
            have hCext_nn := (navierExtractConst_pos hL hg.2.1 hg.2.2.1 hMq N m hg.1.le).le
            have h1 := mul_le_mul hconst_le hU_le hU₁ hCext_nn
            have h2 := mul_le_mul h1 hW_le hW (mul_nonneg hCext_nn (by linarith only [hU₁]))
            exact mul_le_mul_of_nonneg_right h2 hs_pos.le

/-! ### Section 8: Exact 3D S-Wave CGO Families (Propagating & Evanescent) & Fourier Bounds -/

/-- Elementary 3D orthonormal frame aligned with any vector `ξ : R3`: produces unit vectors
`a, b, c : R3` pairwise orthogonal with `ξ = ‖ξ‖ • a`! -/
lemma exists_orthonormal_frame_3D (ξ : R3) :
    ∃ a b c : R3,
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
      ⟪a, b⟫_ℝ = 0 ∧ ⟪a, c⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0 ∧ ξ = ‖ξ‖ • a := by
  by_cases hξ : ξ = 0
  · refine ⟨b3 0, b3 1, b3 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [b3]
    · simp [b3]
    · simp [b3]
    · rw [b3.orthonormal.2 (by decide)]
    · rw [b3.orthonormal.2 (by decide)]
    · rw [b3.orthonormal.2 (by decide)]
    · simp [hξ]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let a : R3 := ‖ξ‖⁻¹ • ξ
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
    have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      have h1 : ‖a‖ ^ 2 = 1 := by rw [ha_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at h1
      exact h1
    -- Pick `e ∈ {b3 0, b3 1}` with `⟪e, a⟫² < 1`:
    have hex_e : ∃ e : R3, ‖e‖ = 1 ∧ ⟪e, a⟫_ℝ ^ 2 < 1 := by
      by_cases h0 : a 0 ^ 2 < 1
      · refine ⟨b3 0, by simp [b3], ?_⟩
        rw [sl_inner_b3]; exact h0
      · refine ⟨b3 1, by simp [b3], ?_⟩
        rw [sl_inner_b3]
        have h1 : a 1 ^ 2 = 0 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
        linarith
    obtain ⟨e, he_norm, hea_lt⟩ := hex_e
    let b_raw : R3 := e - ⟪e, a⟫_ℝ • a
    have hbraw_sq : ‖b_raw‖ ^ 2 = 1 - ⟪e, a⟫_ℝ ^ 2 := by
      dsimp only [b_raw]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, he_norm, ha_norm]
      rw [mul_one, sq_abs]; ring
    have hbraw_pos : 0 < ‖b_raw‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖b_raw‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hbraw_sq; linarith
    let b : R3 := ‖b_raw‖⁻¹ • b_raw
    have hb_norm : ‖b‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbraw_pos),
        inv_mul_cancel₀ hbraw_pos.ne']
    have hab : ⟪a, b⟫_ℝ = 0 := by
      rw [show b = ‖b_raw‖⁻¹ • b_raw from rfl, real_inner_smul_right,
        show b_raw = e - ⟪e, a⟫_ℝ • a from rfl, inner_sub_right,
        real_inner_smul_right a a ⟪e, a⟫_ℝ, real_inner_self_eq_norm_sq, ha_norm, one_pow, mul_one,
        real_inner_comm a e, sub_self, mul_zero]
    -- Explicit 3D cross product `c = a × b`:
    let c : R3 := WithLp.toLp 2
      ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
    have hb_sq : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
      have h1 : ‖b‖ ^ 2 = 1 := by rw [hb_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at h1
      exact h1
    have hab_coord : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
      have h1 := hab
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1
      simp only [star_trivial] at h1; linarith
    have hac : ⟪a, c⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hbc : ⟪b, c⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hc_sq : ‖c‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, c,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      -- Lagrange's identity!
      have hlag : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2 =
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by ring
      rw [hlag, ha_sq, hb_sq, hab_coord]; ring
    have hc_norm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
    refine ⟨a, b, c, ha_norm, hb_norm, hc_norm, hab, hac, hbc, ?_⟩
    dsimp only [a]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]

/-- Exact divergence-free shear-wave CGO ansatz
`swaveCosExp e κ s φ x = e^{s·x} cos(κ·x + φ) • e`. -/
noncomputable def swaveCosExp (e κ s : R3) (φ : ℝ) (x : R3) : R3 :=
  (Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ)) • e

lemma swaveCosExp_contDiff (e κ s : R3) (φ : ℝ) (d : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => swaveCosExp e κ s φ x d) := by
  have h1 : (fun x : R3 => swaveCosExp e κ s φ x d) =
      fun x => (Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ)) * e d := funext fun x => rfl
  rw [h1]
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ⟪s, x⟫_ℝ) := (innerSL ℝ s).contDiff
  have hκ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ⟪κ, x⟫_ℝ + φ) :=
    (innerSL ℝ κ).contDiff.add contDiff_const
  exact ((hs_cd.exp).mul (hκ_cd.cos)).mul contDiff_const

lemma dirDerivR_exp_cos (κ s : R3) (φ : ℝ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y => Real.exp ⟪s, y⟫_ℝ * Real.cos (⟪κ, y⟫_ℝ + φ)) x =
      Real.exp ⟪s, x⟫_ℝ * (s j * Real.cos (⟪κ, x⟫_ℝ + φ) - κ j * Real.sin (⟪κ, x⟫_ℝ + φ)) := by
  have hd_s : HasFDerivAt (fun y : R3 => ⟪s, y⟫_ℝ) (innerSL ℝ s) x := (innerSL ℝ s).hasFDerivAt
  have hd_κ : HasFDerivAt (fun y : R3 => ⟪κ, y⟫_ℝ + φ) (innerSL ℝ κ) x :=
    (innerSL ℝ κ).hasFDerivAt.add_const φ
  have hd_prod := (hd_s.exp).mul (hd_κ.cos)
  change fderiv ℝ ((fun y : R3 => Real.exp ⟪s, y⟫_ℝ) *
    (fun y : R3 => Real.cos (⟪κ, y⟫_ℝ + φ))) x (b3 j) = _
  rw [hd_prod.fderiv]
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, real_inner_comm (b3 j) s,
    real_inner_comm (b3 j) κ, sl_inner_b3, smul_eq_mul]
  ring

lemma dirDerivR_exp_sin (κ s : R3) (φ : ℝ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y => Real.exp ⟪s, y⟫_ℝ * Real.sin (⟪κ, y⟫_ℝ + φ)) x =
      Real.exp ⟪s, x⟫_ℝ * (s j * Real.sin (⟪κ, x⟫_ℝ + φ) + κ j * Real.cos (⟪κ, x⟫_ℝ + φ)) := by
  have hd_s : HasFDerivAt (fun y : R3 => ⟪s, y⟫_ℝ) (innerSL ℝ s) x := (innerSL ℝ s).hasFDerivAt
  have hd_κ : HasFDerivAt (fun y : R3 => ⟪κ, y⟫_ℝ + φ) (innerSL ℝ κ) x :=
    (innerSL ℝ κ).hasFDerivAt.add_const φ
  have hd_prod := (hd_s.exp).mul (hd_κ.sin)
  change fderiv ℝ ((fun y : R3 => Real.exp ⟪s, y⟫_ℝ) *
    (fun y : R3 => Real.sin (⟪κ, y⟫_ℝ + φ))) x (b3 j) = _
  rw [hd_prod.fderiv]
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, real_inner_comm (b3 j) s, real_inner_comm (b3 j) κ,
    sl_inner_b3, smul_eq_mul]
  ring

/-- **Exact Shear-Wave Navier–Lamé PDE Identity:**
`swaveCosExp e κ s φ` solves `navierLameOp lam mu ω u = 0` EVERYWHERE on `ℝ³` whenever
`⟪s, e⟫ = 0`, `⟪κ, e⟫ = 0`, `⟪s, κ⟫ = 0`, and `mu * (‖κ‖² - ‖s‖²) = ω²`! -/
theorem navierLameOp_swaveCosExp_zero (lam mu ω : ℝ) {e κ s : R3} (φ : ℝ)
    (hse : ⟪s, e⟫_ℝ = 0) (hκe : ⟪κ, e⟫_ℝ = 0) (hsκ : ⟪s, κ⟫_ℝ = 0)
    (hdisp : mu * (‖κ‖ ^ 2 - ‖s‖ ^ 2) = ω ^ 2) (x : R3) :
    navierLameOp lam mu ω (swaveCosExp e κ s φ) x = 0 := by
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => ⟪s, y⟫_ℝ) := (innerSL ℝ s).contDiff
  have hκ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => ⟪κ, y⟫_ℝ + φ) :=
    (innerSL ℝ κ).contDiff.add contDiff_const
  -- First compute `dirDerivR b3 j` of coordinate `d`:
  have hcoord : ∀ d : Fin 3, (fun y => swaveCosExp e κ s φ y d) =
      fun y => (Real.exp ⟪s, y⟫_ℝ * Real.cos (⟪κ, y⟫_ℝ + φ)) * e d := fun d => rfl
  have hd1 : ∀ j d : Fin 3, dirDerivR b3 j (fun y => swaveCosExp e κ s φ y d) =
      fun y => (Real.exp ⟪s, y⟫_ℝ *
        (s j * Real.cos (⟪κ, y⟫_ℝ + φ) - κ j * Real.sin (⟪κ, y⟫_ℝ + φ))) * e d := fun j d => by
    ext y
    rw [hcoord d]
    have hdiff : DifferentiableAt ℝ (fun z => Real.exp ⟪s, z⟫_ℝ * Real.cos (⟪κ, z⟫_ℝ + φ)) y :=
      ((hs_cd.exp.mul hκ_cd.cos).differentiable (by simp) y)
    unfold dirDerivR
    rw [fderiv_mul_const hdiff]
    simp only [smul_apply, smul_eq_mul]
    have h1 := dirDerivR_exp_cos κ s φ j y
    unfold dirDerivR at h1; rw [h1]; ring
  -- Divergence vanishes identically because `⟪s, e⟫ = 0` and `⟪κ, e⟫ = 0`:
  have hdiv_zero : ∀ y : R3, ∑ j : Fin 3, dirDerivR b3 j (fun z => swaveCosExp e κ s φ z j) y = 0 :=
    fun y => by
      simp_rw [hd1]
      have hse_sum : ∑ j : Fin 3, s j * e j = 0 := by
        have := hse; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
        simpa [star_trivial, mul_comm] using this
      have hκe_sum : ∑ j : Fin 3, κ j * e j = 0 := by
        have := hκe; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
        simpa [star_trivial, mul_comm] using this
      have hexp : ∑ j : Fin 3, Real.exp ⟪s, y⟫_ℝ *
            (s j * Real.cos (⟪κ, y⟫_ℝ + φ) - κ j * Real.sin (⟪κ, y⟫_ℝ + φ)) * e j =
          Real.exp ⟪s, y⟫_ℝ * Real.cos (⟪κ, y⟫_ℝ + φ) * (∑ j : Fin 3, s j * e j) -
          Real.exp ⟪s, y⟫_ℝ * Real.sin (⟪κ, y⟫_ℝ + φ) * (∑ j : Fin 3, κ j * e j) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hse_sum, hκe_sum]; ring
  -- Compute second derivative `dirDerivR b3 j (dirDerivR b3 j ...)`:
  have hd2 : ∀ j d : Fin 3,
      dirDerivR b3 j (dirDerivR b3 j (fun y => swaveCosExp e κ s φ y d)) x =
      Real.exp ⟪s, x⟫_ℝ *
        (((s j ^ 2 - κ j ^ 2) * Real.cos (⟪κ, x⟫_ℝ + φ) -
          2 * s j * κ j * Real.sin (⟪κ, x⟫_ℝ + φ)) * e d) := fun j d => by
    rw [hd1 j d]
    have hrew : (fun y : R3 => Real.exp ⟪s, y⟫_ℝ *
          (s j * Real.cos (⟪κ, y⟫_ℝ + φ) - κ j * Real.sin (⟪κ, y⟫_ℝ + φ)) * e d) =
        fun y => (s j * e d) * (Real.exp ⟪s, y⟫_ℝ * Real.cos (⟪κ, y⟫_ℝ + φ)) -
          (κ j * e d) * (Real.exp ⟪s, y⟫_ℝ * Real.sin (⟪κ, y⟫_ℝ + φ)) := funext fun y => by ring
    rw [hrew]
    have hc1 : DifferentiableAt ℝ (fun y : R3 => Real.exp ⟪s, y⟫_ℝ * Real.cos (⟪κ, y⟫_ℝ + φ)) x :=
      ((hs_cd.exp.mul hκ_cd.cos).differentiable (by simp) x)
    have hc2 : DifferentiableAt ℝ (fun y : R3 => Real.exp ⟪s, y⟫_ℝ * Real.sin (⟪κ, y⟫_ℝ + φ)) x :=
      ((hs_cd.exp.mul hκ_cd.sin).differentiable (by simp) x)
    unfold dirDerivR
    rw [fderiv_fun_sub (hc1.const_mul _) (hc2.const_mul _),
      fderiv_const_mul hc1, fderiv_const_mul hc2]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have h1 := dirDerivR_exp_cos κ s φ j x
    have h2 := dirDerivR_exp_sin κ s φ j x
    unfold dirDerivR at h1 h2; rw [h1, h2]; ring
  -- Evaluate `navierLameOp` at each coordinate `d`:
  have hdiv_d : ∀ d : Fin 3,
      ∑ j : Fin 3, dirDerivR b3 d (dirDerivR b3 j (fun y => swaveCosExp e κ s φ y j)) x = 0 :=
    fun d => by
      have hcd1 : ∀ j : Fin 3,
          DifferentiableAt ℝ (dirDerivR b3 j (fun y => swaveCosExp e κ s φ y j)) x :=
        fun j => by
          rw [hd1 j j]
          exact (((hs_cd.exp.mul
            ((contDiff_const.mul hκ_cd.cos).sub (contDiff_const.mul hκ_cd.sin))).mul
            contDiff_const).differentiable (by simp) x)
      have hsum_eq : ∑ j : Fin 3,
          dirDerivR b3 d (dirDerivR b3 j (fun y => swaveCosExp e κ s φ y j)) x =
          dirDerivR b3 d (fun y => ∑ j : Fin 3,
            dirDerivR b3 j (fun z => swaveCosExp e κ s φ z j) y) x := by
        change ∑ j : Fin 3,
            (fderiv ℝ (dirDerivR b3 j (fun y => swaveCosExp e κ s φ y j)) x) (b3 d) =
          (fderiv ℝ (fun y => ∑ j : Fin 3,
            dirDerivR b3 j (fun z => swaveCosExp e κ s φ z j) y) x) (b3 d)
        rw [fderiv_fun_sum fun j _ => hcd1 j]
        simp only [FunLike.coe_sum, Finset.sum_apply]
      rw [hsum_eq, show (fun y => ∑ j : Fin 3,
          dirDerivR b3 j (fun z => swaveCosExp e κ s φ z j) y) = 0
        from funext hdiv_zero]
      simp [dirDerivR]
  have hs_sq : ∑ j : Fin 3, s j ^ 2 = ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hκ_sq : ∑ j : Fin 3, κ j ^ 2 = ‖κ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hsκ_sum : ∑ j : Fin 3, s j * κ j = 0 := by
    have := hsκ; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
    simpa [star_trivial, mul_comm] using this
  ext d
  simp only [navierLameOp, PiLp.toLp_apply, PiLp.zero_apply, hdiv_d d, mul_zero, sub_zero]
  simp_rw [hd2]
  have hlap : ∑ j : Fin 3, Real.exp ⟪s, x⟫_ℝ *
        (((s j ^ 2 - κ j ^ 2) * Real.cos (⟪κ, x⟫_ℝ + φ) -
          2 * s j * κ j * Real.sin (⟪κ, x⟫_ℝ + φ)) * e d) =
      Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ) * e d *
        ((∑ j : Fin 3, s j ^ 2) - (∑ j : Fin 3, κ j ^ 2)) -
      2 * Real.exp ⟪s, x⟫_ℝ * Real.sin (⟪κ, x⟫_ℝ + φ) * e d * (∑ j : Fin 3, s j * κ j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlap, hs_sq, hκ_sq, hsκ_sum]
  change -mu * _ - ω ^ 2 * ((Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ)) * e d) = 0
  have hmul : -mu * (Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ) * e d * (‖s‖ ^ 2 - ‖κ‖ ^ 2) -
      2 * Real.exp ⟪s, x⟫_ℝ * Real.sin (⟪κ, x⟫_ℝ + φ) * e d * 0) -
      ω ^ 2 * (Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ) * e d) =
      (mu * (‖κ‖ ^ 2 - ‖s‖ ^ 2) - ω ^ 2) * (Real.exp ⟪s, x⟫_ℝ * Real.cos (⟪κ, x⟫_ℝ + φ) * e d) := by
    ring
  rw [hmul, hdisp, sub_self, zero_mul]

/-- **Propagating S-Wave Fourier Extraction (`‖ξ‖ ≤ 2 ω / √μ`):**
for EVERY `ξ : R3` with `‖ξ‖ ≤ 2 * (ω / Real.sqrt mu)` and EVERY phase `φ : ℝ`,
$$\left|\int_{Q_L} (q_m - p_m)(x)\, \cos(\langle \xi, x\rangle + \varphi)\, dx\right|
  \le 8\, \text{navierExtractConst}(L, \lambda, \mu, M_q, N, m, \omega)
  \delta^{1 / (2m + 3)}!$$ -/
theorem navier_prop_cos_fourier_bound
    {L lam mu ω M_q δ : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hδ : 0 ≤ δ) {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
      (_hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
    (ξ : R3) (hξ : ‖ξ‖ ≤ 2 * (ω / Real.sqrt mu)) (φ : ℝ) :
    |∫ x in boxSetND b3 L, (q m x - p m x) * Real.cos (⟪ξ, x⟫_ℝ + φ)| ≤
      8 * navierExtractConst L lam mu M_q N m ω * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hξ_eq⟩ := exists_orthonormal_frame_3D ξ
  set kS : ℝ := ω / Real.sqrt mu
  have hkS_pos : 0 < kS := div_pos hg.1 (Real.sqrt_pos.mpr hg.2.1)
  have hβ_nn : 0 ≤ kS ^ 2 - ‖ξ‖ ^ 2 / 4 := by nlinarith [norm_nonneg ξ]
  set β : ℝ := Real.sqrt (kS ^ 2 - ‖ξ‖ ^ 2 / 4)
  let κ₁ : R3 := (‖ξ‖ / 2) • a + β • c
  let κ₂ : R3 := (‖ξ‖ / 2) • a - β • c
  have hκ_sum : κ₁ + κ₂ = ξ := by
    dsimp only [κ₁, κ₂]
    calc (‖ξ‖ / 2) • a + β • c + ((‖ξ‖ / 2) • a - β • c) = (‖ξ‖ / 2 + ‖ξ‖ / 2) • a := by
          rw [add_smul]; abel
      _ = ‖ξ‖ • a := by ring_nf
      _ = ξ := hξ_eq.symm
  have hκ₁_orth : ⟪κ₁, b⟫_ℝ = 0 := by
    dsimp only [κ₁]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hab,
      real_inner_comm b c, hbc]; ring
  have hκ₂_orth : ⟪κ₂, b⟫_ℝ = 0 := by
    dsimp only [κ₂]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hab,
      real_inner_comm b c, hbc]; ring
  have hκ₂_sq : ‖κ₂‖ ^ 2 = kS ^ 2 := by
    dsimp only [κ₂]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hc,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hac,
      Real.sq_sqrt hβ_nn]
    ring
  have hκ₁_sq : ‖κ₁‖ ^ 2 = kS ^ 2 := by
    dsimp only [κ₁]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hc,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hac,
      Real.sq_sqrt hβ_nn]
    ring
  have hdisp1 : mu * (‖κ₁‖ ^ 2 - ‖(0 : R3)‖ ^ 2) = ω ^ 2 := by
    rw [hκ₁_sq, norm_zero, zero_pow (by norm_num), sub_zero]
    dsimp only [kS]; rw [div_pow, Real.sq_sqrt hg.2.1.le]; field_simp [hg.2.1.ne']
  have hdisp2 : mu * (‖κ₂‖ ^ 2 - ‖(0 : R3)‖ ^ 2) = ω ^ 2 := by
    rw [hκ₂_sq, norm_zero, zero_pow (by norm_num), sub_zero]
    dsimp only [kS]; rw [div_pow, Real.sq_sqrt hg.2.1.le]; field_simp [hg.2.1.ne']
  -- Auxiliary orthogonal S-wave `v ℓ x = cos(kS ⟪a, x⟫ - π ℓ / (m+1)) • c`:
  let v : Fin (m + 1) → R3 → R3 := fun ℓ =>
    swaveCosExp c (kS • a) 0 (-(Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)))
  have hv_sol : ∀ ℓ : Fin (m + 1), ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (v ℓ) x = 0 :=
    fun ℓ x _ => navierLameOp_swaveCosExp_zero lam mu ω _ (inner_zero_left c)
      (by rw [real_inner_smul_left, hac, mul_zero]) (inner_zero_left _)
      (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hkS_pos, ha, mul_one, norm_zero,
          zero_pow (by norm_num), sub_zero]
        dsimp only [kS]; rw [div_pow, Real.sq_sqrt hg.2.1.le]; field_simp [hg.2.1.ne']) x
  have hv_norm : ∀ ℓ x, ‖v ℓ x‖ = |Real.cos (kS * ⟪a, x⟫_ℝ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1))| :=
    fun ℓ x => by
      dsimp only [v, swaveCosExp]
      rw [inner_zero_left, Real.exp_zero, one_mul, norm_smul, hc, mul_one, Real.norm_eq_abs,
        real_inner_smul_left, sub_eq_add_neg]
  have hv_b : ∀ ℓ x, ‖v ℓ x‖ ≤ 1 := fun ℓ x => by rw [hv_norm]; exact Real.abs_cos_le_one _
  have hv_avg : ∀ x : R3, (1 / ((m : ℝ) + 1)) * ∑ ℓ : Fin (m + 1), ‖v ℓ x‖ ^ (2 * m) =
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := fun x => by
    have hterm : ∀ ℓ : Fin (m + 1),
        ‖v ℓ x‖ ^ (2 * m) =
          Real.cos (kS * ⟪a, x⟫_ℝ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) ^ (2 * m) :=
      fun ℓ => by rw [hv_norm, pow_mul, sq_abs, ← pow_mul]
    simp_rw [hterm]
    exact avg_cos_pow_two_mul_eq_centralBinom m (kS * ⟪a, x⟫_ℝ)
  -- Helper for extracting `∫ (q_m - p_m) cos(κ₁·x + ψ₁) cos(κ₂·x + ψ₂)` for any `ψ₁, ψ₂`:
  have hpair : ∀ ψ₁ ψ₂ : ℝ,
      |∫ x in boxSetND b3 L, (q m x - p m x) *
        (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂))| ≤
      4 * navierExtractConst L lam mu M_q N m ω * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) :=
    fun ψ₁ ψ₂ => by
    let u₁ : R3 → R3 := swaveCosExp b κ₁ 0 ψ₁
    let w : R3 → R3 := swaveCosExp b κ₂ 0 ψ₂
    have hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0 := fun x _ =>
      navierLameOp_swaveCosExp_zero lam mu ω ψ₁ (inner_zero_left b) hκ₁_orth
        (inner_zero_left κ₁) hdisp1 x
    have hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0 := fun x _ =>
      navierLameOp_swaveCosExp_zero lam mu ω ψ₂ (inner_zero_left b) hκ₂_orth
        (inner_zero_left κ₂) hdisp2 x
    have hprod_eq : ∀ x : R3,
        ⟪u₁ x, w x⟫_ℝ = Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂) :=
      fun x => by
        dsimp only [u₁, w, swaveCosExp]
        rw [inner_zero_left, Real.exp_zero, one_mul, one_mul, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]
    have hbd := navier_extract_main_bound hL hg hMq hδ (U₁ := 1) (W := 1)
      (by norm_num) (by norm_num) hm
      hq_c hq_b hp_c hp_b hmatch
      (u₁ := u₁) (w := w)
      (fun d => (swaveCosExp_contDiff b κ₁ 0 ψ₁ d).of_le (by simp))
      hu₁_sol
      (fun d => (swaveCosExp_contDiff b κ₂ 0 ψ₂ d).of_le (by simp))
      hw_sol
      (fun x _ => by
        dsimp only [u₁, swaveCosExp]; rw [inner_zero_left, Real.exp_zero, one_mul, norm_smul, hb,
          mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      (fun x _ => by
        dsimp only [w, swaveCosExp]; rw [inner_zero_left, Real.exp_zero, one_mul, norm_smul, hb,
          mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      (v := v)
      (fun ℓ d => (swaveCosExp_contDiff c (kS • a) 0 _ d).of_le (by simp))
      hv_sol
      (fun ℓ x => by
        dsimp only [v, u₁, swaveCosExp]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm b c, hbc]; ring)
      (fun ℓ x => by
        dsimp only [v, w, swaveCosExp]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm b c, hbc]; ring)
      hv_b hv_avg
      (fun g hg2 hg_c hg_sol hsm => hdata g hg2 hg_c hg_sol hsm w
        (fun d => (swaveCosExp_contDiff b κ₂ 0 ψ₂ d).of_le (by simp)) hw_sol)
    simp_rw [hprod_eq] at hbd
    linarith [hbd]
  -- Combine `cos(κ₁·x + φ) cos(κ₂·x) - cos(κ₁·x + φ - π/2) cos(κ₂·x - π/2) = cos(⟪ξ, x⟫ + φ)`:
  have htrig : ∀ x : R3,
      Real.cos (⟪ξ, x⟫_ℝ + φ) =
        Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0) -
        Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) *
          Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2)) := fun x => by
    rw [← hκ_sum, inner_add_left,
      show ⟪κ₁, x⟫_ℝ + ⟪κ₂, x⟫_ℝ + φ = (⟪κ₁, x⟫_ℝ + φ) + ⟪κ₂, x⟫_ℝ by ring,
      Real.cos_add, add_zero,
      show ⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2) = (⟪κ₁, x⟫_ℝ + φ) - Real.pi / 2 by ring,
      show ⟪κ₂, x⟫_ℝ + -Real.pi / 2 = ⟪κ₂, x⟫_ℝ - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two]
  have hint_eq : (∫ x in boxSetND b3 L, (q m x - p m x) * Real.cos (⟪ξ, x⟫_ℝ + φ)) =
      (∫ x in boxSetND b3 L, (q m x - p m x) *
        (Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0))) -
      (∫ x in boxSetND b3 L, (q m x - p m x) *
        (Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) * Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2)))) := by
    rw [← MeasureTheory.integral_sub
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q m x - p m x) * (Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0)))
        (((hq_c m hm).sub (hp_c m hm)).mul
          ((Real.continuous_cos.comp ((innerSL ℝ κ₁).continuous.add continuous_const)).mul
            (Real.continuous_cos.comp ((innerSL ℝ κ₂).continuous.add continuous_const)))))
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q m x - p m x) *
          (Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) * Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2))))
        (((hq_c m hm).sub (hp_c m hm)).mul
          ((Real.continuous_cos.comp ((innerSL ℝ κ₁).continuous.add continuous_const)).mul
            (Real.continuous_cos.comp ((innerSL ℝ κ₂).continuous.add continuous_const)))))]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [htrig x]; ring
  rw [hint_eq]
  have h1 := hpair φ 0
  have h2 := hpair (φ - Real.pi / 2) (-Real.pi / 2)
  have htri := abs_sub
    (∫ x in boxSetND b3 L, (q m x - p m x) *
      (Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0)))
    (∫ x in boxSetND b3 L, (q m x - p m x) *
      (Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) * Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2))))
  linarith

/-- Geometric & algebraic setup for evanescent shear-wave CGO pairs at any `ξ : R3` and `ω > 0`. -/
private lemma navier_evan_frame_exists {L lam mu ω : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L lam mu ω) (ξ : R3) :
    let γ : ℝ := ‖ξ‖
    ∃ (a c κ₁ κ₂ s₁ s₂ e₁ e₂ : R3),
      ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪a, c⟫_ℝ = 0 ∧
      κ₁ + κ₂ = ξ ∧
      (∀ x : R3, ⟪s₁, x⟫_ℝ + ⟪s₂, x⟫_ℝ = 0) ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ (1 / 2 : ℝ) ≤ |⟪e₁, e₂⟫_ℝ| ∧
      ⟪s₁, e₁⟫_ℝ = 0 ∧ ⟪κ₁, e₁⟫_ℝ = 0 ∧ ⟪s₁, κ₁⟫_ℝ = 0 ∧
      mu * (‖κ₁‖ ^ 2 - ‖s₁‖ ^ 2) = ω ^ 2 ∧
      ⟪s₂, e₂⟫_ℝ = 0 ∧ ⟪κ₂, e₂⟫_ℝ = 0 ∧ ⟪s₂, κ₂⟫_ℝ = 0 ∧
      mu * (‖κ₂‖ ^ 2 - ‖s₂‖ ^ 2) = ω ^ 2 ∧
      ⟪c, e₁⟫_ℝ = 0 ∧ ⟪c, e₂⟫_ℝ = 0 ∧
      (∀ x ∈ closedBox3 L, ⟪s₁, x⟫_ℝ ≤ L * γ ∧ ⟪s₂, x⟫_ℝ ≤ L * γ) := by
  intro γ
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hξ_eq⟩ := exists_orthonormal_frame_3D ξ
  set kS : ℝ := ω / Real.sqrt mu
  have hkS_pos : 0 < kS := div_pos hg.1 (Real.sqrt_pos.mpr hg.2.1)
  have hγ_nn : 0 ≤ γ := norm_nonneg ξ
  set η : ℝ := Real.sqrt ((3 / 4 : ℝ) * γ ^ 2 + kS ^ 2)
  have hη_sq : η ^ 2 = (3 / 4 : ℝ) * γ ^ 2 + kS ^ 2 := Real.sq_sqrt (by positivity)
  set re : ℝ := Real.sqrt (γ ^ 2 + kS ^ 2)
  have hre_pos : 0 < re := Real.sqrt_pos.mpr (by positivity)
  have hre_sq : re ^ 2 = γ ^ 2 + kS ^ 2 := Real.sq_sqrt (by positivity)
  let κ₁ : R3 := (γ / 2) • a + η • b
  let κ₂ : R3 := (γ / 2) • a - η • b
  let s₁ : R3 := γ • c
  let s₂ : R3 := (-γ) • c
  let e₁ : R3 := re⁻¹ • ((-η) • a + (γ / 2) • b)
  let e₂ : R3 := re⁻¹ • (η • a + (γ / 2) • b)
  have hκ_sum : κ₁ + κ₂ = ξ := by
    dsimp only [κ₁, κ₂]
    calc (γ / 2) • a + η • b + ((γ / 2) • a - η • b) = (γ / 2 + γ / 2) • a := by
          rw [add_smul]; abel
      _ = γ • a := by ring_nf
      _ = ξ := hξ_eq.symm
  have hs_sum : ∀ x : R3, ⟪s₁, x⟫_ℝ + ⟪s₂, x⟫_ℝ = 0 := fun x => by
    dsimp only [s₁, s₂]; rw [real_inner_smul_left, real_inner_smul_left]; ring
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      dsimp only [e₁]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hre_pos),
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hab]
      have hnum : (-η) ^ 2 + 2 * (-η * (γ / 2 * 0)) + (γ / 2) ^ 2 = re ^ 2 := by
        linarith only [hη_sq, hre_sq, show (-η) ^ 2 = η ^ 2 by ring,
          show (γ / 2) ^ 2 = (1 / 4 : ℝ) * γ ^ 2 by ring]
      rw [hnum, inv_pow, inv_mul_cancel₀ (pow_pos hre_pos 2).ne']
    nlinarith only [hsq, norm_nonneg e₁]
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      dsimp only [e₂]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hre_pos),
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hab]
      have hnum : η ^ 2 + 2 * (η * (γ / 2 * 0)) + (γ / 2) ^ 2 = re ^ 2 := by
        linarith only [hη_sq, hre_sq, show (γ / 2) ^ 2 = (1 / 4 : ℝ) * γ ^ 2 by ring]
      rw [hnum, inv_pow, inv_mul_cancel₀ (pow_pos hre_pos 2).ne']
    nlinarith only [hsq, norm_nonneg e₂]
  have he₁₂_dot : ⟪e₁, e₂⟫_ℝ = -((1 / 2 : ℝ) * γ ^ 2 + kS ^ 2) / (γ ^ 2 + kS ^ 2) := by
    dsimp only [e₁, e₂]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ha, hb, hab, real_inner_comm a b, hab]
    have hinv : re⁻¹ * re⁻¹ = (γ ^ 2 + kS ^ 2)⁻¹ := by rw [← mul_inv, ← sq, hre_sq]
    have h1 : re⁻¹ * (re⁻¹ * (-η * (η * 1 ^ 2) + -η * (γ / 2 * 0) +
        (γ / 2 * (η * 0) + γ / 2 * (γ / 2 * 1 ^ 2)))) =
        (re⁻¹ * re⁻¹) * (-η ^ 2 + γ ^ 2 / 4) := by ring
    rw [h1, hinv, show -η ^ 2 + γ ^ 2 / 4 = -((1 / 2 : ℝ) * γ ^ 2 + kS ^ 2) by linarith [hη_sq]]
    ring
  have habs_dot : (1 / 2 : ℝ) ≤ |⟪e₁, e₂⟫_ℝ| := by
    have hkS2 : 0 < kS ^ 2 := pow_pos hkS_pos 2
    have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
    rw [he₁₂_dot, abs_div, abs_neg,
      abs_of_pos (by linarith only [hkS2, hγ2] : (0 : ℝ) < (1 / 2) * γ ^ 2 + kS ^ 2),
      abs_of_pos (by linarith only [hkS2, hγ2] : (0 : ℝ) < γ ^ 2 + kS ^ 2),
      le_div_iff₀ (by linarith only [hkS2, hγ2] : (0 : ℝ) < γ ^ 2 + kS ^ 2)]
    linarith only [hkS2, hγ2]
  have hs₁_e₁ : ⟪s₁, e₁⟫_ℝ = 0 := by
    dsimp only [s₁, e₁]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm a c, hac, real_inner_comm b c, hbc]; ring
  have hκ₁_e₁ : ⟪κ₁, e₁⟫_ℝ = 0 := by
    dsimp only [κ₁, e₁]
    rw [real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, hab,
      real_inner_comm a b, hab]; ring
  have hs₁_κ₁ : ⟪s₁, κ₁⟫_ℝ = 0 := by
    dsimp only [s₁, κ₁]
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm a c, hac, real_inner_comm b c, hbc]; ring
  have hdisp1 : mu * (‖κ₁‖ ^ 2 - ‖s₁‖ ^ 2) = ω ^ 2 := by
    have hκ₁_sq : ‖κ₁‖ ^ 2 = γ ^ 2 + kS ^ 2 := by
      dsimp only [κ₁]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hab]
      linarith only [hη_sq, show (γ / 2) ^ 2 + 2 * (γ / 2 * (η * 0)) + η ^ 2 =
        (1 / 4 : ℝ) * γ ^ 2 + η ^ 2 by ring]
    have hs₁_sq : ‖s₁‖ ^ 2 = γ ^ 2 := by
      dsimp only [s₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nn, hc, mul_one]
    rw [hκ₁_sq, hs₁_sq, add_sub_cancel_left]
    dsimp only [kS]; rw [div_pow, Real.sq_sqrt hg.2.1.le]; field_simp [hg.2.1.ne']
  have hs₂_e₂ : ⟪s₂, e₂⟫_ℝ = 0 := by
    dsimp only [s₂, e₂]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm a c, hac, real_inner_comm b c, hbc]; ring
  have hκ₂_e₂ : ⟪κ₂, e₂⟫_ℝ = 0 := by
    dsimp only [κ₂, e₂]
    rw [real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, hab,
      real_inner_comm a b, hab]; ring
  have hs₂_κ₂ : ⟪s₂, κ₂⟫_ℝ = 0 := by
    dsimp only [s₂, κ₂]
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm a c, hac, real_inner_comm b c, hbc]; ring
  have hdisp2 : mu * (‖κ₂‖ ^ 2 - ‖s₂‖ ^ 2) = ω ^ 2 := by
    have hκ₂_sq : ‖κ₂‖ ^ 2 = γ ^ 2 + kS ^ 2 := by
      dsimp only [κ₂]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hab]
      linarith only [hη_sq, show (γ / 2) ^ 2 - 2 * (γ / 2 * (η * 0)) + η ^ 2 =
        (1 / 4 : ℝ) * γ ^ 2 + η ^ 2 by ring]
    have hs₂_sq : ‖s₂‖ ^ 2 = γ ^ 2 := by
      dsimp only [s₂]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hγ_nn, hc, mul_one]
    rw [hκ₂_sq, hs₂_sq, add_sub_cancel_left]
    dsimp only [kS]; rw [div_pow, Real.sq_sqrt hg.2.1.le]; field_simp [hg.2.1.ne']
  have hc_e₁ : ⟪c, e₁⟫_ℝ = 0 := by
    dsimp only [e₁]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm a c, hac, real_inner_comm b c, hbc]; ring
  have hc_e₂ : ⟪c, e₂⟫_ℝ = 0 := by
    dsimp only [e₂]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm a c, hac, real_inner_comm b c, hbc]; ring
  have hcx_le : ∀ x ∈ closedBox3 L, |⟪c, x⟫_ℝ| ≤ L := fun x hx => by
    have hx_norm : ‖x‖ ≤ L := by
      have hsq : ‖x‖ ^ 2 ≤ L ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have hj : ∀ j : Fin 3, x j ^ 2 ≤ (L / 2) ^ 2 := fun j => by
          rcases hx with ⟨c0, hc0, hcx⟩
          have hcj : x j = c0 j := by rw [← hcx, ← sl_inner_b3 j, boxCoordEquiv_inner]
          have h1 : -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
            have := hc0 j trivial; simp only [Set.mem_Icc] at this; rwa [hcj]
          have h2 : |x j| ≤ L / 2 := abs_le.mpr (by constructor <;> linarith only [h1.1, h1.2])
          have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs] at h3
        have h34 : 3 * (L / 2) ^ 2 ≤ L ^ 2 := by
          have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
          linarith only [hL2, show 3 * (L / 2) ^ 2 = (3 / 4 : ℝ) * L ^ 2 by ring]
        linarith only [hj 0, hj 1, hj 2, h34]
      nlinarith only [hsq, norm_nonneg x, hL]
    calc |⟪c, x⟫_ℝ| ≤ ‖c‖ * ‖x‖ := abs_real_inner_le_norm c x
      _ = ‖x‖ := by rw [hc, one_mul]
      _ ≤ L := hx_norm
  refine ⟨a, c, κ₁, κ₂, s₁, s₂, e₁, e₂, ha, hc, hac, hκ_sum, hs_sum, he₁_norm, he₂_norm, habs_dot,
    hs₁_e₁, hκ₁_e₁, hs₁_κ₁, hdisp1, hs₂_e₂, hκ₂_e₂, hs₂_κ₂, hdisp2, hc_e₁, hc_e₂, fun x hx => ?_⟩
  have hcx := abs_le.mp (hcx_le x hx)
  constructor
  · dsimp only [s₁]; rw [real_inner_smul_left]
    calc γ * ⟪c, x⟫_ℝ ≤ γ * L := mul_le_mul_of_nonneg_left hcx.2 hγ_nn
      _ = L * γ := mul_comm _ _
  · dsimp only [s₂]; rw [real_inner_smul_left]
    have h2 : -⟪c, x⟫_ℝ ≤ L := by linarith only [hcx.1]
    calc -γ * ⟪c, x⟫_ℝ = γ * (-⟪c, x⟫_ℝ) := by ring
      _ ≤ γ * L := mul_le_mul_of_nonneg_left h2 hγ_nn
      _ = L * γ := mul_comm _ _

/-- **All-Frequency Evanescent S-Wave Fourier Extraction (`∀ ξ : R3`, `∀ ω > 0`):**
for EVERY `ξ : R3` and EVERY phase `φ : ℝ` (with ZERO restriction on `‖ξ‖` or `ω`),
$$\left|\int_{Q_L} (q_m - p_m)(x)\, \cos(\langle \xi, x\rangle + \varphi)\, dx\right|
  \le 16\, \text{navierExtractConst}(L, \lambda, \mu, M_q, N, m, \omega)\,
      e^{2 L \|\xi\|}\, \delta^{1 / (2m + 3)}!$$ -/
theorem navier_evan_cos_fourier_bound
    {L lam mu ω M_q δ : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hδ : 0 ≤ δ) {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
      (_hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
    (ξ : R3) (φ : ℝ) :
    |∫ x in boxSetND b3 L, (q m x - p m x) * Real.cos (⟪ξ, x⟫_ℝ + φ)| ≤
      16 * navierExtractConst L lam mu M_q N m ω * Real.exp (2 * L * ‖ξ‖) *
        δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by
  obtain ⟨a, c, κ₁, κ₂, s₁, s₂, e₁, e₂, ha, hc, hac, hκ_sum, hs_sum, he₁_norm, he₂_norm, habs_dot,
      hs₁_e₁, hκ₁_e₁, hs₁_κ₁, hdisp1, hs₂_e₂, hκ₂_e₂, hs₂_κ₂, hdisp2, hc_e₁, hc_e₂, hs_bd⟩ :=
    navier_evan_frame_exists hL hg ξ
  set kS : ℝ := ω / Real.sqrt mu
  have hkS_pos : 0 < kS := div_pos hg.1 (Real.sqrt_pos.mpr hg.2.1)
  set γ : ℝ := ‖ξ‖
  have hγ_nn : 0 ≤ γ := norm_nonneg ξ
  -- Auxiliary orthogonal S-wave `v ℓ x = cos(kS ⟪a, x⟫ - π ℓ / (m+1)) • c` (⊥ `e₁, e₂`):
  let v : Fin (m + 1) → R3 → R3 := fun ℓ =>
    swaveCosExp c (kS • a) 0 (-(Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)))
  have hv_sol : ∀ ℓ : Fin (m + 1), ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (v ℓ) x = 0 :=
    fun ℓ x _ => navierLameOp_swaveCosExp_zero lam mu ω _ (inner_zero_left c)
      (by rw [real_inner_smul_left, hac, mul_zero]) (inner_zero_left _)
      (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hkS_pos, ha, mul_one, norm_zero,
          zero_pow (by norm_num), sub_zero]
        dsimp only [kS]; rw [div_pow, Real.sq_sqrt hg.2.1.le]; field_simp [hg.2.1.ne']) x
  have hv_norm : ∀ ℓ x, ‖v ℓ x‖ = |Real.cos (kS * ⟪a, x⟫_ℝ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1))| :=
    fun ℓ x => by
      dsimp only [v, swaveCosExp]
      rw [inner_zero_left, Real.exp_zero, one_mul, norm_smul, hc, mul_one, Real.norm_eq_abs,
        real_inner_smul_left, sub_eq_add_neg]
  have hv_b : ∀ ℓ x, ‖v ℓ x‖ ≤ 1 := fun ℓ x => by rw [hv_norm]; exact Real.abs_cos_le_one _
  have hv_avg : ∀ x : R3, (1 / ((m : ℝ) + 1)) * ∑ ℓ : Fin (m + 1), ‖v ℓ x‖ ^ (2 * m) =
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := fun x => by
    have hterm : ∀ ℓ : Fin (m + 1),
        ‖v ℓ x‖ ^ (2 * m) =
          Real.cos (kS * ⟪a, x⟫_ℝ - Real.pi * (ℓ : ℝ) / ((m : ℝ) + 1)) ^ (2 * m) :=
      fun ℓ => by rw [hv_norm, pow_mul, sq_abs, ← pow_mul]
    simp_rw [hterm]
    exact avg_cos_pow_two_mul_eq_centralBinom m (kS * ⟪a, x⟫_ℝ)
  -- Pair extraction for any phases `ψ₁, ψ₂`:
  have hpair : ∀ ψ₁ ψ₂ : ℝ,
      |∫ x in boxSetND b3 L, (q m x - p m x) *
        (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂))| ≤
      8 * navierExtractConst L lam mu M_q N m ω * Real.exp (2 * L * γ) *
        δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := fun ψ₁ ψ₂ => by
    let u₁ : R3 → R3 := swaveCosExp e₁ κ₁ s₁ ψ₁
    let w : R3 → R3 := swaveCosExp e₂ κ₂ s₂ ψ₂
    have hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0 := fun x _ =>
      navierLameOp_swaveCosExp_zero lam mu ω ψ₁ hs₁_e₁ hκ₁_e₁ hs₁_κ₁ hdisp1 x
    have hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0 := fun x _ =>
      navierLameOp_swaveCosExp_zero lam mu ω ψ₂ hs₂_e₂ hκ₂_e₂ hs₂_κ₂ hdisp2 x
    have hprod_eq : ∀ x : R3, ⟪u₁ x, w x⟫_ℝ =
        ⟪e₁, e₂⟫_ℝ * (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂)) := fun x => by
      dsimp only [u₁, w, swaveCosExp]
      rw [real_inner_smul_left, real_inner_smul_right]
      have hexp : Real.exp ⟪s₁, x⟫_ℝ * Real.exp ⟪s₂, x⟫_ℝ = 1 := by
        rw [← Real.exp_add, hs_sum x, Real.exp_zero]
      calc Real.exp ⟪s₁, x⟫_ℝ * Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) *
            (Real.exp ⟪s₂, x⟫_ℝ * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂) * ⟪e₁, e₂⟫_ℝ)
          = (Real.exp ⟪s₁, x⟫_ℝ * Real.exp ⟪s₂, x⟫_ℝ) * ⟪e₁, e₂⟫_ℝ *
            (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂)) := by ring
        _ = ⟪e₁, e₂⟫_ℝ * (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂)) := by
            rw [hexp, one_mul]
    have hbd := navier_extract_main_bound hL hg hMq hδ
      (U₁ := Real.exp (L * γ)) (W := Real.exp (L * γ)) (by positivity) (by positivity) hm
      hq_c hq_b hp_c hp_b hmatch
      (u₁ := u₁) (w := w)
      (fun d => (swaveCosExp_contDiff e₁ κ₁ s₁ ψ₁ d).of_le (by simp))
      hu₁_sol
      (fun d => (swaveCosExp_contDiff e₂ κ₂ s₂ ψ₂ d).of_le (by simp))
      hw_sol
      (fun x hx => by
        dsimp only [u₁, swaveCosExp]
        rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp ⟪s₁, x⟫_ℝ * |Real.cos (⟪κ₁, x⟫_ℝ + ψ₁)|
            ≤ Real.exp (L * γ) * 1 :=
              mul_le_mul (Real.exp_le_exp.mpr (hs_bd x hx).1) (Real.abs_cos_le_one _)
                (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (L * γ) := mul_one _)
      (fun x hx => by
        dsimp only [w, swaveCosExp]
        rw [norm_smul, he₂_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp ⟪s₂, x⟫_ℝ * |Real.cos (⟪κ₂, x⟫_ℝ + ψ₂)|
            ≤ Real.exp (L * γ) * 1 :=
              mul_le_mul (Real.exp_le_exp.mpr (hs_bd x hx).2) (Real.abs_cos_le_one _)
                (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (L * γ) := mul_one _)
      (v := v)
      (fun ℓ d => (swaveCosExp_contDiff c (kS • a) 0 _ d).of_le (by simp))
      hv_sol
      (fun ℓ x => by
        dsimp only [v, u₁, swaveCosExp]
        rw [real_inner_smul_left, real_inner_smul_right, hc_e₁]; ring)
      (fun ℓ x => by
        dsimp only [v, w, swaveCosExp]
        rw [real_inner_smul_left, real_inner_smul_right, hc_e₂]; ring)
      hv_b hv_avg
      (fun g hg2 hg_c hg_sol hsm => hdata g hg2 hg_c hg_sol hsm w
        (fun d => (swaveCosExp_contDiff e₂ κ₂ s₂ ψ₂ d).of_le (by simp)) hw_sol)
    have hfactor : (∫ x in boxSetND b3 L, (q m x - p m x) * ⟪u₁ x, w x⟫_ℝ) =
        ⟪e₁, e₂⟫_ℝ * (∫ x in boxSetND b3 L, (q m x - p m x) *
          (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂))) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [hprod_eq x]; ring
    rw [hfactor, abs_mul] at hbd
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (L * γ) := Real.one_le_exp (by positivity)
    have hsq_exp : (Real.exp (L * γ) + 1) * (Real.exp (L * γ) + 1) ≤ 4 * Real.exp (2 * L * γ) := by
      have h2e : Real.exp (L * γ) + 1 ≤ 2 * Real.exp (L * γ) := by linarith
      have hmul := mul_le_mul h2e h2e (by positivity) (by positivity)
      have hexp2 : Real.exp (L * γ) * Real.exp (L * γ) = Real.exp (2 * L * γ) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hhalf : (1 / 2 : ℝ) * |∫ x in boxSetND b3 L, (q m x - p m x) *
          (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂))| ≤
        |⟪e₁, e₂⟫_ℝ| * |∫ x in boxSetND b3 L, (q m x - p m x) *
          (Real.cos (⟪κ₁, x⟫_ℝ + ψ₁) * Real.cos (⟪κ₂, x⟫_ℝ + ψ₂))| :=
      mul_le_mul_of_nonneg_right habs_dot (abs_nonneg _)
    have hCext_nn := (navierExtractConst_pos hL hg.2.1 hg.2.2.1 hMq N m hg.1.le).le
    have hδp_nn : 0 ≤ δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := Real.rpow_nonneg hδ _
    have hupper : navierExtractConst L lam mu M_q N m ω * (Real.exp (L * γ) + 1) *
        (Real.exp (L * γ) + 1) * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) ≤
        4 * navierExtractConst L lam mu M_q N m ω * Real.exp (2 * L * γ) *
          δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_exp hCext_nn
      have h2 := mul_le_mul_of_nonneg_right h1 hδp_nn
      have hL1 : navierExtractConst L lam mu M_q N m ω * (Real.exp (L * γ) + 1) *
          (Real.exp (L * γ) + 1) * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) =
          navierExtractConst L lam mu M_q N m ω *
            ((Real.exp (L * γ) + 1) * (Real.exp (L * γ) + 1)) *
            δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by ring
      have hR1 : navierExtractConst L lam mu M_q N m ω * (4 * Real.exp (2 * L * γ)) *
          δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) =
          4 * navierExtractConst L lam mu M_q N m ω * Real.exp (2 * L * γ) *
            δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by ring
      linarith only [h2, hL1, hR1]
    linarith only [hhalf, hbd, hupper]
  -- Combine `(φ, 0)` and `(φ - π/2, -π/2)` exactly as in the propagating case!
  have htrig : ∀ x : R3,
      Real.cos (⟪ξ, x⟫_ℝ + φ) =
        Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0) -
        Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) *
          Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2)) := fun x => by
    rw [← hκ_sum, inner_add_left,
      show ⟪κ₁, x⟫_ℝ + ⟪κ₂, x⟫_ℝ + φ = (⟪κ₁, x⟫_ℝ + φ) + ⟪κ₂, x⟫_ℝ by ring,
      Real.cos_add, add_zero,
      show ⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2) = (⟪κ₁, x⟫_ℝ + φ) - Real.pi / 2 by ring,
      show ⟪κ₂, x⟫_ℝ + -Real.pi / 2 = ⟪κ₂, x⟫_ℝ - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two]
  have hint_eq : (∫ x in boxSetND b3 L, (q m x - p m x) * Real.cos (⟪ξ, x⟫_ℝ + φ)) =
      (∫ x in boxSetND b3 L, (q m x - p m x) *
        (Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0))) -
      (∫ x in boxSetND b3 L, (q m x - p m x) *
        (Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) * Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2)))) := by
    rw [← MeasureTheory.integral_sub
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q m x - p m x) * (Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0)))
        (((hq_c m hm).sub (hp_c m hm)).mul
          ((Real.continuous_cos.comp ((innerSL ℝ κ₁).continuous.add continuous_const)).mul
            (Real.continuous_cos.comp ((innerSL ℝ κ₂).continuous.add continuous_const)))))
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q m x - p m x) *
          (Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) * Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2))))
        (((hq_c m hm).sub (hp_c m hm)).mul
          ((Real.continuous_cos.comp ((innerSL ℝ κ₁).continuous.add continuous_const)).mul
            (Real.continuous_cos.comp ((innerSL ℝ κ₂).continuous.add continuous_const)))))]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [htrig x]; ring
  rw [hint_eq]
  have h1 := hpair φ 0
  have h2 := hpair (φ - Real.pi / 2) (-Real.pi / 2)
  have htri := abs_sub
    (∫ x in boxSetND b3 L, (q m x - p m x) *
      (Real.cos (⟪κ₁, x⟫_ℝ + φ) * Real.cos (⟪κ₂, x⟫_ℝ + 0)))
    (∫ x in boxSetND b3 L, (q m x - p m x) *
      (Real.cos (⟪κ₁, x⟫_ℝ + (φ - Real.pi / 2)) * Real.cos (⟪κ₂, x⟫_ℝ + (-Real.pi / 2))))
  linarith

/-! ### Section 9: 4-Mode Cosine Decomposition & All 5 Headline Theorems -/

/-- Exact 4-mode cosine-product decomposition of `mixBasisCoeff L ![true, true, true] W n`:
if `|∫ W(x) cos(⟪ξ, x⟫ + φ) dx| ≤ E` for all `ξ` of norm `√(mixBasisEig3D L ![true, true, true] n)`
and all `φ : ℝ`, then `|mixBasisCoeff L ![true, true, true] W n| ≤ √(2 / L) ^ 3 * E`! -/
lemma abs_mixBasisCoeff_allCos_le {L E : ℝ} (hL : 0 < L) (_hE : 0 ≤ E)
    {W : R3 → ℝ} (hW : Continuous W) (n : Fin 3 → ℕ)
    (hfourier : ∀ (ξ : R3) (φ : ℝ),
      ‖ξ‖ = Real.sqrt (mixBasisEig3D L ![true, true, true] n) →
      |∫ x in boxSetND b3 L, W x * Real.cos (⟪ξ, x⟫_ℝ + φ)| ≤ E) :
    |mixBasisCoeff L ![true, true, true] W n| ≤ Real.sqrt (2 / L) ^ 3 * E := by
  set α : Fin 3 → ℝ := fun j => Real.pi * (n j : ℝ) / L
  set wprod : ℝ := ∏ j : Fin 3, Real.sqrt (neuWeight (n j) / L)
  have hw_abs : |wprod| ≤ Real.sqrt (2 / L) ^ 3 := by
    dsimp only [wprod]
    rw [Fin.prod_univ_three, abs_mul, abs_mul]
    have h1 : ∀ k : ℕ, |Real.sqrt (neuWeight k / L)| ≤ Real.sqrt (2 / L) := fun k => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two k) hL.le)
    have h0 := h1 (n 0); have h1' := h1 (n 1); have h2 := h1 (n 2)
    have hsq := mul_le_mul h0 h1' (abs_nonneg _) (Real.sqrt_nonneg _)
    have hcb := mul_le_mul hsq h2 (abs_nonneg _) (by positivity)
    linarith [show Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) =
      Real.sqrt (2 / L) ^ 3 by ring]
  -- Define the 4 sign combinations `(s₁, s₂) ∈ {±1}²`:
  let ξpp : R3 := WithLp.toLp 2 ![α 0, α 1, α 2]
  let ξpm : R3 := WithLp.toLp 2 ![α 0, α 1, -α 2]
  let ξmp : R3 := WithLp.toLp 2 ![α 0, -α 1, α 2]
  let ξmm : R3 := WithLp.toLp 2 ![α 0, -α 1, -α 2]
  let φpp : ℝ := (L / 2) * (α 0 + α 1 + α 2)
  let φpm : ℝ := (L / 2) * (α 0 + α 1 - α 2)
  let φmp : ℝ := (L / 2) * (α 0 - α 1 + α 2)
  let φmm : ℝ := (L / 2) * (α 0 - α 1 - α 2)
  have heig_eq : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = mixBasisEig3D L ![true, true, true] n := by
    unfold mixBasisEig3D; rw [Fin.sum_univ_three]; simp [α]
  have hnorm_eq : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      ‖(WithLp.toLp 2 ![α 0, s₁ * α 1, s₂ * α 2] : R3)‖ =
        Real.sqrt (mixBasisEig3D L ![true, true, true] n) := fun s₁ s₂ hs₁ hs₂ => by
    have hsq : ‖(WithLp.toLp 2 ![α 0, s₁ * α 1, s₂ * α 2] : R3)‖ ^ 2 =
        mixBasisEig3D L ![true, true, true] n := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ← heig_eq]
      nlinarith [hs₁, hs₂]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hnorm_pp : ‖ξpp‖ = Real.sqrt (mixBasisEig3D L ![true, true, true] n) := by
    simpa [ξpp] using hnorm_eq 1 1 (by norm_num) (by norm_num)
  have hnorm_pm : ‖ξpm‖ = Real.sqrt (mixBasisEig3D L ![true, true, true] n) := by
    simpa [ξpm] using hnorm_eq 1 (-1) (by norm_num) (by norm_num)
  have hnorm_mp : ‖ξmp‖ = Real.sqrt (mixBasisEig3D L ![true, true, true] n) := by
    simpa [ξmp] using hnorm_eq (-1) 1 (by norm_num) (by norm_num)
  have hnorm_mm : ‖ξmm‖ = Real.sqrt (mixBasisEig3D L ![true, true, true] n) := by
    simpa [ξmm] using hnorm_eq (-1) (-1) (by norm_num) (by norm_num)
  -- Pointwise 4-mode product-to-sum identity:
  have hpt : ∀ x : R3,
      mixBasis3D L ![true, true, true] n x =
        (wprod / 4) * (Real.cos (⟪ξpp, x⟫_ℝ + φpp) + Real.cos (⟪ξpm, x⟫_ℝ + φpm) +
          Real.cos (⟪ξmp, x⟫_ℝ + φmp) + Real.cos (⟪ξmm, x⟫_ℝ + φmm)) := fun x => by
    have hmb : mixBasis3D L ![true, true, true] n x =
        wprod * (Real.cos (α 0 * (x 0 + L / 2)) * Real.cos (α 1 * (x 1 + L / 2)) *
          Real.cos (α 2 * (x 2 + L / 2))) := by
      unfold mixBasis3D
      rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mixBasis1D, neuCos1D,
        ↓reduceIte]
      dsimp only [wprod, α]
      rw [Fin.prod_univ_three]
      have harg : ∀ j : Fin 3, Real.pi * (n j : ℝ) * (x j + L / 2) / L =
          Real.pi * (n j : ℝ) / L * (x j + L / 2) := fun j => by ring
      simp_rw [harg]; ring
    rw [hmb]
    set A := α 0 * (x 0 + L / 2)
    set B := α 1 * (x 1 + L / 2)
    set C := α 2 * (x 2 + L / 2)
    have hpp : ⟪ξpp, x⟫_ℝ + φpp = A + B + C := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, ξpp, φpp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, A, B, C]; ring
    have hpm : ⟪ξpm, x⟫_ℝ + φpm = A + B - C := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, ξpm, φpm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, A, B, C]; ring
    have hmp : ⟪ξmp, x⟫_ℝ + φmp = A - B + C := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, ξmp, φmp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, A, B, C]; ring
    have hmm : ⟪ξmm, x⟫_ℝ + φmm = A - B - C := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, ξmm, φmm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, A, B, C]; ring
    rw [hpp, hpm, hmp, hmm, Real.cos_add (A + B) C, Real.cos_sub (A + B) C,
      Real.cos_add (A - B) C, Real.cos_sub (A - B) C, Real.cos_add A B, Real.cos_sub A B]
    ring
  have hint_cos : ∀ (ξ : R3) (φ : ℝ),
      IntegrableOn (fun x => W x * Real.cos (⟪ξ, x⟫_ℝ + φ)) (boxSetND b3 L) volume := fun ξ φ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (f := fun x => W x * Real.cos (⟪ξ, x⟫_ℝ + φ))
      (hW.mul (Real.continuous_cos.comp ((innerSL ℝ ξ).continuous.add continuous_const)))
  have hcoeff_eq : mixBasisCoeff L ![true, true, true] W n =
      (wprod / 4) *
        ((∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp)) +
         (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm)) +
         (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmp, x⟫_ℝ + φmp)) +
         (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmm, x⟫_ℝ + φmm))) := by
    unfold mixBasisCoeff
    have h12 : IntegrableOn (fun x => W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp) +
        W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm)) (boxSetND b3 L) volume :=
      (hint_cos ξpp φpp).add (hint_cos ξpm φpm)
    have h123 : IntegrableOn (fun x => (W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp) +
        W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm)) + W x * Real.cos (⟪ξmp, x⟫_ℝ + φmp))
        (boxSetND b3 L) volume := h12.add (hint_cos ξmp φmp)
    rw [← MeasureTheory.integral_add (hint_cos ξpp φpp) (hint_cos ξpm φpm),
      ← MeasureTheory.integral_add h12 (hint_cos ξmp φmp),
      ← MeasureTheory.integral_add h123 (hint_cos ξmm φmm),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [hpt x]; ring
  rw [hcoeff_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hsum4 : |(∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp)) +
        (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm)) +
        (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmp, x⟫_ℝ + φmp)) +
        (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmm, x⟫_ℝ + φmm))| ≤ 4 * E := by
    have h1 := hfourier ξpp φpp hnorm_pp
    have h2 := hfourier ξpm φpm hnorm_pm
    have h3 := hfourier ξmp φmp hnorm_mp
    have h4 := hfourier ξmm φmm hnorm_mm
    have ht1 := abs_add_le
      ((∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp)) +
       (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm)) +
       (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmp, x⟫_ℝ + φmp)))
      (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmm, x⟫_ℝ + φmm))
    have ht2 := abs_add_le
      ((∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp)) +
       (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm)))
      (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξmp, x⟫_ℝ + φmp))
    have ht3 := abs_add_le
      (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpp, x⟫_ℝ + φpp))
      (∫ x in boxSetND b3 L, W x * Real.cos (⟪ξpm, x⟫_ℝ + φpm))
    linarith
  calc (|wprod| / 4) * _ ≤ (Real.sqrt (2 / L) ^ 3 / 4) * (4 * E) :=
        mul_le_mul (div_le_div_of_nonneg_right hw_abs (by norm_num)) hsum4 (abs_nonneg _)
          (by positivity)
    _ = Real.sqrt (2 / L) ^ 3 * E := by ring

/-- Trivial Cauchy–Schwarz bound on `|∫_{Q_L} (q_m - p_m) φ| ≤ 2 M_q √(L^3) ‖embH1 φ‖`. -/
private lemma abs_boxIntegral_triv_H1 {L M_W : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤ M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
  have hinner : ∫ x in boxSetND b3 L, W x * φ x =
      ⟪(memLp_two_μBox3_of_continuous L hW).toLp W, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hW).coeFn_toLp,
      h1ValLp_embH1_coeFn L hL φ hφ] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hW_lp : ‖(memLp_two_μBox3_of_continuous L hW).toLp W‖ ≤ M_W * Real.sqrt (L ^ 3) := by
    have hsq : ‖(memLp_two_μBox3_of_continuous L hW).toLp W‖ ^ 2 ≤
        (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have h1 : ∫ x in boxSetND b3 L, inner ℝ ((memLp_two_μBox3_of_continuous L hW).toLp W x)
            ((memLp_two_μBox3_of_continuous L hW).toLp W x) =
          ∫ x in boxSetND b3 L, W x ^ 2 := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L hW).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [h1]
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2))
        (integrableOn_boxSetND_of_continuousR b3 L (f := fun _ => M_W ^ 2) continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have h2 := pow_le_pow_left₀ (abs_nonneg _) (hW_b x (boxSetND_subset_closedBox3 L hx)) 2
        rwa [sq_abs] at h2
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity), mul_pow,
          Real.sq_sqrt (by positivity)]; ring
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  have hval_le : ‖h1ValLp L (embH1 L hL φ hφ)‖ ≤ ‖embH1 L hL φ hφ‖ := by
    have h1 := h1_norm_sq_eq L (embH1 L hL φ hφ)
    have h2 : 0 ≤ h1GradNormSq L (embH1 L hL φ hφ) := sq_nonneg _
    unfold h1ValNormSq at h1
    nlinarith [norm_nonneg (h1ValLp L (embH1 L hL φ hφ)), norm_nonneg (embH1 L hL φ hφ)]
  exact mul_le_mul hW_lp hval_le (norm_nonneg _) (by positivity)

/-- Elementary exponential decay vs polynomial growth:
`x^k * exp(-c * x) ≤ (k / c)^k` (`x ≥ 0, c > 0`).
In particular `x^p * exp(-c * x) ≤ (p + 1)^(p + 1) / (c^(p + 1) * x)` for `x > 0`! -/
private lemma pow_mul_exp_neg_le_div {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (p : ℕ) :
    x ^ p * Real.exp (-(c * x)) ≤ (((p + 1 : ℕ) : ℝ) / c) ^ (p + 1) / x := by
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have h1 : (c * x / ((p + 1 : ℕ) : ℝ)) ^ (p + 1) ≤ Real.exp (c * x) := by
    have hbase : c * x / ((p + 1 : ℕ) : ℝ) ≤ Real.exp (c * x / ((p + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (c * x / ((p + 1 : ℕ) : ℝ))]
    calc (c * x / ((p + 1 : ℕ) : ℝ)) ^ (p + 1)
        ≤ Real.exp (c * x / ((p + 1 : ℕ) : ℝ)) ^ (p + 1) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (((p + 1 : ℕ) : ℝ) * (c * x / ((p + 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (c * x) := by congr 1; field_simp [hp1_pos.ne']
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hx]
  have hmul :=
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ (((p + 1 : ℕ) : ℝ) / c) ^ (p + 1) by positivity)
  have hsimp : (((p + 1 : ℕ) : ℝ) / c) ^ (p + 1) * (c * x / ((p + 1 : ℕ) : ℝ)) ^ (p + 1) =
      x ^ (p + 1) := by
    rw [← mul_pow]; congr 1; field_simp [hc.ne', hp1_pos.ne']
  rw [hsimp, pow_succ] at hmul
  linarith

/-! #### Headline Theorem 1: Propagating Increasing Stability (`O(ω⁻¹)`, Zero-`C¹`) -/

/-- **HEADLINE THEOREM 1 (Zero-`C¹` High-Frequency Propagating Increasing Stability for 3D
Nonlinear Isotropic Navier–Lamé Elasticity):**
For ANY strongly elliptic Lamé parameters (`μ > 0`, `λ + 2μ > 0`, arbitrary Poisson ratio
`ν ∈ (-1, 1/2)`), ANY polynomial degree `N ≥ 1`, and ANY `m ∈ Finset.Icc 1 N`, there exist
explicit constants `C₁, C₂ > 0` (independent of `ω, δ, q, p, φ`) such that for EVERY spectral-gap
frequency `ω > 0`, EVERY data discrepancy `δ ≥ 0`, EVERY pair of continuous nonlinearities `q, p`
bounded by `M_q` and matching below order `m` (vacuous at `m = 1`), and EVERY `φ ∈ C¹` vanishing
on `∂Q_L`:
$$\left|\int_{Q_L} (q_m(x) - p_m(x))\, \varphi(x)\, dx\right|
  \le \Bigl(C_1 (1 + \omega)^4\, \delta^{1/(2m+3)} +
  \frac{C_2}{\omega}\Bigr)\|\varphi\|_{H^1(Q_L)}.$$ -/
theorem nonlinear_navier_lame_propagating_increasing_stability_3D
    {L lam mu M_q : ℝ} (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (ω δ : ℝ) (hg : IsNavierLameSpectralGap L lam mu ω) (_hδ : 0 ≤ δ)
        (q p : ℕ → R3 → ℝ)
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
        (_hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
        (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
          (hg_c : Continuous g)
          (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
          (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
          (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
          (_hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
          |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
            weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q m x - p m x) * φ x| ≤
          (C₁ * (1 + ω) ^ 4 * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) + C₂ / ω) *
            ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C_ext, hCext_pos, hCext⟩ := exists_navierExtractConst_poly hL hmu hl2m hMq N m
  set κ : ℝ := 2 * L / (Real.pi * Real.sqrt 3 * Real.sqrt mu)
  have hκ_pos : 0 < κ := by positivity
  set C₁ : ℝ := 8 * Real.sqrt (2 / L) ^ 3 * C_ext * (κ ^ 2 + 1)
  set C₂ : ℝ := (2 * M_q * Real.sqrt (L ^ 3) + 1) * (2 / κ + 2 * L / (Real.pi * κ))
  refine ⟨C₁, C₂, by positivity, by positivity,
    fun ω δ hg hδ q p hq_c hq_b hp_c hp_b hmatch hdata φ hφ hφ_bdry => ?_⟩
  have hω_pos : 0 < ω := hg.1
  have hW_c : Continuous (fun x => q m x - p m x) := (hq_c m hm).sub (hp_c m hm)
  have hW_b : ∀ x ∈ closedBox3 L, |q m x - p m x| ≤ 2 * M_q := fun x hx => by
    have := abs_sub (q m x) (p m x); linarith [hq_b m hm x hx, hp_b m hm x hx]
  set Rω : ℝ := κ * ω
  have hRω_pos : 0 < Rω := by positivity
  by_cases hRω_lt : Rω < 2
  · -- Low-frequency fallback (`ω < 2 / κ`, so `2 M_q √(L^3) ≤ C₂ / ω`):
    have htriv := abs_boxIntegral_triv_H1 hL (by positivity) hW_c hW_b hφ
    refine htriv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : 1 ≤ (2 / κ) / ω := by
      rw [one_le_div hω_pos, le_div_iff₀ hκ_pos]; linarith
    have h2 : 2 * M_q * Real.sqrt (L ^ 3) ≤ C₂ / ω := by
      have hC_ge : (2 * M_q * Real.sqrt (L ^ 3)) * (2 / κ) ≤ C₂ := by
        dsimp only [C₂]
        exact mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity))
          (by positivity) (by positivity)
      calc 2 * M_q * Real.sqrt (L ^ 3) = (2 * M_q * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
        _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * ((2 / κ) / ω) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (2 / κ)) / ω := by ring
        _ ≤ C₂ / ω := div_le_div_of_nonneg_right hC_ge hω_pos.le
    have hpos1 : 0 ≤ C₁ * (1 + ω) ^ 4 * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hδ _)
    linarith
  · -- High-frequency propagating regime (`2 ≤ Rω`):
    push Not at hRω_lt
    set M : ℕ := Nat.floor Rω
    have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by
      have h1 : (2 : ℕ) ≤ M := Nat.le_floor (by exact_mod_cast hRω_lt)
      exact_mod_cast h1
    have hM1 : 1 ≤ M := by
      have : (2 : ℕ) ≤ M := Nat.le_floor (by exact_mod_cast hRω_lt)
      omega
    have hM_le : (M : ℝ) ≤ Rω := Nat.floor_le hRω_pos.le
    have hM_ge_half : Rω / 2 ≤ (M : ℝ) := by
      have h1 := Nat.lt_floor_add_one Rω
      linarith
    set E_low : ℝ := 8 * Real.sqrt (2 / L) ^ 3 * navierExtractConst L lam mu M_q N m ω *
      δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3))
    have hElow_nn : 0 ≤ E_low :=
      mul_nonneg (mul_nonneg (by positivity)
        (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le)
        (Real.rpow_nonneg hδ _)
    have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) →
        |mixBasisCoeff L ![true, true, true] (fun x => q m x - p m x) n| ≤ E_low := fun n hn => by
      have heig_le :
          Real.sqrt (mixBasisEig3D L ![true, true, true] n) ≤ 2 * (ω / Real.sqrt mu) := by
        have hsq : mixBasisEig3D L ![true, true, true] n ≤ (2 * (ω / Real.sqrt mu)) ^ 2 := by
          unfold mixBasisEig3D; rw [Fin.sum_univ_three]
          have hj : ∀ j : Fin 3, (Real.pi * (n j : ℝ) / L) ^ 2 ≤ (Real.pi * (M : ℝ) / L) ^ 2 :=
            fun j => pow_le_pow_left₀ (by positivity) (by
              have hlt : (n j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hn j).le
              gcongr) 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
          have hsum3 : (Real.pi * (n 0 : ℝ) / L) ^ 2 + (Real.pi * (n 1 : ℝ) / L) ^ 2 +
              (Real.pi * (n 2 : ℝ) / L) ^ 2 ≤ 3 * (Real.pi * (M : ℝ) / L) ^ 2 := by
            linarith [hj 0, hj 1, hj 2]
          have hM_sq : 3 * (Real.pi * (M : ℝ) / L) ^ 2 ≤ 3 * (Real.pi * Rω / L) ^ 2 := by gcongr
          have hR_eq : 3 * (Real.pi * Rω / L) ^ 2 = (2 * (ω / Real.sqrt mu)) ^ 2 := by
            dsimp only [Rω, κ]
            have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            have hmu_ne : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
            have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
            field_simp [hL.ne', Real.pi_ne_zero, h3_ne, hmu_ne]
            nlinarith [hrt3]
          linarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      refine (abs_mixBasisCoeff_allCos_le hL
        (E := 8 * navierExtractConst L lam mu M_q N m ω * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)))
        (mul_nonneg (mul_nonneg (by norm_num)
          (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le)
          (Real.rpow_nonneg hδ _)) hW_c n fun ξ φ hξ => ?_).trans_eq (by dsimp only [E_low]; ring)
      exact navier_prop_cos_fourier_bound hL hg hMq hδ hm hq_c hq_b hp_c hp_b hmatch hdata ξ
        (hξ.le.trans heig_le) φ
    have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound hL (by positivity) hElow_nn
      ![true, true, true] hW_c hW_b M hM1 hlow hφ hφ_bdry
    refine hbox.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    -- Low-mode term: `E_low * √(M^3) ≤ C₁ * (1 + ω)^4 * δ^{1/(2m+3)}`
    have hsqrtM3 : Real.sqrt ((M : ℝ) ^ 3) ≤ (κ ^ 2 + 1) * (1 + ω) ^ 2 := by
      have h1 : (M : ℝ) ^ 3 ≤ ((κ ^ 2 + 1) * (1 + ω) ^ 2) ^ 2 := by
        have hM4 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ (M : ℝ) := by linarith
          calc (M : ℝ) ^ 3 = (M : ℝ) ^ 3 * 1 := (mul_one _).symm
            _ ≤ (M : ℝ) ^ 3 * (M : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (M : ℝ) ^ 4 := by ring
        have hR4 : (M : ℝ) ^ 4 ≤ Rω ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 4
        have hR_le : Rω ^ 2 ≤ (κ ^ 2 + 1) * (1 + ω) ^ 2 := by
          dsimp only [Rω]
          have hω2 : ω ^ 2 ≤ (1 + ω) ^ 2 := pow_le_pow_left₀ hω_pos.le (by linarith) 2
          nlinarith [sq_nonneg κ, sq_nonneg (1 + ω)]
        have hsq := pow_le_pow_left₀ (sq_nonneg Rω) hR_le 2
        calc (M : ℝ) ^ 3 ≤ Rω ^ 4 := hM4.trans hR4
          _ = (Rω ^ 2) ^ 2 := by ring
          _ ≤ ((κ ^ 2 + 1) * (1 + ω) ^ 2) ^ 2 := hsq
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hlow_tot : E_low * Real.sqrt ((M : ℝ) ^ 3) ≤
        C₁ * (1 + ω) ^ 4 * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by
      have hCe := hCext ω hω_pos.le
      have hE_le : E_low ≤ 8 * Real.sqrt (2 / L) ^ 3 * (C_ext * (1 + ω) ^ 2) *
          δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by
        dsimp only [E_low]; have hδp := Real.rpow_nonneg hδ ((1 : ℝ) / (2 * (m : ℝ) + 3)); gcongr
      calc E_low * Real.sqrt ((M : ℝ) ^ 3)
          ≤ (8 * Real.sqrt (2 / L) ^ 3 * (C_ext * (1 + ω) ^ 2) *
              δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3))) * ((κ ^ 2 + 1) * (1 + ω) ^ 2) :=
            mul_le_mul hE_le hsqrtM3 (Real.sqrt_nonneg _) (by positivity)
        _ = C₁ * (1 + ω) ^ 4 * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) := by dsimp only [C₁]; ring
    -- High-mode tail: `(L / (π M)) * (2 M_q) * √(L^3) ≤ C₂ / ω`
    have htail_tot : (L / (Real.pi * (M : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3) ≤ C₂ / ω := by
      have hM_inv : L / (Real.pi * (M : ℝ)) ≤ (2 * L / (Real.pi * κ)) / ω := by
        have h1 : (Real.pi * κ / 2) * ω ≤ Real.pi * (M : ℝ) := by
          dsimp only [Rω] at hM_ge_half; nlinarith [Real.pi_pos]
        rw [div_le_div_iff₀ (by positivity) hω_pos]
        have h2 : L * ω ≤ (2 * L / (Real.pi * κ)) * (Real.pi * (M : ℝ)) := by
          have h3 : (2 * L / (Real.pi * κ)) * ((Real.pi * κ / 2) * ω) = L * ω := by
            field_simp [Real.pi_ne_zero, hκ_pos.ne']
          have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L / (Real.pi * κ))
          linarith
        exact h2
      have hcoef_le : (2 * M_q * Real.sqrt (L ^ 3)) * (2 * L / (Real.pi * κ)) ≤ C₂ := by
        dsimp only [C₂]
        exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
          (by positivity) (by positivity)
      calc (L / (Real.pi * (M : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3)
          = (2 * M_q * Real.sqrt (L ^ 3)) * (L / (Real.pi * (M : ℝ))) := by ring
        _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * ((2 * L / (Real.pi * κ)) / ω) :=
            mul_le_mul_of_nonneg_left hM_inv (by positivity)
        _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (2 * L / (Real.pi * κ))) / ω := by ring
        _ ≤ C₂ / ω := div_le_div_of_nonneg_right hcoef_le hω_pos.le
    linarith

/-! #### Headline Theorem 2: All-Frequency Single-Log Evanescent Stability (Zero-`C¹`) -/

/-- **HEADLINE THEOREM 2 (Zero-`C¹` All-Frequency Single-Logarithmic Stability for 3D
Nonlinear Isotropic Navier–Lamé Elasticity):**
For ANY strongly elliptic Lamé parameters (`μ > 0`, `λ + 2μ > 0`), ANY polynomial degree `N ≥ 1`,
and ANY `m ∈ Finset.Icc 1 N`, there exists an explicit constant `C > 0` such that for EVERY
spectral-gap frequency `ω > 0`, EVERY `0 < δ ≤ 1 / e`, EVERY pair of continuous `q, p` matching
below order `m`, and EVERY `φ ∈ C¹` vanishing on `∂Q_L`:
$$\left|\int_{Q_L} (q_m(x) - p_m(x))\, \varphi(x)\, dx\right|
  \le \frac{C (1 + \omega)^2}{\log(1/\delta)}\, \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem nonlinear_navier_lame_evanescent_log_stability_3D
    {L lam mu M_q : ℝ} (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω δ : ℝ) (hg : IsNavierLameSpectralGap L lam mu ω)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / Real.exp 1)
        (q p : ℕ → R3 → ℝ)
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
        (_hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
        (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
          (hg_c : Continuous g)
          (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
          (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
          (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
          (_hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
          |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
            weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q m x - p m x) * φ x| ≤
          (C * (1 + ω) ^ 2 / Real.log (1 / δ)) * ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C_ext, hCext_pos, hCext⟩ := exists_navierExtractConst_poly hL hmu hl2m hMq N m
  set denom : ℝ := 2 * (m : ℝ) + 3
  have hden_pos : 0 < denom := by positivity
  set α : ℝ := 1 / (4 * denom * Real.pi * Real.sqrt 3)
  have hα_pos : 0 < α := by positivity
  set c_dec : ℝ := 1 / (2 * denom)
  have hcdec_pos : 0 < c_dec := by positivity
  set C_low : ℝ := 16 * Real.sqrt (2 / L) ^ 3 * C_ext * α ^ 2 * (((3 : ℕ) : ℝ) / c_dec) ^ 3
  set C_tail : ℝ := (2 * M_q * Real.sqrt (L ^ 3) + 1) * (2 / α + 2 * L / (Real.pi * α))
  set C : ℝ := C_low + C_tail
  refine ⟨C, by positivity,
    fun ω δ hg hδ_pos hδ_le q p hq_c hq_b hp_c hp_b hmatch hdata φ hφ hφ_bdry => ?_⟩
  have hω_pos : 0 < ω := hg.1
  have h1ω2 : 1 ≤ (1 + ω) ^ 2 := by nlinarith
  set s : ℝ := Real.log (1 / δ)
  have hs_ge1 : 1 ≤ s := by
    dsimp only [s]
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have h2 := (le_div_iff₀ (Real.exp_pos 1)).mp hδ_le
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hs_pos : 0 < s := by linarith
  have hW_c : Continuous (fun x => q m x - p m x) := (hq_c m hm).sub (hp_c m hm)
  have hW_b : ∀ x ∈ closedBox3 L, |q m x - p m x| ≤ 2 * M_q := fun x hx => by
    have := abs_sub (q m x) (p m x); linarith [hq_b m hm x hx, hp_b m hm x hx]
  by_cases hαs_lt : α * s < 2
  · have htriv := abs_boxIntegral_triv_H1 hL (by positivity) hW_c hW_b hφ
    refine htriv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : 1 ≤ (2 / α) / s := by rw [one_le_div hs_pos, le_div_iff₀ hα_pos]; linarith
    have h2 : (2 * M_q * Real.sqrt (L ^ 3)) * (2 / α) ≤ C_tail := by
      dsimp only [C_tail]
      exact mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity))
        (by positivity) (by positivity)
    calc 2 * M_q * Real.sqrt (L ^ 3) = (2 * M_q * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
      _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * ((2 / α) / s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (2 / α)) / s := by ring
      _ ≤ C_tail / s := div_le_div_of_nonneg_right h2 hs_pos.le
      _ ≤ (C * (1 + ω) ^ 2) / s := by
          refine div_le_div_of_nonneg_right ?_ hs_pos.le
          have hCt : C_tail ≤ C := by dsimp only [C]; linarith [show 0 ≤ C_low by positivity]
          nlinarith [show 0 ≤ C_tail by positivity]
  · push Not at hαs_lt
    set M : ℕ := Nat.floor (α * s)
    have hM1 : 1 ≤ M := by
      have : (2 : ℕ) ≤ M := Nat.le_floor (by exact_mod_cast hαs_lt)
      omega
    have hM_le : (M : ℝ) ≤ α * s := Nat.floor_le (by positivity)
    have hM_ge_half : α * s / 2 ≤ (M : ℝ) := by
      have := Nat.lt_floor_add_one (α * s); linarith
    have hδ_exp : δ ^ ((1 : ℝ) / denom) = Real.exp (-(s / denom)) := by
      rw [Real.rpow_def_of_pos hδ_pos]
      congr 1
      have hlog : Real.log δ = -s := by dsimp only [s]; rw [one_div, Real.log_inv]; ring
      rw [hlog]; ring
    set E_low : ℝ := 16 * Real.sqrt (2 / L) ^ 3 * navierExtractConst L lam mu M_q N m ω *
      Real.exp (-(c_dec * s))
    have hElow_nn : 0 ≤ E_low := by
      have := (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le; positivity
    have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) →
        |mixBasisCoeff L ![true, true, true] (fun x => q m x - p m x) n| ≤ E_low := fun n hn => by
      have h2Leig :
          2 * L * Real.sqrt (mixBasisEig3D L ![true, true, true] n) ≤ s / (2 * denom) := by
        have hsq : mixBasisEig3D L ![true, true, true] n ≤
            (Real.pi * Real.sqrt 3 * (M : ℝ) / L) ^ 2 := by
          unfold mixBasisEig3D; rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
          have hj : ∀ j : Fin 3, (Real.pi * (n j : ℝ) / L) ^ 2 ≤ (Real.pi * (M : ℝ) / L) ^ 2 :=
            fun j => pow_le_pow_left₀ (by positivity) (by
              have hlt : (n j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hn j).le
              gcongr) 2
          have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hrew : (Real.pi * Real.sqrt 3 * (M : ℝ) / L) ^ 2 =
              3 * (Real.pi * (M : ℝ) / L) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, hrt3]; ring
          rw [hrew]; linarith [hj 0, hj 1, hj 2]
        have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        calc 2 * L * Real.sqrt (mixBasisEig3D L ![true, true, true] n)
            ≤ 2 * L * (Real.pi * Real.sqrt 3 * (M : ℝ) / L) :=
              mul_le_mul_of_nonneg_left hrt (by positivity)
          _ = 2 * Real.pi * Real.sqrt 3 * (M : ℝ) := by field_simp [hL.ne']
          _ ≤ 2 * Real.pi * Real.sqrt 3 * (α * s) :=
              mul_le_mul_of_nonneg_left hM_le (by positivity)
          _ = s / (2 * denom) := by
              dsimp only [α]
              have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
              field_simp [hden_pos.ne', Real.pi_ne_zero, h3_ne]; ring
      refine (abs_mixBasisCoeff_allCos_le hL
        (E := 16 * navierExtractConst L lam mu M_q N m ω * Real.exp (-(c_dec * s)))
        (mul_nonneg (mul_nonneg (by norm_num)
          (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le)
          (Real.exp_pos _).le) hW_c n fun ξ φ hξ => ?_).trans_eq (by dsimp only [E_low]; ring)
      have hev := navier_evan_cos_fourier_bound hL hg hMq hδ_pos.le hm
        hq_c hq_b hp_c hp_b hmatch hdata ξ φ
      refine hev.trans ?_
      rw [hξ, show (2 * (m : ℝ) + 3) = denom from rfl, hδ_exp, mul_assoc]
      have hexp_le : Real.exp (2 * L * Real.sqrt (mixBasisEig3D L ![true, true, true] n)) *
          Real.exp (-(s / denom)) ≤ Real.exp (-(c_dec * s)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hbal : s / (2 * denom) + -(s / denom) = -(c_dec * s) := by
          dsimp only [c_dec]; field_simp [hden_pos.ne']; ring
        linarith only [h2Leig, hbal]
      have hCext_nn := (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le
      exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num) hCext_nn)
    have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound hL (by positivity) hElow_nn
      ![true, true, true] hW_c hW_b M hM1 hlow hφ hφ_bdry
    refine hbox.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    -- Low-mode term: `E_low * √(M^3) ≤ C_low * (1 + ω)^2 / s`
    have hsqrtM3 : Real.sqrt ((M : ℝ) ^ 3) ≤ (α * s) ^ 2 := by
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h1 : (M : ℝ) ^ 3 ≤ ((α * s) ^ 2) ^ 2 := by
        have hM4 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
          calc (M : ℝ) ^ 3 = (M : ℝ) ^ 3 * 1 := (mul_one _).symm
            _ ≤ (M : ℝ) ^ 3 * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
            _ = (M : ℝ) ^ 4 := by ring
        have hR4 : (M : ℝ) ^ 4 ≤ (α * s) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 4
        linarith [show ((α * s) ^ 2) ^ 2 = (α * s) ^ 4 by ring]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hlow_tot : E_low * Real.sqrt ((M : ℝ) ^ 3) ≤ C_low * (1 + ω) ^ 2 / s := by
      have hCe := hCext ω hω_pos.le
      have hdec := pow_mul_exp_neg_le_div hcdec_pos hs_pos 2
      calc E_low * Real.sqrt ((M : ℝ) ^ 3)
          ≤ (16 * Real.sqrt (2 / L) ^ 3 * (C_ext * (1 + ω) ^ 2) * Real.exp (-(c_dec * s))) *
              ((α * s) ^ 2) := by
            dsimp only [E_low]
            have h1 : 16 * Real.sqrt (2 / L) ^ 3 * navierExtractConst L lam mu M_q N m ω *
                Real.exp (-(c_dec * s)) ≤ 16 * Real.sqrt (2 / L) ^ 3 * (C_ext * (1 + ω) ^ 2) *
                Real.exp (-(c_dec * s)) := by gcongr
            exact mul_le_mul h1 hsqrtM3 (Real.sqrt_nonneg _) (by positivity)
        _ = (16 * Real.sqrt (2 / L) ^ 3 * C_ext * α ^ 2 * (1 + ω) ^ 2) *
              (s ^ 2 * Real.exp (-(c_dec * s))) := by ring
        _ ≤ (16 * Real.sqrt (2 / L) ^ 3 * C_ext * α ^ 2 * (1 + ω) ^ 2) *
              ((((3 : ℕ) : ℝ) / c_dec) ^ 3 / s) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = C_low * (1 + ω) ^ 2 / s := by dsimp only [C_low]; ring
    -- High-mode tail: `(L / (π M)) * (2 M_q) * √(L^3) ≤ C_tail * (1 + ω)^2 / s`
    have htail_tot : (L / (Real.pi * (M : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3) ≤
        C_tail * (1 + ω) ^ 2 / s := by
      have hM_inv : L / (Real.pi * (M : ℝ)) ≤ (2 * L / (Real.pi * α)) / s := by
        rw [div_le_div_iff₀ (by positivity) hs_pos]
        have h1 : (Real.pi * α / 2) * s ≤ Real.pi * (M : ℝ) := by nlinarith [Real.pi_pos]
        have h2 : (2 * L / (Real.pi * α)) * ((Real.pi * α / 2) * s) = L * s := by
          field_simp [Real.pi_ne_zero, hα_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L / (Real.pi * α))
        linarith
      have hcoef : (2 * M_q * Real.sqrt (L ^ 3)) * (2 * L / (Real.pi * α)) ≤ C_tail := by
        dsimp only [C_tail]
        exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
          (by positivity) (by positivity)
      calc (L / (Real.pi * (M : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3)
          = (2 * M_q * Real.sqrt (L ^ 3)) * (L / (Real.pi * (M : ℝ))) := by ring
        _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * ((2 * L / (Real.pi * α)) / s) :=
            mul_le_mul_of_nonneg_left hM_inv (by positivity)
        _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (2 * L / (Real.pi * α))) / s := by ring
        _ ≤ C_tail / s := div_le_div_of_nonneg_right hcoef hs_pos.le
        _ ≤ C_tail * (1 + ω) ^ 2 / s := by
            refine div_le_div_of_nonneg_right ?_ hs_pos.le
            nlinarith [show 0 ≤ C_tail by positivity]
    have hsum_eq : C_low * (1 + ω) ^ 2 / s + C_tail * (1 + ω) ^ 2 / s = C * (1 + ω) ^ 2 / s := by
      dsimp only [C]; ring
    linarith

/-! #### Headline Theorem 3: Uniform Low-to-High Frequency Hybrid Stability (Zero-`C¹`) -/

/-- **HEADLINE THEOREM 3 (Zero-`C¹` Uniform Low-to-High Frequency Hybrid Increasing Stability for
3D Nonlinear Isotropic Navier–Lamé Elasticity):**
Combines propagating (`O(ω⁻¹)`) and evanescent (`O(1 / log(1/δ))`) modes into the pure,
frequency-uniform hybrid bound (with ZERO `(1 + ω)` blowup in the denominator term!):
$$\left|\int_{Q_L} (q_m(x) - p_m(x))\, \varphi(x)\, dx\right|
  \le \Bigl(C_1 (1 + \omega)^4\, \delta^{1/(2m+3)} + \frac{C_3}{\omega + \log(1/\delta)}\Bigr)
      \|\varphi\|_{H^1(Q_L)}.$$ -/
theorem nonlinear_navier_lame_hybrid_increasing_stability_3D
    {L lam mu M_q : ℝ} (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ (ω δ : ℝ) (hg : IsNavierLameSpectralGap L lam mu ω)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / Real.exp 1)
        (q p : ℕ → R3 → ℝ)
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
        (_hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
        (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
          (hg_c : Continuous g)
          (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
          (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
          (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
          (_hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
          |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
            weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ δ)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q m x - p m x) * φ x| ≤
          (C₁ * (1 + ω) ^ 4 * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) +
            C₃ / (ω + Real.log (1 / δ))) * ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C₁, C₂, hC1_pos, hC2_pos, hprop⟩ :=
    nonlinear_navier_lame_propagating_increasing_stability_3D hL hmu hl2m hMq hm
  obtain ⟨C_ext, hCext_pos, hCext⟩ := exists_navierExtractConst_poly hL hmu hl2m hMq N m
  set denom : ℝ := 2 * (m : ℝ) + 3
  have hden_pos : 0 < denom := by positivity
  set α : ℝ := 1 / (4 * denom * Real.pi * Real.sqrt 3)
  have hα_pos : 0 < α := by positivity
  set c_dec : ℝ := 1 / (2 * denom)
  have hcdec_pos : 0 < c_dec := by positivity
  -- In the low-frequency regime `ω ≤ s`, `(1 + ω)^2 ≤ 4 * s^2`, so `s^2 (1 + ω)^2 exp(-c_dec s)
  -- ≤ 4 * s^4 * exp(-c_dec * s) ≤ 4 * (5 / c_dec)^5 / s`!
  set C_ev_low : ℝ := 64 * Real.sqrt (2 / L) ^ 3 * C_ext * α ^ 2 * (((5 : ℕ) : ℝ) / c_dec) ^ 5
  set C_ev_tail : ℝ := (2 * M_q * Real.sqrt (L ^ 3) + 1) * (2 / α + 2 * L / (Real.pi * α))
  set C₃ : ℝ := max (2 * C₂) (2 * (C_ev_low + C_ev_tail))
  refine ⟨C₁, C₃, hC1_pos, by positivity,
    fun ω δ hg hδ_pos hδ_le q p hq_c hq_b hp_c hp_b hmatch hdata φ hφ hφ_bdry => ?_⟩
  have hω_pos : 0 < ω := hg.1
  set s : ℝ := Real.log (1 / δ)
  have hs_ge1 : 1 ≤ s := by
    dsimp only [s]
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      linarith [(le_div_iff₀ (Real.exp_pos 1)).mp hδ_le]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hs_pos : 0 < s := by linarith
  by_cases hω_ge : s ≤ ω
  · -- High-frequency branch `ω ≥ s`: `ω + s ≤ 2 ω`, so propagating Theorem 1 wins directly!
    have hp := hprop ω δ hg hδ_pos.le q p hq_c hq_b hp_c hp_b hmatch hdata hφ hφ_bdry
    refine hp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2 : C₂ / ω ≤ C₃ / (ω + s) := by
      have hC2_le : 2 * C₂ ≤ C₃ := le_max_left _ _
      rw [div_le_div_iff₀ hω_pos (by positivity)]
      nlinarith
    linarith
  · -- Low-frequency branch `ω < s`: `(1 + ω)^2 ≤ 4 * s^2`, swallowed by `exp(-c_dec * s)`!
    push Not at hω_ge
    have h1ω2 : (1 + ω) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have hW_c : Continuous (fun x => q m x - p m x) := (hq_c m hm).sub (hp_c m hm)
    have hW_b : ∀ x ∈ closedBox3 L, |q m x - p m x| ≤ 2 * M_q := fun x hx => by
      have := abs_sub (q m x) (p m x); linarith [hq_b m hm x hx, hp_b m hm x hx]
    have hnonneg_prop : 0 ≤ C₁ * (1 + ω) ^ 4 * δ ^ ((1 : ℝ) / (2 * (m : ℝ) + 3)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hδ_pos.le _)
    have hdiv_2s : (C_ev_low + C_ev_tail) / s ≤ C₃ / (ω + s) := by
      have hC_ge : 2 * (C_ev_low + C_ev_tail) ≤ C₃ := le_max_right _ _
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      nlinarith [show 0 ≤ C_ev_low + C_ev_tail by positivity]
    by_cases hαs_lt : α * s < 2
    · have htriv := abs_boxIntegral_triv_H1 hL (by positivity) hW_c hW_b hφ
      refine htriv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h1 : 1 ≤ (2 / α) / s := by rw [one_le_div hs_pos, le_div_iff₀ hα_pos]; linarith
      have h2 : (2 * M_q * Real.sqrt (L ^ 3)) * (2 / α) ≤ C_ev_tail := by
        dsimp only [C_ev_tail]
        exact mul_le_mul (by linarith) (le_add_of_nonneg_right (by positivity))
          (by positivity) (by positivity)
      have h3 : 2 * M_q * Real.sqrt (L ^ 3) ≤ (C_ev_low + C_ev_tail) / s := by
        calc 2 * M_q * Real.sqrt (L ^ 3) = (2 * M_q * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
          _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * ((2 / α) / s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (2 / α)) / s := by ring
          _ ≤ (C_ev_low + C_ev_tail) / s :=
              div_le_div_of_nonneg_right (by linarith [show 0 ≤ C_ev_low by positivity]) hs_pos.le
      linarith
    · push Not at hαs_lt
      set M : ℕ := Nat.floor (α * s)
      have hM1 : 1 ≤ M := by
        have : (2 : ℕ) ≤ M := Nat.le_floor (by exact_mod_cast hαs_lt)
        omega
      have hM_le : (M : ℝ) ≤ α * s := Nat.floor_le (by positivity)
      have hM_ge_half : α * s / 2 ≤ (M : ℝ) := by
        have := Nat.lt_floor_add_one (α * s); linarith
      have hδ_exp : δ ^ ((1 : ℝ) / denom) = Real.exp (-(s / denom)) := by
        rw [Real.rpow_def_of_pos hδ_pos]; congr 1
        have hlog : Real.log δ = -s := by dsimp only [s]; rw [one_div, Real.log_inv]; ring
        rw [hlog]; ring
      set E_low : ℝ := 16 * Real.sqrt (2 / L) ^ 3 * navierExtractConst L lam mu M_q N m ω *
        Real.exp (-(c_dec * s))
      have hElow_nn : 0 ≤ E_low := by
        have := (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le; positivity
      have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) →
          |mixBasisCoeff L ![true, true, true] (fun x => q m x - p m x) n| ≤ E_low := fun n hn => by
        have h2Leig :
            2 * L * Real.sqrt (mixBasisEig3D L ![true, true, true] n) ≤ s / (2 * denom) := by
          have hsq : mixBasisEig3D L ![true, true, true] n ≤
              (Real.pi * Real.sqrt 3 * (M : ℝ) / L) ^ 2 := by
            unfold mixBasisEig3D; rw [Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
            have hj : ∀ j : Fin 3, (Real.pi * (n j : ℝ) / L) ^ 2 ≤ (Real.pi * (M : ℝ) / L) ^ 2 :=
              fun j => pow_le_pow_left₀ (by positivity) (by
                have hlt : (n j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hn j).le
                gcongr) 2
            have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            have hrew : (Real.pi * Real.sqrt 3 * (M : ℝ) / L) ^ 2 =
                3 * (Real.pi * (M : ℝ) / L) ^ 2 := by
              rw [div_pow, mul_pow, mul_pow, hrt3]; ring
            rw [hrew]; linarith [hj 0, hj 1, hj 2]
          have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          calc 2 * L * Real.sqrt (mixBasisEig3D L ![true, true, true] n)
              ≤ 2 * L * (Real.pi * Real.sqrt 3 * (M : ℝ) / L) :=
                mul_le_mul_of_nonneg_left hrt (by positivity)
            _ = 2 * Real.pi * Real.sqrt 3 * (M : ℝ) := by field_simp [hL.ne']
            _ ≤ 2 * Real.pi * Real.sqrt 3 * (α * s) :=
                mul_le_mul_of_nonneg_left hM_le (by positivity)
            _ = s / (2 * denom) := by
                dsimp only [α]
                have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
                field_simp [hden_pos.ne', Real.pi_ne_zero, h3_ne]; ring
        refine (abs_mixBasisCoeff_allCos_le hL
          (E := 16 * navierExtractConst L lam mu M_q N m ω * Real.exp (-(c_dec * s)))
          (mul_nonneg (mul_nonneg (by norm_num)
            (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le)
            (Real.exp_pos _).le) hW_c n fun ξ φ hξ => ?_).trans_eq (by dsimp only [E_low]; ring)
        have hev := navier_evan_cos_fourier_bound hL hg hMq hδ_pos.le hm
          hq_c hq_b hp_c hp_b hmatch hdata ξ φ
        refine hev.trans ?_
        rw [hξ, show (2 * (m : ℝ) + 3) = denom from rfl, hδ_exp, mul_assoc]
        have hexp_le : Real.exp (2 * L * Real.sqrt (mixBasisEig3D L ![true, true, true] n)) *
            Real.exp (-(s / denom)) ≤ Real.exp (-(c_dec * s)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hbal : s / (2 * denom) + -(s / denom) = -(c_dec * s) := by
            dsimp only [c_dec]; field_simp [hden_pos.ne']; ring
          linarith only [h2Leig, hbal]
        have hCext_nn := (navierExtractConst_pos hL hmu hl2m hMq N m hω_pos.le).le
        exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num) hCext_nn)
      have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound hL (by positivity) hElow_nn
        ![true, true, true] hW_c hW_b M hM1 hlow hφ hφ_bdry
      refine hbox.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hsqrtM3 : Real.sqrt ((M : ℝ) ^ 3) ≤ (α * s) ^ 2 := by
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        have h1 : (M : ℝ) ^ 3 ≤ ((α * s) ^ 2) ^ 2 := by
          have hM4 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
            calc (M : ℝ) ^ 3 = (M : ℝ) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (M : ℝ) ^ 3 * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
              _ = (M : ℝ) ^ 4 := by ring
          have hR4 : (M : ℝ) ^ 4 ≤ (α * s) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 4
          linarith [show ((α * s) ^ 2) ^ 2 = (α * s) ^ 4 by ring]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hlow_tot : E_low * Real.sqrt ((M : ℝ) ^ 3) ≤ C_ev_low / s := by
        have hCe := hCext ω hω_pos.le
        have hdec := pow_mul_exp_neg_le_div hcdec_pos hs_pos 4
        have hE_le : E_low ≤ 16 * Real.sqrt (2 / L) ^ 3 * (C_ext * (4 * s ^ 2)) *
            Real.exp (-(c_dec * s)) := by
          dsimp only [E_low]
          have h1 : navierExtractConst L lam mu M_q N m ω ≤ C_ext * (4 * s ^ 2) :=
            hCe.trans (mul_le_mul_of_nonneg_left h1ω2 hCext_pos.le)
          gcongr
        calc E_low * Real.sqrt ((M : ℝ) ^ 3)
            ≤ (16 * Real.sqrt (2 / L) ^ 3 * (C_ext * (4 * s ^ 2)) * Real.exp (-(c_dec * s))) *
                ((α * s) ^ 2) := mul_le_mul hE_le hsqrtM3 (Real.sqrt_nonneg _) (by positivity)
          _ = (64 * Real.sqrt (2 / L) ^ 3 * C_ext * α ^ 2) *
              (s ^ 4 * Real.exp (-(c_dec * s))) := by ring
          _ ≤ (64 * Real.sqrt (2 / L) ^ 3 * C_ext * α ^ 2) * ((((5 : ℕ) : ℝ) / c_dec) ^ 5 / s) :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = C_ev_low / s := by dsimp only [C_ev_low]; ring
      have htail_tot :
          (L / (Real.pi * (M : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3) ≤ C_ev_tail / s := by
        have hM_inv : L / (Real.pi * (M : ℝ)) ≤ (2 * L / (Real.pi * α)) / s := by
          rw [div_le_div_iff₀ (by positivity) hs_pos]
          have h1 : (Real.pi * α / 2) * s ≤ Real.pi * (M : ℝ) := by nlinarith [Real.pi_pos]
          have h2 : (2 * L / (Real.pi * α)) * ((Real.pi * α / 2) * s) = L * s := by
            field_simp [Real.pi_ne_zero, hα_pos.ne']
          have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L / (Real.pi * α))
          linarith
        have hcoef : (2 * M_q * Real.sqrt (L ^ 3)) * (2 * L / (Real.pi * α)) ≤ C_ev_tail := by
          dsimp only [C_ev_tail]
          exact mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity))
            (by positivity) (by positivity)
        calc (L / (Real.pi * (M : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3)
            = (2 * M_q * Real.sqrt (L ^ 3)) * (L / (Real.pi * (M : ℝ))) := by ring
          _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * ((2 * L / (Real.pi * α)) / s) :=
              mul_le_mul_of_nonneg_left hM_inv (by positivity)
          _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (2 * L / (Real.pi * α))) / s := by ring
          _ ≤ C_ev_tail / s := div_le_div_of_nonneg_right hcoef hs_pos.le
      have hadd_div : C_ev_low / s + C_ev_tail / s = (C_ev_low + C_ev_tail) / s := by ring
      linarith

/-! #### Headline Theorem 4: Zero-`C¹` Simultaneous Inductive Uniqueness for ALL `j ∈ Icc 1 N` -/

/-- **HEADLINE THEOREM 4 (Zero-`C¹` Unconditional Simultaneous Inductive Uniqueness for 3D
Nonlinear Isotropic Navier–Lamé Elasticity):**
At ANY single spectral-gap frequency `ω > 0`, equal weak-`H¹` Navier-slip Cauchy boundary maps
uniquely determine EVERY continuous nonlinearity coefficient `q_j` (`j = 1, ..., N`) on
`closedBox3 L` simultaneously (ZERO `C¹` hypothesis on `q_j, p_j`, ZERO matched-lower-order
assumption)! -/
theorem nonlinear_navier_lame_simultaneous_uniqueness_3D
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hCauchy : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
      (_hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
      weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) =
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))) :
    ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, q j x = p j x := by
  have hdata0 : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w : R3 → R3) (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
      (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w (fun d => (hw2 d).of_le (by norm_num))| ≤ 0 :=
    fun g hg2 hg_c hgs hsm w hw2 hws => by
      rw [hCauchy g hg2 hg_c hgs hsm w hw2 hws, sub_self, abs_zero]
  -- Strong induction on `m`:
  intro j hj
  induction j using Nat.strongRecOn with
  | ind m ih =>
    have hmatch : ∀ k ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q k x = p k x := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k < m := by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hj).1
        have hkm1 : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
        omega
      have hkN : k ≤ N := le_trans hkm.le (Finset.mem_Icc.mp hj).2
      exact ih k hkm (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)
    have hW_c : Continuous (fun x => q m x - p m x) := (hq_c m hj).sub (hp_c m hj)
    have hcoeff0 : ∀ n : Fin 3 → ℕ,
        mixBasisCoeff L ![true, true, true] (fun x => q m x - p m x) n = 0 := fun n => by
      have hbd := abs_mixBasisCoeff_allCos_le hL le_rfl hW_c n fun ξ φ _ => by
        have hev := navier_evan_cos_fourier_bound hL hg hMq le_rfl hj hq_c hq_b hp_c hp_b hmatch
          hdata0 ξ φ
        rw [Real.zero_rpow (by positivity), mul_zero] at hev
        exact hev
      rw [mul_zero] at hbd
      exact abs_nonpos_iff.mp hbd
    have hz := mixBasis3D_eq_zero_of_all_coeff_zero hL ![true, true, true] hW_c hcoeff0
    intro x hx
    exact sub_eq_zero.mp (hz x hx)

/-- Explicit positive lower bound on `∫_{Q_L} cos(ω x₀)^4 dx`. -/
private lemma boxIntegral_cos_pow_four_ge {L ω : ℝ} (hL : 0 < L) (hω_pos : 0 < ω) :
    let a : ℝ := min (L / 4) (Real.pi / (4 * ω))
    (1 / 2 : ℝ) * a * L ^ 2 ≤ ∫ x in boxSetND b3 L, Real.cos (ω * x 0) ^ 4 := by
  intro a
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have ha_le_L : a ≤ L / 4 := min_le_left _ _
  have ha_le_pi : a ≤ Real.pi / (4 * ω) := min_le_right _ _
  have hsep : (fun x : Rd 3 => Real.cos (ω * x 0) ^ 4) =
      fun x => (Real.cos (ω * x 0) ^ 4 * (1 : ℝ)) * (1 : ℝ) := funext fun _ => by ring
  change _ ≤ ∫ x : Rd 3 in boxSetND b3 L, Real.cos (ω * x 0) ^ 4
  rw [hsep, boxIntegral_sep3 hL (f0 := fun t => Real.cos (ω * t) ^ 4)
    (f1 := fun _ => (1 : ℝ)) (f2 := fun _ => (1 : ℝ))]
  have hconst : ∫ _t in (-L / 2)..(L / 2), (1 : ℝ) = L := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [hconst]
  have h1d : (1 / 2 : ℝ) * a ≤ ∫ t in (-L / 2)..(L / 2), Real.cos (ω * t) ^ 4 := by
    have hcont : Continuous (fun t : ℝ => Real.cos (ω * t) ^ 4) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 4
    have hsub1 : ∫ t in (-L / 2)..(L / 2), Real.cos (ω * t) ^ 4 =
        (∫ t in (-L / 2)..(-a), Real.cos (ω * t) ^ 4) +
        (∫ t in (-a)..a, Real.cos (ω * t) ^ 4) +
        (∫ t in a..(L / 2), Real.cos (ω * t) ^ 4) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hnn1 : 0 ≤ ∫ t in (-L / 2)..(-a), Real.cos (ω * t) ^ 4 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    have hnn3 : 0 ≤ ∫ t in a..(L / 2), Real.cos (ω * t) ^ 4 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    have hmid : (1 / 2 : ℝ) * a ≤ ∫ t in (-a)..a, Real.cos (ω * t) ^ 4 := by
      have hmono := intervalIntegral.integral_mono_on (a := -a) (b := a) (by linarith)
        ((continuous_const : Continuous (fun _ : ℝ => (1 / 4 : ℝ))).intervalIntegrable
          (μ := volume) (-a) a)
        (hcont.intervalIntegrable (μ := volume) (-a) a) fun t ht => by
          have hωt : |ω * t| ≤ Real.pi / 4 := by
            rw [abs_mul, abs_of_pos hω_pos]
            have ht_abs : |t| ≤ a := abs_le.mpr ht
            have h1 := mul_le_mul_of_nonneg_left (ht_abs.trans ha_le_pi) hω_pos.le
            calc ω * |t| ≤ ω * (Real.pi / (4 * ω)) := h1
              _ = Real.pi / 4 := by field_simp [hω_pos.ne']
          have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (ω * t) := by
            have hle : ω * t ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := abs_le.mp hωt
            have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (ω * t) := by
              rcases le_or_gt 0 (ω * t) with hnn | hneg
              · exact Real.strictAntiOn_cos.antitoneOn
                  ⟨hnn, by linarith [hle.2, Real.pi_pos]⟩
                  ⟨by positivity, by linarith [Real.pi_pos]⟩ hle.2
              · rw [← Real.cos_neg (ω * t)]
                exact Real.strictAntiOn_cos.antitoneOn
                  ⟨by linarith, by linarith [hle.1, Real.pi_pos]⟩
                  ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hle.1])
            rwa [Real.cos_pi_div_four] at h1
          have hsq : (1 / 2 : ℝ) ≤ Real.cos (ω * t) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hcos_ge 2
            rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
          nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1d (show 0 ≤ L * L by positivity)
  linarith [show L * L = L ^ 2 by ring]

/-! #### Headline Theorem 5: Concrete Non-Vacuous Poisson-Solid Witness (`λ = μ = 1`) -/

/-- Strict Cauchy-map separation for the concrete Poisson-solid (`λ = μ = 1`) S-wave witness. -/
private lemma concrete_poisson_solid_cauchy_sep {L ω a ε : ℝ} (hL : 0 < L)
    (hg : IsNavierLameSpectralGap L 1 1 ω) (ha_pos : 0 < a) (hε_pos : 0 < ε)
    (hI0_ge : (1 / 2 : ℝ) * a * L ^ 2 ≤ ∫ x in boxSetND b3 L, Real.cos (ω * x 0) ^ 4)
    (hε_le_sqrt : ε ≤ Real.sqrt ((1 / 4 : ℝ) * a * L ^ 2 /
      ((4 ^ (1 + 3) * (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) * 1 + 1) ^ 2 *
        (navierGreenBoundConst L 1 1 ω + 1)) * L ^ 3)))
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 1, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 L, |q j x| ≤ (1 : ℝ))
    (hp_c : ∀ j ∈ Finset.Icc 1 1, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 L, |p j x| ≤ (1 : ℝ))
    (hq1 : ∀ x : R3, q 1 x = 1) (hp1 : ∀ x : R3, p 1 x = 0)
    (g : R3 → R3) (hg_def : g = fun x => ε • swaveCosExp (b3 1) (ω • b3 0) 0 0 x)
    (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d)) (hg_c : Continuous g)
    (hg_norm : ‖restrictBox3Vec L g hg_c‖ ≤ ε)
    (hε_le_R : ε ≤ navierPolyRadius L 1 1 1 1 ω)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L 1 1 1 1 ω)
    (hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω g x = 0) :
    weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q) hq_c hq_b
        g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall g
        (fun d => (hg2 d).of_le (by norm_num)) ≠
      weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := p) hp_c hp_b
        g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall g
        (fun d => (hg2 d).of_le (by norm_num)) := by
  have hMq : (0 : ℝ) ≤ 1 := by norm_num
  have h1m : (1 : ℕ) ∈ Finset.Icc 1 1 := by simp
  set K_rem : ℝ := 4 ^ (1 + 3) * (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) * 1 + 1) ^ 2 *
    (navierGreenBoundConst L 1 1 ω + 1)
  have hKrem_pos : 0 < K_rem := by
    have hG : 0 ≤ navierGreenBoundConst L 1 1 ω :=
      navierGreenBoundConst_nonneg hL (by norm_num) (by norm_num) hg.1.le
    positivity
  have hsub_eq := weakNavierCauchyMap_sub_eq hL hg hMq (N := 1) hq_c hq_b hp_c hp_b
    g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall hg2 hg_sol
  have hrem_pt := norm_navierPolyNonlin_sub_main_le hL hg hMq (N := 1) (m := 1) h1m
    hq_c hq_b hp_c hp_b (by simp) g hg_c hg_norm hε_le_R
  have hmain_ge : (1 / 2 : ℝ) * a * L ^ 2 * ε ^ 4 ≤
      ∫ x in boxSetND b3 L, (q 1 x - p 1 x) * (‖g x‖ ^ (2 * 1) * ⟪g x, g x⟫_ℝ) := by
    have hpt : ∀ x : R3, (q 1 x - p 1 x) * (‖g x‖ ^ (2 * 1) * ⟪g x, g x⟫_ℝ) =
        ε ^ 4 * Real.cos (ω * x 0) ^ 4 := fun x => by
      have hg_sq : ‖g x‖ ^ 2 = ε ^ 2 * Real.cos (ω * x 0) ^ 2 := by
        rw [hg_def]; dsimp only [swaveCosExp]
        rw [inner_zero_left, Real.exp_zero, one_mul, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hε_pos, show ‖b3 (1 : Fin 3)‖ = 1 by simp [b3], mul_one,
          mul_pow, sq_abs, real_inner_smul_left, sl_inner_b3, add_zero]
      rw [real_inner_self_eq_norm_sq, show (2 * 1 : ℕ) = 2 by rfl, hg_sq, hq1 x, hp1 x]; ring
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x,
      MeasureTheory.integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hI0_ge (pow_nonneg hε_pos.le 4)
    linarith only [hmul, show ε ^ 4 * ((1 / 2 : ℝ) * a * L ^ 2) =
      (1 / 2 : ℝ) * a * L ^ 2 * ε ^ 4 by ring]
  set uq := weakNavierPolySolC hL hg hMq (N := 1) hq_c hq_b g hg_c hsmall
  set up := weakNavierPolySolC hL hg hMq (N := 1) hp_c hp_b g hg_c hsmall
  have huq_c : Continuous uq := continuous_weakNavierPolySolC _ _ _ _ _ _ _ _
  have hup_c : Continuous up := continuous_weakNavierPolySolC _ _ _ _ _ _ _ _
  have hrem_c : Continuous (fun x =>
      ⟪(navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x) -
        (q 1 x - p 1 x) • (‖g x‖ ^ (2 * 1) • g x), g x⟫_ℝ) :=
    ((((continuous_navierPolyNonlin hq_c huq_c).sub
        (continuous_navierPolyNonlin hp_c hup_c)).sub
      (((hq_c 1 h1m).sub (hp_c 1 h1m)).smul
        ((hg_c.norm.pow (2 * 1)).smul hg_c))).inner hg_c)
  have hrem_le :
      |∫ x in boxSetND b3 L,
        ⟪(navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x) -
          (q 1 x - p 1 x) • (‖g x‖ ^ (2 * 1) • g x), g x⟫_ℝ| ≤
      (1 / 4 : ℝ) * a * L ^ 2 * ε ^ 4 := by
    have hrem_int :
        |∫ x in boxSetND b3 L,
          ⟪(navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x) -
            (q 1 x - p 1 x) • (‖g x‖ ^ (2 * 1) • g x), g x⟫_ℝ| ≤
        K_rem * L ^ 3 * ε ^ 6 := by
      refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
      refine (MeasureTheory.setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => |⟪(navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x) -
            (q 1 x - p 1 x) • (‖g x‖ ^ (2 * 1) • g x), g x⟫_ℝ|) hrem_c.abs)
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun _ => K_rem * ε ^ (2 * 1 + 3) * ε) continuous_const)
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · have hxcb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
        have hgx : ‖g x‖ ≤ ε :=
          (ContinuousMap.norm_coe_le_norm (restrictBox3Vec L g hg_c) ⟨x, hxcb⟩).trans hg_norm
        have hptx := hrem_pt x hxcb
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hptx hgx (norm_nonneg _)
            (mul_nonneg hKrem_pos.le (pow_nonneg hε_pos.le _)))
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (pow_nonneg hL.le 3)]
        rw [show (2 * 1 + 3 : ℕ) = 5 by norm_num]; ring
    have hε2 : ε ^ 2 ≤ (1 / 4 : ℝ) * a * L ^ 2 / (K_rem * L ^ 3) := by
      exact (pow_le_pow_left₀ hε_pos.le hε_le_sqrt 2).trans_eq
        (Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos.le)
          (pow_nonneg hL.le 2)) (mul_nonneg hKrem_pos.le (pow_nonneg hL.le 3))))
    have hmul : K_rem * L ^ 3 * ε ^ 6 ≤ (1 / 4 : ℝ) * a * L ^ 2 * ε ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hε2
        (mul_nonneg (mul_nonneg hKrem_pos.le (pow_nonneg hL.le 3)) (pow_nonneg hε_pos.le 4))
      calc K_rem * L ^ 3 * ε ^ 6 = (K_rem * L ^ 3 * ε ^ 4) * ε ^ 2 := by ring
        _ ≤ (K_rem * L ^ 3 * ε ^ 4) * ((1 / 4 : ℝ) * a * L ^ 2 / (K_rem * L ^ 3)) := h1
        _ = (1 / 4 : ℝ) * a * L ^ 2 * ε ^ 4 := by field_simp [hKrem_pos.ne', hL.ne']
    exact hrem_int.trans hmul
  have hsplit_int :
      (∫ x in boxSetND b3 L, ⟪navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x, g x⟫_ℝ) =
      (∫ x in boxSetND b3 L, (q 1 x - p 1 x) * (‖g x‖ ^ (2 * 1) * ⟪g x, g x⟫_ℝ)) +
      (∫ x in boxSetND b3 L,
        ⟪(navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x) -
          (q 1 x - p 1 x) • (‖g x‖ ^ (2 * 1) • g x), g x⟫_ℝ) := by
    rw [← MeasureTheory.integral_add
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (q 1 x - p 1 x) * (‖g x‖ ^ (2 * 1) * ⟪g x, g x⟫_ℝ))
        (((hq_c 1 h1m).sub (hp_c 1 h1m)).mul ((hg_c.norm.pow (2 * 1)).mul (hg_c.inner hg_c))))
      (integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => ⟪(navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x) -
          (q 1 x - p 1 x) • (‖g x‖ ^ (2 * 1) • g x), g x⟫_ℝ) hrem_c)]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, add_sub_cancel]
  intro heq
  rw [heq, sub_self] at hsub_eq
  change (0 : ℝ) = ∫ x in boxSetND b3 L,
    ⟪navierPolyNonlin 1 q uq x - navierPolyNonlin 1 p up x, g x⟫_ℝ at hsub_eq
  rw [hsplit_int] at hsub_eq
  have hneg := (abs_le.mp hrem_le).1
  have hpos_val : 0 < (1 / 4 : ℝ) * a * L ^ 2 * ε ^ 4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) ha_pos) (pow_pos hL 2)) (pow_pos hε_pos 4)
  linarith only [hsub_eq, hmain_ge, hneg, hpos_val]

/-- **HEADLINE THEOREM 5 (Concrete Non-Vacuous Poisson-Solid Witness):**
For EVERY cube size `L > 0` and EVERY mode index `M : ℕ`, the Poisson solid `λ = μ = 1`
(`c_P = √3`, `c_S = 1`, `ν = 1/4`) at explicit frequency `ω_M = poissonSolidFreq L 1 M`
satisfies:
1. Simultaneous P/S spectral gap `IsNavierLameSpectralGap L 1 1 ω_M` with `(π/L) √(3M) ≤ ω_M`;
2. Realizable weak-`H¹` nonlinear solution `u_q ∈ H1Box3Vec L` for an explicit smooth propagating
   S-wave `g` (`navierLameOp 1 1 ω_M g = 0`), satisfying `u_q - embH1Vec g ∈ H1Nav0Box3` and the
   exact weak-`H¹` nonlinear PDE with Banach-ball uniqueness;
3. Strictly separated weak-`H¹` Navier-slip Cauchy maps for `q₁ = 1` vs `p₁ = 0`:
   `weakNavierCauchyMap q g g ≠ weakNavierCauchyMap p g g`! -/
theorem concrete_poisson_solid_nonlinear_navier_lame_witness_3D
    {L : ℝ} (hL : 0 < L) (M : ℕ) :
    let ω : ℝ := poissonSolidFreq L 1 M
    let q : ℕ → R3 → ℝ := fun _ _ => 1
    let p : ℕ → R3 → ℝ := fun _ _ => 0
    ∃ (hg : IsNavierLameSpectralGap L 1 1 ω),
      (Real.pi / L) * Real.sqrt (3 * (M : ℝ)) ≤ ω ∧
      ∃ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
        (hg_c : Continuous g)
        (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L 1 1 1 1 ω),
        (∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω g x = 0) ∧
        (let u_q := weakNavierPolySolH1 hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q)
          (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
          g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall
        u_q - embH1Vec L hL g (fun d => (hg2 d).of_le (by norm_num)) ∈ H1Nav0Box3 L hL ∧
        weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q)
          (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
          g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall g
          (fun d => (hg2 d).of_le (by norm_num)) ≠
        weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := p)
          (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
          g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall g
          (fun d => (hg2 d).of_le (by norm_num))) := by
  intro ω q p
  have hg : IsNavierLameSpectralGap L 1 1 ω :=
    isNavierLameSpectralGap_poissonSolidFreq hL (by norm_num) M
  have hω_ge : (Real.pi / L) * Real.sqrt (3 * (M : ℝ)) ≤ ω := by
    simpa using poissonSolidFreq_ge hL (by norm_num : (0 : ℝ) < 1) M
  have hω_pos : 0 < ω := hg.1
  -- Strict positive lower bound on `I₀ := ∫_{Q_L} cos(ω x₀)^4 dx`:
  let a : ℝ := min (L / 4) (Real.pi / (4 * ω))
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have hI0_ge : (1 / 2 : ℝ) * a * L ^ 2 ≤ ∫ x in boxSetND b3 L, Real.cos (ω * x 0) ^ 4 :=
    boxIntegral_cos_pow_four_ge hL hω_pos
  -- Choose `ε > 0` small enough that `ε ≤ R` and the `O(ε^6)` remainder is `< (1/2) ε^4 I₀`!
  set R : ℝ := navierPolyRadius L 1 1 1 1 ω
  have hR_pos : 0 < R :=
    navierPolyRadius_pos hL (by norm_num) (by norm_num) (by norm_num) 1 hω_pos.le
  set K_rem : ℝ := 4 ^ (1 + 3) * (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) * 1 + 1) ^ 2 *
    (navierGreenBoundConst L 1 1 ω + 1)
  have hKrem_pos : 0 < K_rem := by
    have hG : 0 ≤ navierGreenBoundConst L 1 1 ω :=
      navierGreenBoundConst_nonneg hL (by norm_num) (by norm_num) hω_pos.le
    positivity
  set ε : ℝ := min R (Real.sqrt ((1 / 4 : ℝ) * a * L ^ 2 / (K_rem * L ^ 3)))
  have hε_pos : 0 < ε := lt_min hR_pos (Real.sqrt_pos.mpr (by positivity))
  have hε_le_R : ε ≤ R := min_le_left _ _
  let g : R3 → R3 := fun x => ε • swaveCosExp (b3 1) (ω • b3 0) 0 0 x
  have hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d) := fun d =>
    contDiff_const.mul ((swaveCosExp_contDiff (b3 1) (ω • b3 0) 0 0 d).of_le (by simp))
  have hg_c : Continuous g :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun d => (hg2 d).continuous
  have hg_norm : ‖restrictBox3Vec L g hg_c‖ ≤ ε := by
    rw [ContinuousMap.norm_le _ hε_pos.le]
    intro x
    change ‖ε • swaveCosExp (b3 1) (ω • b3 0) 0 0 x.1‖ ≤ ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    dsimp only [swaveCosExp]
    rw [inner_zero_left, Real.exp_zero, one_mul, norm_smul, Real.norm_eq_abs,
      show ‖b3 (1 : Fin 3)‖ = 1 by simp [b3], mul_one]
    calc ε * |Real.cos (⟪ω • b3 0, x.1⟫_ℝ + 0)| ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hε_pos.le
      _ = ε := mul_one _
  have hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ R := hg_norm.trans hε_le_R
  have hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω g x = 0 := fun x _ => by
    have hsw : swaveCosExp (ε • b3 1) (ω • b3 0) 0 0 = g := funext fun y => by
      dsimp only [g, swaveCosExp]; rw [smul_smul, smul_smul, mul_comm]
    rw [← hsw]
    refine navierLameOp_swaveCosExp_zero 1 1 ω 0 (inner_zero_left _) ?_ (inner_zero_left _) ?_ x
    · rw [real_inner_smul_left, real_inner_smul_right, b3.orthonormal.2 (by decide)]; ring
    · rw [norm_zero, zero_pow (by norm_num), sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos hω_pos, show ‖b3 (0 : Fin 3)‖ = 1 by simp [b3]]; ring
  refine ⟨hg, hω_ge, g, hg2, hg_c, hsmall, hg_sol,
    weakNavierPolySolH1_sub_mem_H1Nav0 hL hg (by norm_num) (fun _ _ => continuous_const)
      (fun _ _ _ _ => by norm_num) g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall, ?_⟩
  exact concrete_poisson_solid_cauchy_sep hL hg ha_pos hε_pos hI0_ge (min_le_right _ _)
    (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
    (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
    (fun _ => rfl) (fun _ => rfl)
    g rfl hg2 hg_c hg_norm hε_le_R hsmall hg_sol

end NonlinearNavierLameElasticity3D
end MathlibExt.Analysis.Scattering
