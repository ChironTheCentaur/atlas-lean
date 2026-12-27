/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzEvanMoments3D
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearNavierLameElasticityProp3D

/-!
# Track J (`NONLIN-ELAST-3D`) Rung 2 (Capstone): Disjoint Opposite-Face (`F_+ × F_-`)
# 3D Nonlinear Isotropic Navier–Lamé Evanescent, Hybrid, Uniqueness & Witness

Building on `DisjointFaceNonlinearNavierLameElasticityProp3D` (Headline Theorem 1: propagating
`O(ω^{-1/5})` high-frequency increasing stability for `q₁ - p₁` from disjoint opposite-face
`F_+ × F_-` weak-`H¹` Navier-slip Cauchy data), this capstone closes the final cell of the 3D
Nonlinear PDE Inverse Stability Matrix for the polynomial nonlinear isotropic Navier–Lamé system
$$-\mu \Delta u - (\lambda + \mu) \nabla(\operatorname{div} u) - \omega^2 u
  + \sum_{m=1}^N q_m(x)\, \|u\|^{2m}\, u = 0 \quad \text{in } Q_L = (-L/2, L/2)^3:$$

1. **2-Wave `t^1` Lagrange Polynomial Extraction (`lagrange_t1_twoWave_id`):**
   Evaluating `U_r = u₁ + t_r • u₂` across the `2m + 2` rational nodes `t_r = r / (2m + 1) ∈ [0, 1]`
   extracts the exact `t^1` directional derivative
   `‖u₁‖^{2m} ⟨u₂, w⟩ + 2m ‖u₁‖^{2(m-1)} ⟨u₁, u₂⟩ ⟨u₁, w⟩` for ALL orders `m ∈ Finset.Icc 1 N`.
2. **Headline Theorem 2 (`disjointFace_nonlinear_navier_lame_evanescent_stability_3D`):**
   Uniform-in-`ω` `O((1 + ω)^{1/5} / (log log(1/δ))^{1/5})` unweighted `H⁻¹(Q_L)` evanescent
   stability for EVERY order `m ∈ Finset.Icc 1 N` (`q_j = p_j` for `1 ≤ j < m`).
3. **Headline Theorem 3 (`disjointFace_nonlinear_navier_lame_hybrid_increasing_stability_3D`):**
   Uniform low-to-high frequency hybrid stability
   `C₁ (1 + ω)⁵ δ^{2/5} + C₃ / (ω^{1/5} + (log log(1/δ))^{1/5})` across ALL spectral-gap
   `ω ≥ √μ π / L` and ALL `0 < δ ≤ 1/27`.
4. **Headline Theorem 4 (`disjointFace_nonlinear_navier_lame_simultaneous_uniqueness_3D`):**
   **Zero-`C¹`** (`Continuous` `q_j, p_j` only!) simultaneous inductive uniqueness `q_j = p_j` on
   `closedBox3 L` for ALL `j ∈ Finset.Icc 1 N` at ANY single spectral-gap frequency `ω > 0`.
5. **Headline Theorem 5 (`concrete_poisson_solid_disjointFace_nonlinear_navier_lame_witness_3D`):**
   Concrete non-vacuous Poisson-solid (`λ = μ = 1`, `ν = 1/4`) witness at `ω_M = poissonSolidFreq`
   with realizable weak-`H¹` nonlinear displacement and strictly separated disjoint opposite-face
   (`F_+ × F_-`) weak-`H¹` Navier-slip Cauchy maps.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology Polynomial
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D

namespace MathlibExt.Analysis.Scattering
namespace DisjointFaceNonlinearNavierLameElasticity3D

private abbrev R3 := Rd 3

/-! ### Section 1: 2-Wave `t^1` Lagrange Polynomial Extraction Identity -/

/-- Equidistant Lagrange interpolation nodes `t_r = r / (2m + 1) ∈ [0, 1]` (`r : Fin (2m + 2)`). -/
noncomputable def navierLagNode (m : ℕ) (r : Fin (2 * m + 2)) : ℝ :=
  (r.1 : ℝ) / (2 * (m : ℝ) + 1)

/-- Linear (`t^1`) coefficient of the `r`-th Lagrange basis polynomial on `navierLagNode m`. -/
noncomputable def navierLagWeight (m : ℕ) (r : Fin (2 * m + 2)) : ℝ :=
  (Lagrange.basis Finset.univ (navierLagNode m) r).coeff 1

/-- Finite `ℓ¹` weight sum `∑_r |navierLagWeight m r|` (depends only on `m`). -/
noncomputable def navierLagWeightSum (m : ℕ) : ℝ :=
  ∑ r : Fin (2 * m + 2), |navierLagWeight m r|

lemma navierLagWeightSum_nonneg (m : ℕ) : 0 ≤ navierLagWeightSum m :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma navierLagNode_nonneg (m : ℕ) (r : Fin (2 * m + 2)) : 0 ≤ navierLagNode m r := by
  unfold navierLagNode; positivity

lemma navierLagNode_le_one (m : ℕ) (r : Fin (2 * m + 2)) : navierLagNode m r ≤ 1 := by
  unfold navierLagNode
  rw [div_le_one (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)]
  have hle : r.1 ≤ 2 * m + 1 := Nat.le_of_lt_succ r.2
  exact_mod_cast hle

lemma navierLagNode_injOn (m : ℕ) :
    Set.InjOn (navierLagNode m) (Finset.univ : Finset (Fin (2 * m + 2))) := by
  intro r₁ _ r₂ _ heq
  unfold navierLagNode at heq
  have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (r₁.1 : ℝ) = (r₂.1 : ℝ) := (div_left_inj₀ hden).mp heq
  exact Fin.ext (Nat.cast_inj.mp h1)

private lemma poly_coeff_zero_mul (A B : ℝ[X]) :
    (A * B).coeff 0 = A.coeff 0 * B.coeff 0 :=
  Polynomial.mul_coeff_zero A B

private lemma poly_coeff_one_mul (A B : ℝ[X]) :
    (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 :=
  Polynomial.mul_coeff_one A B

private lemma coeff_quad_pow_zero_one (a b c : ℝ) :
    ∀ m : ℕ,
      ((C a + C b * X + C c * X ^ 2 : ℝ[X]) ^ m).coeff 0 = a ^ m ∧
      (1 ≤ m → ((C a + C b * X + C c * X ^ 2 : ℝ[X]) ^ m).coeff 1 =
        (m : ℝ) * a ^ (m - 1) * b) := by
  set Q : ℝ[X] := C a + C b * X + C c * X ^ 2
  have hQ0 : Q.coeff 0 = a := by
    simp [Q, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hQ1 : Q.coeff 1 = b := by
    simp [Q, Polynomial.coeff_X_pow]
  intro m
  induction m with
  | zero =>
    refine ⟨by simp, fun h => by omega⟩
  | succ k ih =>
    refine ⟨?_, fun _ => ?_⟩
    · rw [pow_succ, poly_coeff_zero_mul, ih.1, hQ0, ← pow_succ]
    · cases k with
      | zero =>
        simp [hQ1]
      | succ k' =>
        rw [pow_succ Q (k' + 1), poly_coeff_one_mul, ih.1, ih.2 (by omega), hQ0, hQ1]
        change a ^ (k' + 1) * b + ((k' + 1 : ℕ) : ℝ) * a ^ k' * b * a =
          ((k' + 1 + 1 : ℕ) : ℝ) * a ^ (k' + 1) * b
        rw [pow_succ a k']
        push_cast
        ring

private lemma natDegree_quad_le_two (a b c : ℝ) :
    (C a + C b * X + C c * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    hn0, hn2, hn1.symm]

private lemma natDegree_lin_le_one (a b : ℝ) :
    (C a + C b * X : ℝ[X]).natDegree ≤ 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  simp [Polynomial.coeff_C, Polynomial.coeff_X, hn0, hn1.symm]

/-- **Exact 2-Wave `t^1` Lagrange Extraction Identity (`m ≥ 1`):**
For ANY vectors `u₁, u₂, w ∈ ℝ³` and `1 ≤ m`, summing `navierLagWeight m r` against
`‖u₁ + t_r • u₂‖^{2m} ⟨u₁ + t_r • u₂, w⟩` across the `2m + 2` nodes `t_r = navierLagNode m r`
recovers the exact directional derivative
`‖u₁‖^{2m} ⟨u₂, w⟩ + 2m ‖u₁‖^{2(m-1)} ⟨u₁, u₂⟩ ⟨u₁, w⟩`. -/
theorem lagrange_t1_twoWave_id {m : ℕ} (hm : 1 ≤ m) (u₁ u₂ w : R3) :
    (∑ r : Fin (2 * m + 2),
      navierLagWeight m r *
        (‖u₁ + navierLagNode m r • u₂‖ ^ (2 * m) *
          ⟪u₁ + navierLagNode m r • u₂, w⟫_ℝ)) =
      ‖u₁‖ ^ (2 * m) * ⟪u₂, w⟫_ℝ +
        2 * (m : ℝ) * ‖u₁‖ ^ (2 * (m - 1)) * ⟪u₁, u₂⟫_ℝ * ⟪u₁, w⟫_ℝ := by
  set Q : ℝ[X] := C (‖u₁‖ ^ 2) + C (2 * ⟪u₁, u₂⟫_ℝ) * X + C (‖u₂‖ ^ 2) * X ^ 2
  set Lw : ℝ[X] := C ⟪u₁, w⟫_ℝ + C ⟪u₂, w⟫_ℝ * X
  set P : ℝ[X] := Q ^ m * Lw
  have hQ_eval : ∀ t : ℝ, Q.eval t = ‖u₁ + t • u₂‖ ^ 2 := fun t => by
    rw [← real_inner_self_eq_norm_sq (u₁ + t • u₂), inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u₁ u₂, real_inner_self_eq_norm_sq u₁,
      real_inner_self_eq_norm_sq u₂]
    dsimp only [Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hP_eval : ∀ t : ℝ, P.eval t = ‖u₁ + t • u₂‖ ^ (2 * m) * ⟪u₁ + t • u₂, w⟫_ℝ := fun t => by
    dsimp only [P, Lw]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, hQ_eval t, ← pow_mul,
      inner_add_left, real_inner_smul_left]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hP_natDeg : P.natDegree ≤ 2 * m + 1 := by
    have hQm : (Q ^ m).natDegree ≤ 2 * m :=
      (Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left m (natDegree_quad_le_two _ _ _))).trans_eq (Nat.mul_comm m 2)
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hQm (natDegree_lin_le_one _ _))
  have hP_deg : P.degree < ((Finset.univ : Finset (Fin (2 * m + 2))).card : WithBot ℕ) := by
    have hcard : ((Finset.univ : Finset (Fin (2 * m + 2))).card : WithBot ℕ) =
        ((2 * m + 2 : ℕ) : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    calc P.degree ≤ (P.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ ≤ ((2 * m + 1 : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr hP_natDeg
      _ < ((2 * m + 2 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (2 * m + 1))
  have hinterp := congrArg (fun p : ℝ[X] => p.coeff 1)
    (Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (2 * m + 2))))
      (navierLagNode_injOn m) hP_deg)
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hinterp
  have hlhs : (∑ r : Fin (2 * m + 2),
        (C (P.eval (navierLagNode m r)) *
          Lagrange.basis Finset.univ (navierLagNode m) r).coeff 1) =
      ∑ r : Fin (2 * m + 2),
        navierLagWeight m r *
          (‖u₁ + navierLagNode m r • u₂‖ ^ (2 * m) *
            ⟪u₁ + navierLagNode m r • u₂, w⟫_ℝ) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_C_mul, hP_eval (navierLagNode m r), mul_comm]
    rfl
  rw [hlhs] at hinterp
  rw [← hinterp]
  dsimp only [P]
  rw [poly_coeff_one_mul]
  have ⟨hQm0, hQm1⟩ := coeff_quad_pow_zero_one (‖u₁‖ ^ 2) (2 * ⟪u₁, u₂⟫_ℝ) (‖u₂‖ ^ 2) m
  have hLw0 : Lw.coeff 0 = ⟪u₁, w⟫_ℝ := by simp [Lw, Polynomial.coeff_X]
  have hLw1 : Lw.coeff 1 = ⟪u₂, w⟫_ℝ := by simp [Lw]
  change (Q ^ m).coeff 0 * Lw.coeff 1 + (Q ^ m).coeff 1 * Lw.coeff 0 = _
  rw [hQm0, hQm1 hm, hLw0, hLw1, ← pow_mul, ← pow_mul]
  ring

/-! ### Section 2: 2-Wave Evanescent Extraction (Noisy Rescaled Bound & Zero-Noise Limit) -/

/-- Explicit prefactor for rescaled 2-wave evanescent Navier–Lamé Cauchy extraction at order `m`. -/
noncomputable def navierEvanLinConst (L M_q c_R C_G : ℝ) (N m : ℕ) : ℝ :=
  (navierLagWeightSum m + 1) * (2 : ℝ) ^ (2 * m + 1) *
    (Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) / c_R ^ (2 * m + 1) +
      L ^ 3 * (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 2)))

lemma navierEvanLinConst_pos {L M_q c_R C_G : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q)
    (hcR : 0 < c_R) (hCG : 0 < C_G) (N m : ℕ) :
    0 < navierEvanLinConst L M_q c_R C_G N m := by
  unfold navierEvanLinConst
  have hw := navierLagWeightSum_nonneg m
  positivity

/-- Raw 2-wave Lagrange integral combination from `navier_disjoint_single_extract` for any `ε > 0`
and any `δ ≥ 0` (used for both `δ = 0` uniqueness and `0 < δ ≤ 1` noisy stability). -/
theorem navier_disjoint_twoWave_raw_extract
    {L lam mu ω M_q δ M_U M_W ε : ℝ} {N m : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hδ : 0 ≤ δ) (hMU : 0 ≤ M_U) (hMW : 0 ≤ M_W) (hε : 0 < ε)
    (hε_rad : ε * (2 * M_U) ≤ navierPolyRadius L lam mu M_q N ω)
    (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    {u₁ u₂ w : R3 → R3}
    (hu₁2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₁ x d))
    (hu₂2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₂ x d))
    (hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0)
    (hu₂_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₂ x = 0)
    (hu₁_top : NavierDataOffTopFace L lam mu u₁)
    (hu₂_top : NavierDataOffTopFace L lam mu u₂)
    (hu₁_b : ∀ x ∈ closedBox3 L, ‖u₁ x‖ ≤ M_U)
    (hu₂_b : ∀ x ∈ closedBox3 L, ‖u₂ x‖ ≤ M_U)
    (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0)
    (hw_bot : NavierDataOffBotFace L lam mu w)
    (hw_b : ∀ x ∈ closedBox3 L, ‖w x‖ ≤ M_W)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
        δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖) :
    |∫ x in boxSetND b3 L, (q m x - p m x) *
        (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
          2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ)| ≤
      navierLagWeightSum m *
        ((δ * ‖embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))‖) / ε ^ (2 * m + 1) +
          L ^ 3 * M_W *
            (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1)) *
            (2 * M_U) ^ (2 * m + 3) * ε ^ 2) := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  set B_one : ℝ :=
    (δ * ‖embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))‖) / ε ^ (2 * m + 1) +
      L ^ 3 * M_W *
        (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
          (navierGreenBoundConst L lam mu ω + 1)) *
        (2 * M_U) ^ (2 * m + 3) * ε ^ 2
  let U : Fin (2 * m + 2) → R3 → R3 := fun r x => u₁ x + navierLagNode m r • u₂ x
  have hu₁_c : Continuous u₁ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hu₁2 d).continuous
  have hu₂_c : Continuous u₂ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hu₂2 d).continuous
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have hU_c : ∀ r, Continuous (U r) := fun r =>
    hu₁_c.add ((continuous_const : Continuous fun _ : R3 => navierLagNode m r).smul hu₂_c)
  have hW_c : Continuous (fun x => q m x - p m x) := (hq_c m hm).sub (hp_c m hm)
  have heach : ∀ r : Fin (2 * m + 2),
      |∫ x in boxSetND b3 L, (q m x - p m x) * (‖U r x‖ ^ (2 * m) * ⟪U r x, w x⟫_ℝ)| ≤ B_one := by
    intro r
    have hUr2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => U r x d) := fun d =>
      (hu₁2 d).add (contDiff_const.mul (hu₂2 d))
    have hUr_eq : U r = fun y => (1 : ℝ) • u₁ y + navierLagNode m r • u₂ y := by
      ext y d; simp [U]
    have hUr_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (U r) x = 0 := fun x hx => by
      rw [hUr_eq]
      exact navierLameOp_linear_comb_zero hu₁2 hu₂2 (hu₁_sol x hx) (hu₂_sol x hx)
    have hUr_top : NavierDataOffTopFace L lam mu (U r) := by
      rw [hUr_eq]
      exact navierDataOffTopFace_linear_comb (fun d => (hu₁2 d).of_le (by norm_num))
        (fun d => (hu₂2 d).of_le (by norm_num)) hu₁_top hu₂_top
    have hUr_b : ∀ x ∈ closedBox3 L, ‖U r x‖ ≤ 2 * M_U := fun x hx => by
      dsimp only [U]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (navierLagNode_nonneg m r)]
      have ht1 := navierLagNode_le_one m r
      have h1 := hu₁_b x hx
      have h2 : navierLagNode m r * ‖u₂ x‖ ≤ 1 * M_U :=
        mul_le_mul ht1 (hu₂_b x hx) (norm_nonneg _) zero_le_one
      linarith only [h1, h2]
    exact navier_disjoint_single_extract hL hg hMq hδ (by positivity : 0 ≤ 2 * M_U)
      hMW hε hε_rad hm hq_c hq_b hp_c hp_b hmatch hUr2 hUr_sol hUr_top hUr_b
      hw2 hw_sol hw_bot hw_b hdata
  have hint_eq :
      (∫ x in boxSetND b3 L, (q m x - p m x) *
        (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
          2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ)) =
      ∑ r : Fin (2 * m + 2), navierLagWeight m r *
        (∫ x in boxSetND b3 L, (q m x - p m x) * (‖U r x‖ ^ (2 * m) * ⟪U r x, w x⟫_ℝ)) := by
    have hi : ∀ r : Fin (2 * m + 2), IntegrableOn
        (fun x : R3 => navierLagWeight m r *
          ((q m x - p m x) * (‖U r x‖ ^ (2 * m) * ⟪U r x, w x⟫_ℝ)))
        (boxSetND b3 L) volume := fun r =>
      integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (hW_c.mul (((hU_c r).norm.pow (2 * m)).mul ((hU_c r).inner hw_c))))
    have hpt : ∀ x : R3,
        (q m x - p m x) *
          (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
            2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ) =
        ∑ r : Fin (2 * m + 2), navierLagWeight m r *
          ((q m x - p m x) * (‖U r x‖ ^ (2 * m) * ⟪U r x, w x⟫_ℝ)) := fun x => by
      rw [← lagrange_t1_twoWave_id hm1 (u₁ x) (u₂ x) (w x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by dsimp only [U]; ring
    simp_rw [hpt]
    rw [sl_integral_finset_sum Finset.univ (fun r _ => hi r)]
    exact Finset.sum_congr rfl fun r _ => MeasureTheory.integral_const_mul _ _
  rw [hint_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r : Fin (2 * m + 2),
        |navierLagWeight m r *
          ∫ x in boxSetND b3 L, (q m x - p m x) * (‖U r x‖ ^ (2 * m) * ⟪U r x, w x⟫_ℝ)|
      ≤ ∑ r : Fin (2 * m + 2), |navierLagWeight m r| * B_one := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (heach r) (abs_nonneg _)
    _ = navierLagWeightSum m * B_one := by
        rw [← Finset.sum_mul]; rfl

/-- **Zero-Noise (`δ = 0`) Exact 2-Wave Integral Vanishing (`Continuous` `q, p` only!):**
When the disjoint opposite-face (`F_+ × F_-`) weak-`H¹` Navier-slip Cauchy maps agree identically,
the 2-wave evanescent directional derivative integral vanishes identically (`= 0`) for ALL
evanescent mode indices `(n₁, n₂)` and `(m₁, m₂)`! -/
theorem navier_disjoint_twoWave_evan_eq_zero
    {L lam mu ω M_q : ℝ} {N m n₁ n₂ m₁ m₂ : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hm : m ∈ Finset.Icc 1 N)
    (hevan1 : (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L n₁ n₂ ^ 2)
    (hevanS : (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    (hdata_eq : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) =
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))) :
    let u₁ := topFaceShearEvan L mu ω n₁ n₂
    let u₂ := topFaceShearEvan L mu ω n₂ n₁
    let w := botFaceShearEvan L mu ω m₁ m₂
    ∫ x in boxSetND b3 L, (q m x - p m x) *
      (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
        2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ) = 0 := by
  intro u₁ u₂ w
  set ks : ℝ := ω / Real.sqrt mu
  set γ₁ : ℝ := wgEvanFreq L ks n₁ n₂
  set γs : ℝ := wgEvanFreq L ks m₁ m₂
  set M_U : ℝ := Real.exp (γ₁ * L)
  set M_W : ℝ := Real.exp (γs * L)
  have hR_pos : 0 < navierPolyRadius L lam mu M_q N ω :=
    navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hg.1.le
  have hevan2 : ks ^ 2 ≤ wgTransFreq L n₂ n₁ ^ 2 := by
    rw [wgTransFreq_comm]; exact hevan1
  have hu₂_b : ∀ x ∈ closedBox3 L, ‖u₂ x‖ ≤ M_U := fun x hx => by
    have hb := norm_topFaceShearEvan_le (mu := mu) (ω := ω) hL n₂ n₁ hx
    rwa [wgEvanFreq_comm L ks n₂ n₁] at hb
  set C_rem : ℝ := navierLagWeightSum m *
    (L ^ 3 * M_W *
      (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
        (navierGreenBoundConst L lam mu ω + 1)) *
      (2 * M_U) ^ (2 * m + 3))
  have hCrem_nn : 0 ≤ C_rem := by
    dsimp only [C_rem, M_U, M_W]
    have hG := navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
    have hw := navierLagWeightSum_nonneg m
    positivity
  set I_val : ℝ := ∫ x in boxSetND b3 L, (q m x - p m x) *
    (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
      2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ)
  by_contra hne
  have hI_pos : 0 < |I_val| := abs_pos.mpr hne
  set ε : ℝ := min (navierPolyRadius L lam mu M_q N ω / (2 * M_U))
    (Real.sqrt (|I_val| / (2 * (C_rem + 1))))
  have hε_pos : 0 < ε := lt_min (by dsimp only [M_U]; positivity)
    (Real.sqrt_pos.mpr (by positivity))
  have hε_rad : ε * (2 * M_U) ≤ navierPolyRadius L lam mu M_q N ω := by
    have h1 : ε ≤ navierPolyRadius L lam mu M_q N ω / (2 * M_U) := min_le_left _ _
    exact (le_div_iff₀ (by dsimp only [M_U]; positivity)).mp h1
  have hraw := navier_disjoint_twoWave_raw_extract (δ := 0) hL hg hMq le_rfl
    (Real.exp_pos _).le (Real.exp_pos _).le
    hε_pos hε_rad hm hq_c hq_b hp_c hp_b hmatch
    (topFaceShearEvan_contDiff L mu ω n₁ n₂) (topFaceShearEvan_contDiff L mu ω n₂ n₁)
    (fun x _ => navierLameOp_topFaceShearEvan_zero hL lam hg.2.1 hevan1 x)
    (fun x _ => navierLameOp_topFaceShearEvan_zero hL lam hg.2.1 hevan2 x)
    (topFaceShearEvan_dataOffTopFace hL lam mu ω n₁ n₂)
    (topFaceShearEvan_dataOffTopFace hL lam mu ω n₂ n₁)
    (fun x hx => norm_topFaceShearEvan_le hL n₁ n₂ hx) hu₂_b
    (botFaceShearEvan_contDiff L mu ω m₁ m₂)
    (fun x _ => navierLameOp_botFaceShearEvan_zero hL lam hg.2.1 hevanS x)
    (botFaceShearEvan_dataOffBotFace hL lam mu ω m₁ m₂)
    (fun x hx => norm_botFaceShearEvan_le hL m₁ m₂ hx)
    (fun g hg2 hg_c hg_sol hg_top hsmall w' hw'2 hw'_sol hw'_bot => by
      rw [hdata_eq g hg2 hg_c hg_sol hg_top hsmall w' hw'2 hw'_sol hw'_bot, sub_self,
        abs_zero, zero_mul])
  have hraw' : |I_val| ≤ C_rem * ε ^ 2 := by
    refine hraw.trans_eq ?_
    simp only [zero_mul, zero_div, zero_add]
    dsimp only [C_rem]; ring
  have hε_sq : ε ^ 2 ≤ |I_val| / (2 * (C_rem + 1)) := by
    have h1 : ε ≤ Real.sqrt (|I_val| / (2 * (C_rem + 1))) := min_le_right _ _
    exact (pow_le_pow_left₀ hε_pos.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hlt : C_rem * ε ^ 2 < |I_val| := by
    calc C_rem * ε ^ 2 ≤ C_rem * (|I_val| / (2 * (C_rem + 1))) :=
          mul_le_mul_of_nonneg_left hε_sq hCrem_nn
      _ < (2 * (C_rem + 1)) * (|I_val| / (2 * (C_rem + 1))) :=
          mul_lt_mul_of_pos_right (by linarith only [hCrem_nn]) (by positivity)
      _ = |I_val| := mul_div_cancel₀ _ (by positivity)
  linarith only [hraw', hlt]

/-- **Rescaled Single-Exponential Noisy 2-Wave Evanescent Extraction (`0 < δ ≤ 1`):**
Choosing `ε = (navierPolyRadius / (2 exp(γ₁ L))) * δ^{1 / (2m + 3)}` and multiplying by
`exp(-γs L)` cancels `exp(γs L)` identically and yields single-exponential
`exp((2 (2m + 1) π + 1) N_idx)` amplification with polynomial `(1 + ω)^{2m + 3}` growth and
`δ^{1 / (m + 2)}` fractional power! -/
theorem navier_disjoint_twoWave_evan_bound
    {L lam mu ω M_q c_R C_G δ : ℝ} {N m N_idx n₁ n₂ m₁ m₂ : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hcR_pos : 0 < c_R) (hCG_pos : 0 < C_G)
    (hcR : c_R / (1 + ω) ≤ navierPolyRadius L lam mu M_q N ω)
    (hCG : navierGreenBoundConst L lam mu ω ≤ C_G * (1 + ω) ^ 2)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hm : m ∈ Finset.Icc 1 N) (hN1 : 1 ≤ N_idx)
    (hevan1 : (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L n₁ n₂ ^ 2)
    (hevanS : (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2)
    (hγ1_hi : wgEvanFreq L (ω / Real.sqrt mu) n₁ n₂ ≤ 2 * (N_idx : ℝ) * (Real.pi / L))
    (hμs_hi : wgTransFreq L m₁ m₂ ≤ 2 * (2 * (m : ℝ) + 1) * (N_idx : ℝ) * (Real.pi / L))
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
        δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖) :
    let ks := ω / Real.sqrt mu
    let γs := wgEvanFreq L ks m₁ m₂
    let u₁ := topFaceShearEvan L mu ω n₁ n₂
    let u₂ := topFaceShearEvan L mu ω n₂ n₁
    let w := botFaceShearEvan L mu ω m₁ m₂
    Real.exp (-γs * L) *
      |∫ x in boxSetND b3 L, (q m x - p m x) *
        (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
          2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ)| ≤
      navierEvanLinConst L M_q c_R C_G N m * (1 + ω) ^ (2 * m + 3) *
        Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
        δ ^ (1 / ((m : ℝ) + 2)) := by
  intro ks γs u₁ u₂ w
  have hω_pos : 0 < ω := hg.1
  have h1ω_ge1 : (1 : ℝ) ≤ 1 + ω := by linarith only [hω_pos]
  set γ₁ : ℝ := wgEvanFreq L ks n₁ n₂
  set M_U : ℝ := Real.exp (γ₁ * L)
  set M_W : ℝ := Real.exp (γs * L)
  set R_rad : ℝ := navierPolyRadius L lam mu M_q N ω
  have hR_pos : 0 < R_rad := navierPolyRadius_pos hL hg.2.1 hg.2.2.1 hMq N hω_pos.le
  have hR_le1 : R_rad ≤ 1 := by linarith [two_mul_navierPolyRadius_le_one L lam mu M_q N ω]
  set α_δ : ℝ := 1 / (2 * (m : ℝ) + 3)
  set ε : ℝ := (R_rad / (2 * M_U)) * δ ^ α_δ
  have hε_pos : 0 < ε := by dsimp only [ε, M_U, α_δ]; positivity
  have hδ_α_le1 : δ ^ α_δ ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 (by dsimp only [α_δ]; positivity)
  have hε_rad : ε * (2 * M_U) ≤ R_rad := by
    have h2MU_ne : (2 * M_U) ≠ 0 := by dsimp only [M_U]; positivity
    have heq : ε * (2 * M_U) = R_rad * δ ^ α_δ := by
      dsimp only [ε]; rw [mul_right_comm, div_mul_cancel₀ _ h2MU_ne]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hδ_α_le1 hR_pos.le).trans_eq (mul_one _)
  have hevan2 : ks ^ 2 ≤ wgTransFreq L n₂ n₁ ^ 2 := by rw [wgTransFreq_comm]; exact hevan1
  have hu₂_b : ∀ x ∈ closedBox3 L, ‖u₂ x‖ ≤ M_U := fun x hx => by
    have hb := norm_topFaceShearEvan_le (mu := mu) (ω := ω) hL n₂ n₁ hx
    rwa [wgEvanFreq_comm L ks n₂ n₁] at hb
  have hraw := navier_disjoint_twoWave_raw_extract hL hg hMq hδ_pos.le
    (Real.exp_pos _).le (Real.exp_pos _).le
    hε_pos hε_rad hm hq_c hq_b hp_c hp_b hmatch
    (topFaceShearEvan_contDiff L mu ω n₁ n₂) (topFaceShearEvan_contDiff L mu ω n₂ n₁)
    (fun x _ => navierLameOp_topFaceShearEvan_zero hL lam hg.2.1 hevan1 x)
    (fun x _ => navierLameOp_topFaceShearEvan_zero hL lam hg.2.1 hevan2 x)
    (topFaceShearEvan_dataOffTopFace hL lam mu ω n₁ n₂)
    (topFaceShearEvan_dataOffTopFace hL lam mu ω n₂ n₁)
    (fun x hx => norm_topFaceShearEvan_le hL n₁ n₂ hx) hu₂_b
    (botFaceShearEvan_contDiff L mu ω m₁ m₂)
    (fun x _ => navierLameOp_botFaceShearEvan_zero hL lam hg.2.1 hevanS x)
    (botFaceShearEvan_dataOffBotFace hL lam mu ω m₁ m₂)
    (fun x hx => norm_botFaceShearEvan_le hL m₁ m₂ hx) hdata
  have hstep := mul_le_mul_of_nonneg_left hraw (Real.exp_pos (-γs * L)).le
  refine hstep.trans ?_
  change Real.exp (-γs * L) *
      (navierLagWeightSum m *
        ((δ * ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) / ε ^ (2 * m + 1) +
          L ^ 3 * M_W *
            (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1)) *
            (2 * M_U) ^ (2 * m + 3) * ε ^ 2)) ≤ _
  have hcancel_γs : Real.exp (-γs * L) * M_W = 1 := by
    dsimp only [M_W]; rw [← Real.exp_add, show -γs * L + γs * L = 0 by ring, Real.exp_zero]
  have hδ_pow1 : δ / (δ ^ α_δ) ^ (2 * m + 1) = δ ^ (2 / (2 * (m : ℝ) + 3)) := by
    rw [← Real.rpow_natCast (δ ^ α_δ) (2 * m + 1), ← Real.rpow_mul hδ_pos.le,
      div_eq_iff (Real.rpow_pos_of_pos hδ_pos _).ne', ← Real.rpow_add hδ_pos]
    conv_lhs => rw [← Real.rpow_one δ]
    congr 1; dsimp only [α_δ]; push_cast
    have hden : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hδ_pow2 : (δ ^ α_δ) ^ 2 = δ ^ (2 / (2 * (m : ℝ) + 3)) := by
    rw [← Real.rpow_natCast (δ ^ α_δ) 2, ← Real.rpow_mul hδ_pos.le]
    congr 1; dsimp only [α_δ]; push_cast; ring
  have hδ_mono : δ ^ (2 / (2 * (m : ℝ) + 3)) ≤ δ ^ (1 / ((m : ℝ) + 2)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hexp_2MU : (2 * M_U) ^ (2 * m + 1) * Real.exp (N_idx : ℝ) ≤
      (2 : ℝ) ^ (2 * m + 1) *
        Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) := by
    dsimp only [M_U]
    rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : γ₁ * L ≤ 2 * (N_idx : ℝ) * Real.pi :=
      (mul_le_mul_of_nonneg_right hγ1_hi hL.le).trans_eq (by field_simp [hL.ne'])
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ))
    push_cast at h2
    linarith only [h2,
      show (2 * (m : ℝ) + 1) * (2 * (N_idx : ℝ) * Real.pi) + (N_idx : ℝ) =
        (2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ) by ring,
      show (2 * (m : ℝ) + 1) * (γ₁ * L) = ((2 * m + 1 : ℕ) : ℝ) * (γ₁ * L) by
        push_cast; ring]
  -- Bound Term 1 (`(δ * ‖embH1Vec w‖) / ε^(2m+1)`):
  have hw_H1_scaled : Real.exp (-γs * L) *
      ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖ ≤
      Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) *
        Real.exp (N_idx : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left
      (norm_embH1Vec_botFaceShearEvan_le (mu := mu) (ω := ω) hL m₁ m₂)
      (Real.exp_pos (-γs * L)).le
    have h1 : Real.exp (-γs * L) *
        (Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) * M_W) =
        Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) := by
      calc Real.exp (-γs * L) *
              (Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) * M_W)
          = Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) *
              (Real.exp (-γs * L) * M_W) := by ring
        _ = Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) := by rw [hcancel_γs, mul_one]
    have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
    have hN_exp : (N_idx : ℝ) ≤ Real.exp (N_idx : ℝ) := by
      linarith only [Real.add_one_le_exp (N_idx : ℝ)]
    have hμ_bd : 1 + 3 * wgTransFreq L m₁ m₂ ≤
        (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) * (N_idx : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hμs_hi (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith only [h3, hN_ge1]
    calc Real.exp (-γs * L) *
          ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖
        ≤ Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) := hb.trans_eq h1
      _ ≤ Real.sqrt (L ^ 3) * ((1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) * (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_bd (Real.sqrt_nonneg _)
      _ = (Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L))) * (N_idx : ℝ) := by
          ring
      _ ≤ Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) *
            Real.exp (N_idx : ℝ) :=
          mul_le_mul_of_nonneg_left hN_exp (by positivity)
  have hR_inv_pow : 1 / R_rad ^ (2 * m + 1) ≤
      (1 / c_R ^ (2 * m + 1)) * (1 + ω) ^ (2 * m + 3) := by
    have h1 : 1 / R_rad ≤ (1 + ω) / c_R :=
      (one_div_le_one_div_of_le (div_pos hcR_pos (by positivity)) hcR).trans_eq
        (one_div_div c_R (1 + ω))
    have h2 : (1 / R_rad) ^ (2 * m + 1) ≤ ((1 + ω) / c_R) ^ (2 * m + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (2 * m + 1)
    rw [one_div_pow, div_pow] at h2
    have hpow_le : (1 + ω) ^ (2 * m + 1) ≤ (1 + ω) ^ (2 * m + 3) :=
      pow_le_pow_right₀ h1ω_ge1 (by omega)
    calc 1 / R_rad ^ (2 * m + 1) ≤ (1 + ω) ^ (2 * m + 1) / c_R ^ (2 * m + 1) := h2
      _ ≤ (1 + ω) ^ (2 * m + 3) / c_R ^ (2 * m + 1) :=
          div_le_div_of_nonneg_right hpow_le (by positivity)
      _ = (1 / c_R ^ (2 * m + 1)) * (1 + ω) ^ (2 * m + 3) := by ring
  have hT1 : Real.exp (-γs * L) *
      ((δ * ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) / ε ^ (2 * m + 1)) ≤
      ((2 : ℝ) ^ (2 * m + 1) *
        (Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) / c_R ^ (2 * m + 1))) *
        (1 + ω) ^ (2 * m + 3) *
        Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
        δ ^ (1 / ((m : ℝ) + 2)) := by
    have h2MU_pos : 0 < 2 * M_U := by dsimp only [M_U]; positivity
    have hrew : Real.exp (-γs * L) *
        ((δ * ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) / ε ^ (2 * m + 1)) =
        (Real.exp (-γs * L) *
          ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) *
        (2 * M_U) ^ (2 * m + 1) * (1 / R_rad ^ (2 * m + 1)) *
        (δ / (δ ^ α_δ) ^ (2 * m + 1)) := by
      dsimp only [ε]
      rw [mul_pow, div_pow]
      field_simp [hR_pos.ne', h2MU_pos.ne', (Real.rpow_pos_of_pos hδ_pos α_δ).ne']
    rw [hrew, hδ_pow1]
    have hp12 : (Real.exp (-γs * L) *
          ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) *
        (2 * M_U) ^ (2 * m + 1) ≤
        (Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L))) *
          ((2 : ℝ) ^ (2 * m + 1) *
            Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ))) := by
      calc _ ≤ (Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L)) *
              Real.exp (N_idx : ℝ)) * (2 * M_U) ^ (2 * m + 1) :=
            mul_le_mul_of_nonneg_right hw_H1_scaled (by positivity)
        _ = (Real.sqrt (L ^ 3) * (1 + 6 * (2 * (m : ℝ) + 1) * (Real.pi / L))) *
              ((2 * M_U) ^ (2 * m + 1) * Real.exp (N_idx : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp_2MU (by positivity)
    have hp123 := mul_le_mul hp12 hR_inv_pow (by positivity) (by positivity)
    exact (mul_le_mul hp123 hδ_mono (by positivity) (by positivity)).trans_eq (by ring)
  -- Bound Term 2 (`L³ * M_W * C_rem_G * (2 M_U)^(2m+3) * ε²`):
  have hG_bd : navierGreenBoundConst L lam mu ω + 1 ≤ (C_G + 2) * (1 + ω) ^ (2 * m + 3) := by
    have h1 : navierGreenBoundConst L lam mu ω + 1 ≤ (C_G + 2) * (1 + ω) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (1 + ω) ^ 2 := by nlinarith only [h1ω_ge1]
      nlinarith only [hCG, hsq1]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1ω_ge1 (by omega)) (by positivity))
  have hT2 : Real.exp (-γs * L) *
      (L ^ 3 * M_W *
        (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
          (navierGreenBoundConst L lam mu ω + 1)) *
        (2 * M_U) ^ (2 * m + 3) * ε ^ 2) ≤
      ((2 : ℝ) ^ (2 * m + 1) *
        (L ^ 3 * (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 2)))) *
        (1 + ω) ^ (2 * m + 3) *
        Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
        δ ^ (1 / ((m : ℝ) + 2)) := by
    have h2MU_pos : 0 < 2 * M_U := by dsimp only [M_U]; positivity
    have hrew : Real.exp (-γs * L) *
        (L ^ 3 * M_W *
          (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
            (navierGreenBoundConst L lam mu ω + 1)) *
          (2 * M_U) ^ (2 * m + 3) * ε ^ 2) =
        (Real.exp (-γs * L) * M_W) * L ^ 3 *
          (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2) *
          (navierGreenBoundConst L lam mu ω + 1) *
          R_rad ^ 2 * (2 * M_U) ^ (2 * m + 1) * (δ ^ α_δ) ^ 2 := by
      dsimp only [ε]
      have hcancel2 : (2 * M_U) ^ 2 * (R_rad / (2 * M_U)) ^ 2 = R_rad ^ 2 := by
        rw [← mul_pow, mul_div_cancel₀ _ h2MU_pos.ne']
      calc Real.exp (-γs * L) *
            (L ^ 3 * M_W *
              (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
                (navierGreenBoundConst L lam mu ω + 1)) *
              (2 * M_U) ^ (2 * m + 3) * (R_rad / (2 * M_U) * δ ^ α_δ) ^ 2)
          = (Real.exp (-γs * L) * M_W) * L ^ 3 *
              (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2) *
              (navierGreenBoundConst L lam mu ω + 1) *
              ((2 * M_U) ^ 2 * (R_rad / (2 * M_U)) ^ 2) *
              (2 * M_U) ^ (2 * m + 1) * (δ ^ α_δ) ^ 2 := by
            rw [show (2 * m + 3 : ℕ) = (2 * m + 1) + 2 by omega,
              pow_add (2 * M_U) (2 * m + 1) 2,
              mul_pow (R_rad / (2 * M_U)) (δ ^ α_δ) 2]
            ring
        _ = (Real.exp (-γs * L) * M_W) * L ^ 3 *
              (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2) *
              (navierGreenBoundConst L lam mu ω + 1) *
              R_rad ^ 2 * (2 * M_U) ^ (2 * m + 1) * (δ ^ α_δ) ^ 2 := by
            rw [hcancel2]
    rw [hrew, hcancel_γs, one_mul, hδ_pow2]
    have hR2_le1 : R_rad ^ 2 ≤ 1 := by nlinarith only [hR_pos, hR_le1]
    have hMU_exp : (2 * M_U) ^ (2 * m + 1) ≤
        (2 : ℝ) ^ (2 * m + 1) *
          Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (N_idx : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
      exact (le_mul_of_one_le_right (by positivity) hexp1).trans hexp_2MU
    have hA := mul_le_mul hG_bd hR2_le1 (sq_nonneg R_rad) (by positivity)
    rw [mul_one] at hA
    have hB := mul_le_mul hA hMU_exp (by positivity) (by positivity)
    have hC := mul_le_mul hB hδ_mono (by positivity) (by positivity)
    calc L ^ 3 * (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2) *
          (navierGreenBoundConst L lam mu ω + 1) *
          R_rad ^ 2 * (2 * M_U) ^ (2 * m + 1) * δ ^ (2 / (2 * (m : ℝ) + 3))
        = (L ^ 3 * (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2)) *
            ((navierGreenBoundConst L lam mu ω + 1) * R_rad ^ 2 *
              (2 * M_U) ^ (2 * m + 1) * δ ^ (2 / (2 * (m : ℝ) + 3))) := by ring
      _ ≤ (L ^ 3 * (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2)) *
            ((C_G + 2) * (1 + ω) ^ (2 * m + 3) *
              ((2 : ℝ) ^ (2 * m + 1) *
                Real.exp ((2 * (2 * (m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ))) *
              δ ^ (1 / ((m : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by ring
  have hw_le : navierLagWeightSum m ≤ navierLagWeightSum m + 1 := by linarith
  have hsum := add_le_add hT1 hT2
  have hdist : Real.exp (-γs * L) *
      (navierLagWeightSum m *
        ((δ * ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) / ε ^ (2 * m + 1) +
          L ^ 3 * M_W *
            (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1)) *
            (2 * M_U) ^ (2 * m + 3) * ε ^ 2)) =
      navierLagWeightSum m *
        (Real.exp (-γs * L) *
          ((δ * ‖embH1Vec L hL w (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖) / ε ^ (2 * m + 1)) +
        Real.exp (-γs * L) *
          (L ^ 3 * M_W *
            (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1)) *
            (2 * M_U) ^ (2 * m + 3) * ε ^ 2)) := by ring
  rw [hdist]
  have hmul := mul_le_mul hw_le hsum
    (by
      have hG := navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hω_pos.le
      positivity)
    (by have := navierLagWeightSum_nonneg m; positivity)
  refine hmul.trans_eq ?_
  unfold navierEvanLinConst
  ring

/-! ### Section 3: 2-Wave Evanescent Frequency Tuning, Rate Gap & Pure-`cos × cos` Isolation -/

/-- Exact 2-wave evanescent Laplace rate-matching constant `c_t` such that choosing
`D = ⌊√(c_t * N_idx)⌋`, `K = N_idx - D`, `As = 2m N_idx + K + P`, `Bs = 2m K + N_idx + Q`
satisfies `(2m + 1) γ₁ - γs = 1 + n_lap + O(U² / √N_idx)`. -/
noncomputable def navierEvanTargetC (m : ℕ) (L : ℝ) (P Q n_lap : ℕ) : ℝ :=
  ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) *
    (Real.sqrt 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + ((P : ℝ) + (Q : ℝ)))

lemma navierEvanTargetC_pos {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) (P Q n_lap : ℕ) :
    0 < navierEvanTargetC m L P Q n_lap := by
  unfold navierEvanTargetC
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  positivity

lemma navierEvanTargetC_le {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) (P Q n_lap : ℕ) :
    navierEvanTargetC m L P Q n_lap ≤
      3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) := by
  unfold navierEvanTargetC
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrat : (2 * (m : ℝ) + 1) / (2 * (m : ℝ)) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hm1]
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hLp : 0 < (L / Real.pi) * (1 + (n_lap : ℝ)) := by positivity
  have hPQ : (0 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by positivity
  have hinner : Real.sqrt 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + ((P : ℝ) + (Q : ℝ)) ≤
      2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + ((P : ℝ) + (Q : ℝ)) := by
    nlinarith only [hsq2, hLp]
  have hmul := mul_le_mul hrat hinner (by positivity) (by norm_num)
  linarith only [hmul, hPQ]

/-- Basic mode, evanescence, and frequency bounds for the 2-wave scheme (plain `ℕ` parameters,
zero `Nat.floor` in scope!). -/
private lemma navier_evan_basic_bounds {L ks c_t : ℝ} {m P Q N D K As Bs : ℕ}
    (hL : 0 < L) (_hks : 0 ≤ ks) (hm : 1 ≤ m)
    (_hct_nn : 0 ≤ c_t) (hct_N : 16 * c_t ≤ (N : ℝ))
    (hN16 : 16 ≤ N)
    (hRk_N : ks * L / Real.pi ≤ (N : ℝ) / 16)
    (hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 16)
    (hD_le_r : (D : ℝ) ≤ Real.sqrt (c_t * (N : ℝ)))
    (hK_eq : K = N - D)
    (hAs_eq : As = 2 * m * N + K + P)
    (hBs_eq : Bs = 2 * m * K + N + Q) :
    1 ≤ K ∧ K ≤ N ∧ 3 * N ≤ 4 * K ∧ 1 ≤ As ∧ 1 ≤ Bs ∧
    ks ^ 2 ≤ wgTransFreq L (N - 1) (K - 1) ^ 2 ∧
    ks ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 ∧
    (N : ℝ) * (Real.pi / L) ≤ wgEvanFreq L ks (N - 1) (K - 1) ∧
    (2 * (m : ℝ) + 1) * (N : ℝ) * (Real.pi / L) ≤ wgEvanFreq L ks (As - 1) (Bs - 1) ∧
    wgEvanFreq L ks (N - 1) (K - 1) ≤ 2 * (N : ℝ) * (Real.pi / L) ∧
    wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (2 * (m : ℝ) + 1) * (N : ℝ) * (Real.pi / L) ∧
    (1 / 8 : ℝ) ≤ ((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ)) /
      (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2)) := by
  set R_k : ℝ := ks * L / Real.pi
  have hRk_nn : 0 ≤ R_k := by dsimp only [R_k]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set m_tot : ℝ := 2 * (m : ℝ) + 1
  have hmt_ge3 : (3 : ℝ) ≤ m_tot := by dsimp only [m_tot]; linarith only [hm1]
  have hD_le_N4 : (D : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 : Real.sqrt (c_t * (N : ℝ)) ≤ Real.sqrt (((N : ℝ) / 4) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [hct_N, hN_pos])
    rw [Real.sqrt_sq (by positivity)] at h1
    exact hD_le_r.trans h1
  have h4D_le_N : 4 * D ≤ N := by exact_mod_cast (by linarith only [hD_le_N4] : (4 * D : ℝ) ≤ N)
  have hD_le_N : D ≤ N := by omega
  have hK1 : 1 ≤ K := by omega
  have hKN : K ≤ N := by omega
  have h3N : 3 * N ≤ 4 * K := by omega
  have hA1 : 1 ≤ As := by
    have : 1 ≤ 2 * m * N := Nat.mul_pos (by omega) (by omega)
    omega
  have hB1 : 1 ≤ Bs := by omega
  have hK_c : (K : ℝ) = (N : ℝ) - (D : ℝ) := by rw [hK_eq, Nat.cast_sub hD_le_N]
  have hK_lo : (3 / 4 : ℝ) * (N : ℝ) ≤ (K : ℝ) := by linarith only [hK_c, hD_le_N4]
  have hK_hi : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hA_c : (As : ℝ) = 2 * (m : ℝ) * (N : ℝ) + (K : ℝ) + (P : ℝ) := by
    rw [hAs_eq]; push_cast; ring
  have hB_c : (Bs : ℝ) = 2 * (m : ℝ) * (K : ℝ) + (N : ℝ) + (Q : ℝ) := by
    rw [hBs_eq]; push_cast; ring
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hA_lo : (3 / 4 : ℝ) * m_tot * (N : ℝ) ≤ (As : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hA_c, hK_lo, hP_nn, hm1, hN_pos]
  have hB_lo : (3 / 4 : ℝ) * m_tot * (N : ℝ) ≤ (Bs : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hB_c, hK_lo, hQ_nn, hm1, hN_pos]
  have hA_hi : (As : ℝ) ≤ (5 / 4 : ℝ) * m_tot * (N : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hA_c, hK_hi, hPQ_N, hQ_nn, hm1, hN_pos]
  have hB_hi : (Bs : ℝ) ≤ (5 / 4 : ℝ) * m_tot * (N : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hB_c, hK_hi, hPQ_N, hP_nn, hm1, hN_pos]
  have hμ1_eq : wgTransFreq L (N - 1) (K - 1) =
      (Real.pi / L) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) := by
    unfold wgTransFreq
    have hNc : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
    have hKc : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub hK1]; push_cast; ring
    rw [hNc, hKc]
  have hμs_eq : wgTransFreq L (As - 1) (Bs - 1) =
      (Real.pi / L) * Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) := by
    unfold wgTransFreq
    have hAc : ((As - 1 : ℕ) : ℝ) + 1 = (As : ℝ) := by rw [Nat.cast_sub hA1]; push_cast; ring
    have hBc : ((Bs - 1 : ℕ) : ℝ) + 1 = (Bs : ℝ) := by rw [Nat.cast_sub hB1]; push_cast; ring
    rw [hAc, hBc]
  have hks_eq : ks = (Real.pi / L) * R_k := by
    dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
  have hrad1_lo : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 := by
    nlinarith only [hK_lo, hRk_N, hRk_nn, hN_pos]
  have hrad1_hi : (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by
    nlinarith only [hK_hi, hN_pos, sq_nonneg R_k]
  have hrads_lo : (m_tot * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2 := by
    have hmN : (N : ℝ) ≤ m_tot * (N : ℝ) := by nlinarith only [hmt_ge3, hN_pos]
    have hRk_m : R_k ≤ m_tot * (N : ℝ) / 16 := by linarith only [hRk_N, hmN]
    nlinarith only [hA_lo, hB_lo, hRk_m, hRk_nn, hmt_ge3, hN_pos]
  have hrads_hi : (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 ≤ (2 * m_tot * (N : ℝ)) ^ 2 := by
    nlinarith only [hA_hi, hB_hi, hmt_ge3, hN_pos]
  have hevan1 : ks ^ 2 ≤ wgTransFreq L (N - 1) (K - 1) ^ 2 := by
    rw [hks_eq, hμ1_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hrad1_lo, sq_nonneg (N : ℝ)]) (sq_nonneg _)
  have hevanS : ks ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 := by
    rw [hks_eq, hμs_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hrads_lo, sq_nonneg (m_tot * (N : ℝ))])
      (sq_nonneg _)
  have hγ1_eq : wgEvanFreq L ks (N - 1) (K - 1) =
      (Real.pi / L) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2) := by
    unfold wgEvanFreq
    rw [hμ1_eq, hks_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_sub,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hγs_eq : wgEvanFreq L ks (As - 1) (Bs - 1) =
      (Real.pi / L) * Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2) := by
    unfold wgEvanFreq
    rw [hμs_eq, hks_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_sub,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hγ1_lo : (N : ℝ) * (Real.pi / L) ≤ wgEvanFreq L ks (N - 1) (K - 1) := by
    rw [hγ1_eq, mul_comm (N : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt hrad1_lo)
  have hγs_lo : m_tot * (N : ℝ) * (Real.pi / L) ≤ wgEvanFreq L ks (As - 1) (Bs - 1) := by
    rw [hγs_eq, show m_tot * (N : ℝ) * (Real.pi / L) = (Real.pi / L) * (m_tot * (N : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hrads_lo)
  have hγ1_hi : wgEvanFreq L ks (N - 1) (K - 1) ≤ 2 * (N : ℝ) * (Real.pi / L) := by
    rw [hγ1_eq, show 2 * (N : ℝ) * (Real.pi / L) = (Real.pi / L) * (2 * (N : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.sqrt_le_sqrt hrad1_hi).trans_eq (Real.sqrt_sq (by positivity))
  have hμs_hi : wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * m_tot * (N : ℝ) * (Real.pi / L) := by
    rw [hμs_eq, show 2 * m_tot * (N : ℝ) * (Real.pi / L) =
      (Real.pi / L) * (2 * m_tot * (N : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.sqrt_le_sqrt hrads_hi).trans_eq (Real.sqrt_sq (by positivity))
  have hamp_lo : (1 / 8 : ℝ) ≤ ((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ)) /
      (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2)) := by
    have hrs_hi : Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) ≤ 2 * m_tot * (N : ℝ) :=
      (Real.sqrt_le_sqrt hrads_hi).trans_eq (Real.sqrt_sq (by positivity))
    have hr1_hi : Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) ≤ 2 * (N : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith only [hK_hi, hN_pos])).trans_eq
        (Real.sqrt_sq (by positivity))
    have hAs_pos : (0 : ℝ) < (As : ℝ) := lt_of_lt_of_le (by positivity) hA_lo
    have hrs_pos : 0 < Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hr1_pos : 0 < Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (mul_pos hrs_pos hr1_pos)]
    have hden_le : Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) ≤ 4 * m_tot * (N : ℝ) ^ 2 := by
      calc _ ≤ (2 * m_tot * (N : ℝ)) * (2 * (N : ℝ)) :=
            mul_le_mul hrs_hi hr1_hi hr1_pos.le (by positivity)
        _ = 4 * m_tot * (N : ℝ) ^ 2 := by ring
    have hnum_ge : m_tot * (N : ℝ) ^ 2 ≤ (As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ) := by
      have h1 : ((3 / 4 : ℝ) * m_tot * (N : ℝ)) * ((3 / 4 : ℝ) * (N : ℝ)) ≤
          (As : ℝ) * (K : ℝ) :=
        mul_le_mul hA_lo hK_lo (by positivity) (by positivity)
      have h2 : ((3 / 4 : ℝ) * m_tot * (N : ℝ)) * (N : ℝ) ≤ (Bs : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hB_lo hN_pos.le
      nlinarith only [h1, h2, hmt_ge3, sq_nonneg (N : ℝ)]
    have hmN2 : 0 ≤ m_tot * (N : ℝ) ^ 2 := by positivity
    linarith only [hden_le, hnum_ge, hmN2]
  exact ⟨hK1, hKN, h3N, hA1, hB1, hevan1, hevanS, hγ1_lo, hγs_lo, hγ1_hi, hμs_hi, hamp_lo⟩

/-- Extracted denominator error bound `|2 m_tot √2 N - (m_tot g₁ + g_s)| ≤ 12 m_tot² U √N`
for `navier_evan_rate_gap` (keeps heartbeat usage well below 20k). -/
private lemma navier_rate_den_diff_le {m_tot U R_k : ℝ} {m N D K As Bs P Q : ℕ}
    (hmt_def : m_tot = 2 * (m : ℝ) + 1) (hmt_ge3 : (3 : ℝ) ≤ m_tot)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hsqN_ge4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ))
    (hU_ge1 : (1 : ℝ) ≤ U) (hPQ_le_U : (P : ℝ) + (Q : ℝ) ≤ U)
    (hRk_nn : 0 ≤ R_k) (hRk_N : R_k ≤ (N : ℝ) / 16) (hRk_le_U : R_k ≤ U)
    (hD_le_N4 : (D : ℝ) ≤ (N : ℝ) / 4) (hD_le_U : (D : ℝ) ≤ U * Real.sqrt (N : ℝ))
    (hK_c : (K : ℝ) = (N : ℝ) - (D : ℝ))
    (hA_c : (As : ℝ) = 2 * (m : ℝ) * (N : ℝ) + (K : ℝ) + (P : ℝ))
    (hB_c : (Bs : ℝ) = 2 * (m : ℝ) * (K : ℝ) + (N : ℝ) + (Q : ℝ))
    (hA_hi : (As : ℝ) ≤ (5 / 4 : ℝ) * m_tot * (N : ℝ))
    (hB_hi : (Bs : ℝ) ≤ (5 / 4 : ℝ) * m_tot * (N : ℝ))
    (hrad1_lo : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2)
    (hrads_lo : (m_tot * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2) :
    let g1 := Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2)
    let gs := Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2)
    |2 * m_tot * Real.sqrt 2 * (N : ℝ) - (m_tot * g1 + gs)| ≤
      12 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) := by
  intro g1 gs
  have hmt_pos : 0 < m_tot := lt_of_lt_of_le (by norm_num) hmt_ge3
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hg1_lo : (N : ℝ) ≤ g1 :=
    (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt hrad1_lo)
  have hgs_lo : m_tot * (N : ℝ) ≤ gs :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hrads_lo)
  have hsp : 2 * m_tot * Real.sqrt 2 * (N : ℝ) - (m_tot * g1 + gs) =
      -(m_tot * (g1 - Real.sqrt 2 * (N : ℝ))) - (gs - m_tot * Real.sqrt 2 * (N : ℝ)) := by ring
  rw [hsp]
  have hg1_err : |g1 - Real.sqrt 2 * (N : ℝ)| ≤ 2 * U * Real.sqrt (N : ℝ) := by
    have hp : 0 < g1 + Real.sqrt 2 * (N : ℝ) := by nlinarith only [hg1_lo, hsq2_ge1, hN_pos]
    have hden_ge : 2 * (N : ℝ) ≤ g1 + Real.sqrt 2 * (N : ℝ) := by
      nlinarith only [hg1_lo, hsq2_ge1, hN_pos]
    have hnum : g1 ^ 2 - (Real.sqrt 2 * (N : ℝ)) ^ 2 =
        -(2 * (N : ℝ) * (D : ℝ) - (D : ℝ) ^ 2 + R_k ^ 2) := by
      dsimp only [g1]
      rw [Real.sq_sqrt (le_trans (sq_nonneg _) hrad1_lo), mul_pow,
        Real.sq_sqrt zero_le_two, hK_c]
      ring
    have hquot : g1 - Real.sqrt 2 * (N : ℝ) =
        -(2 * (N : ℝ) * (D : ℝ) - (D : ℝ) ^ 2 + R_k ^ 2) / (g1 + Real.sqrt 2 * (N : ℝ)) := by
      rw [eq_div_iff hp.ne', ← hnum]; ring
    rw [hquot, abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
    have hab : |2 * (N : ℝ) * (D : ℝ) - (D : ℝ) ^ 2 + R_k ^ 2| ≤
        2 * (N : ℝ) * (D : ℝ) + R_k ^ 2 := by
      rw [abs_of_nonneg (by nlinarith only [hD_le_N4, hD_nn, hN_pos, sq_nonneg R_k])]
      nlinarith only [sq_nonneg (D : ℝ)]
    have hRk2_bd : R_k ^ 2 ≤ 2 * (N : ℝ) * (U * Real.sqrt (N : ℝ)) := by
      have h1 : R_k ^ 2 ≤ (N : ℝ) * U := by nlinarith only [hRk_N, hRk_le_U, hRk_nn, hN_pos]
      have h2 : (1 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith only [hsqN_ge4]
      calc R_k ^ 2 ≤ (N : ℝ) * U := h1
        _ ≤ ((N : ℝ) * U) * (2 * Real.sqrt (N : ℝ)) := le_mul_of_one_le_right (by positivity) h2
        _ = 2 * (N : ℝ) * (U * Real.sqrt (N : ℝ)) := by ring
    have hDN : 2 * (N : ℝ) * (D : ℝ) ≤ 2 * (N : ℝ) * (U * Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hD_le_U (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hden_ge
      (by positivity : 0 ≤ 2 * U * Real.sqrt (N : ℝ))
    linarith only [hab, hDN, hRk2_bd, hmul,
      show (2 * U * Real.sqrt (N : ℝ)) * (2 * (N : ℝ)) =
        4 * (N : ℝ) * (U * Real.sqrt (N : ℝ)) by ring]
  have hgs_err : |gs - m_tot * Real.sqrt 2 * (N : ℝ)| ≤
      10 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) := by
    have hmN_pos : 0 < m_tot * (N : ℝ) := mul_pos hmt_pos hN_pos
    have hp : 0 < gs + m_tot * Real.sqrt 2 * (N : ℝ) := by
      nlinarith only [hgs_lo, hsq2_ge1, hmN_pos]
    have hden_ge : 2 * m_tot * (N : ℝ) ≤ gs + m_tot * Real.sqrt 2 * (N : ℝ) := by
      nlinarith only [hgs_lo, hsq2_ge1, hmN_pos]
    have hnum : gs ^ 2 - (m_tot * Real.sqrt 2 * (N : ℝ)) ^ 2 =
        ((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ)) +
        ((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ)) - R_k ^ 2 := by
      dsimp only [gs]
      rw [Real.sq_sqrt (le_trans (sq_nonneg _) hrads_lo), mul_pow, mul_pow,
        Real.sq_sqrt zero_le_two]
      ring
    have hquot : gs - m_tot * Real.sqrt 2 * (N : ℝ) =
        (((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ)) +
          ((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ)) - R_k ^ 2) /
        (gs + m_tot * Real.sqrt 2 * (N : ℝ)) := by
      rw [eq_div_iff hp.ne', ← hnum]; ring
    rw [hquot, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have hAd : |(As : ℝ) - m_tot * (N : ℝ)| ≤ 2 * U * Real.sqrt (N : ℝ) := by
      have heq : (As : ℝ) - m_tot * (N : ℝ) = -(D : ℝ) + (P : ℝ) := by
        rw [hmt_def, hA_c, hK_c]; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg hD_nn, abs_of_nonneg hP_nn]
      have hPU : (P : ℝ) ≤ U * Real.sqrt (N : ℝ) := by
        nlinarith only [hPQ_le_U, hQ_nn, hsqN_ge4, hU_ge1]
      linarith only [hD_le_U, hPU]
    have hBd : |(Bs : ℝ) - m_tot * (N : ℝ)| ≤ 2 * m_tot * U * Real.sqrt (N : ℝ) := by
      have heq : (Bs : ℝ) - m_tot * (N : ℝ) = -(2 * (m : ℝ) * (D : ℝ)) + (Q : ℝ) := by
        rw [hmt_def, hB_c, hK_c]; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hQ_nn]
      have h1 : 2 * (m : ℝ) * (D : ℝ) ≤ m_tot * (U * Real.sqrt (N : ℝ)) :=
        mul_le_mul (by linarith only [hmt_def]) hD_le_U hD_nn hmt_pos.le
      have h2 : (Q : ℝ) ≤ m_tot * (U * Real.sqrt (N : ℝ)) := by
        have hQU : (Q : ℝ) ≤ U := by linarith only [hPQ_le_U, hP_nn]
        have hms : (1 : ℝ) ≤ m_tot * Real.sqrt (N : ℝ) := by nlinarith only [hmt_ge3, hsqN_ge4]
        calc (Q : ℝ) ≤ U := hQU
          _ ≤ U * (m_tot * Real.sqrt (N : ℝ)) := le_mul_of_one_le_right (by positivity) hms
          _ = m_tot * (U * Real.sqrt (N : ℝ)) := by ring
      linarith only [h1, h2,
        show 2 * m_tot * U * Real.sqrt (N : ℝ) = 2 * (m_tot * (U * Real.sqrt (N : ℝ))) by ring]
    have hAs_s : |(As : ℝ) + m_tot * (N : ℝ)| ≤ 3 * m_tot * (N : ℝ) := by
      rw [abs_of_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) As, hmN_pos])]
      linarith only [hA_hi, hmN_pos]
    have hBs_s : |(Bs : ℝ) + m_tot * (N : ℝ)| ≤ 3 * m_tot * (N : ℝ) := by
      rw [abs_of_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) Bs, hmN_pos])]
      linarith only [hB_hi, hmN_pos]
    have hpA : |((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ))| ≤
        6 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := by
      rw [abs_mul]
      have hm2 : m_tot ≤ m_tot ^ 2 := by nlinarith only [hmt_ge3]
      calc |(As : ℝ) - m_tot * (N : ℝ)| * |(As : ℝ) + m_tot * (N : ℝ)|
          ≤ (2 * U * Real.sqrt (N : ℝ)) * (3 * m_tot * (N : ℝ)) :=
            mul_le_mul hAd hAs_s (abs_nonneg _) (by positivity)
        _ = m_tot * (6 * U * Real.sqrt (N : ℝ) * (N : ℝ)) := by ring
        _ ≤ m_tot ^ 2 * (6 * U * Real.sqrt (N : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hm2 (by positivity)
        _ = 6 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := by ring
    have hpB : |((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ))| ≤
        6 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hBd hBs_s (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hpR : |R_k ^ 2| ≤ 8 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := by
      rw [abs_of_nonneg (sq_nonneg R_k)]
      have h1 : R_k ^ 2 ≤ U * (N : ℝ) := by nlinarith only [hRk_N, hRk_le_U, hRk_nn, hN_pos]
      have h2 : (1 : ℝ) ≤ 8 * m_tot ^ 2 * Real.sqrt (N : ℝ) := by
        nlinarith only [hmt_ge3, hsqN_ge4]
      calc R_k ^ 2 ≤ U * (N : ℝ) := h1
        _ ≤ (U * (N : ℝ)) * (8 * m_tot ^ 2 * Real.sqrt (N : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = 8 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := by ring
    have ht1 := abs_sub
      (((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ)) +
        ((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ)))
      (R_k ^ 2)
    have ht2 := abs_add_le
      (((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ)))
      (((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ)))
    have hsum_num : |((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ)) +
        ((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ)) - R_k ^ 2| ≤
        20 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := by
      linarith only [ht1, ht2, hpA, hpB, hpR]
    have hmt3 : m_tot ^ 2 ≤ m_tot ^ 3 := by
      have h1 : (1 : ℝ) ≤ m_tot := by linarith only [hmt_ge3]
      nlinarith only [h1, sq_nonneg m_tot]
    calc |((As : ℝ) - m_tot * (N : ℝ)) * ((As : ℝ) + m_tot * (N : ℝ)) +
            ((Bs : ℝ) - m_tot * (N : ℝ)) * ((Bs : ℝ) + m_tot * (N : ℝ)) - R_k ^ 2|
        ≤ 20 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) * (N : ℝ) := hsum_num
      _ = m_tot ^ 2 * (20 * U * Real.sqrt (N : ℝ) * (N : ℝ)) := by ring
      _ ≤ m_tot ^ 3 * (20 * U * Real.sqrt (N : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hmt3 (by positivity)
      _ = (10 * m_tot ^ 2 * U * Real.sqrt (N : ℝ)) * (2 * m_tot * (N : ℝ)) := by ring
      _ ≤ (10 * m_tot ^ 2 * U * Real.sqrt (N : ℝ)) * (gs + m_tot * Real.sqrt 2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hm_g1 : |-(m_tot * (g1 - Real.sqrt 2 * (N : ℝ)))| ≤
      2 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) := by
    rw [abs_neg, abs_mul, abs_of_pos hmt_pos]
    have hm2 : m_tot ≤ m_tot ^ 2 := by nlinarith only [hmt_ge3]
    calc m_tot * |g1 - Real.sqrt 2 * (N : ℝ)|
        ≤ m_tot * (2 * U * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hg1_err hmt_pos.le
      _ ≤ m_tot ^ 2 * (2 * U * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = 2 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) := by ring
  exact (abs_sub _ _).trans (by linarith only [hm_g1, hgs_err])

/-- Exact `O((2m + 1) U² / √N)` rate-gap bound for `(2m + 1) γ₁ - γs - (1 + n_lap)`
(plain `ℕ` parameters, zero `Nat.floor` in scope!). -/
private lemma navier_evan_rate_gap {L ks : ℝ} {m P Q n_lap N D K As Bs : ℕ}
    (hL : 0 < L) (_hks : 0 ≤ ks) (hm : 1 ≤ m)
    (hN16 : 16 ≤ N)
    (hct_N : 16 * navierEvanTargetC m L P Q n_lap ≤ (N : ℝ))
    (hRk_N : ks * L / Real.pi ≤ (N : ℝ) / 16)
    (hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 16)
    (hD_le_r : (D : ℝ) ≤ Real.sqrt (navierEvanTargetC m L P Q n_lap * (N : ℝ)))
    (hD_gt_r : Real.sqrt (navierEvanTargetC m L P Q n_lap * (N : ℝ)) - 1 < (D : ℝ))
    (hK_eq : K = N - D)
    (hAs_eq : As = 2 * m * N + K + P)
    (hBs_eq : Bs = 2 * m * K + N + Q)
    (hK1 : 1 ≤ K) (hA1 : 1 ≤ As) (hB1 : 1 ≤ Bs) :
    let c_t := navierEvanTargetC m L P Q n_lap
    let U := c_t + ks * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1
    |(2 * (m : ℝ) + 1) * wgEvanFreq L ks (N - 1) (K - 1) -
      wgEvanFreq L ks (As - 1) (Bs - 1) - (1 + (n_lap : ℝ))| ≤
      (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * U ^ 2 / Real.sqrt (N : ℝ) := by
  intro c_t U
  set R_k : ℝ := ks * L / Real.pi
  set m_tot : ℝ := 2 * (m : ℝ) + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmt_ge3 : (3 : ℝ) ≤ m_tot := by dsimp only [m_tot]; linarith only [hm1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith only [h16] : (4 : ℝ) ^ 2 ≤ (N : ℝ)))
  have hsqN2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hct_pos : 0 < c_t := navierEvanTargetC_pos hm hL P Q n_lap
  have hRk_nn : 0 ≤ R_k := by dsimp only [R_k]; positivity
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hU_ge1 : (1 : ℝ) ≤ U := by
    dsimp only [U]; linarith only [hct_pos, hRk_nn, hP_nn, hQ_nn]
  have hPQ_le_U : (P : ℝ) + (Q : ℝ) ≤ U := by
    dsimp only [U]; linarith only [hct_pos, hRk_nn]
  have hRk_le_U : R_k ≤ U := by
    dsimp only [U]; linarith only [hct_pos, hP_nn, hQ_nn]
  have hD_le_N4 : (D : ℝ) ≤ (N : ℝ) / 4 := by
    have h1 : Real.sqrt (c_t * (N : ℝ)) ≤ Real.sqrt (((N : ℝ) / 4) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [hct_N, hN_pos])
    rw [Real.sqrt_sq (by positivity)] at h1
    exact hD_le_r.trans h1
  have hD_le_N : D ≤ N := by
    have : 4 * D ≤ N := by exact_mod_cast (by linarith only [hD_le_N4] : (4 * D : ℝ) ≤ N)
    omega
  have hK_c : (K : ℝ) = (N : ℝ) - (D : ℝ) := by rw [hK_eq, Nat.cast_sub hD_le_N]
  have hK_lo : (3 / 4 : ℝ) * (N : ℝ) ≤ (K : ℝ) := by linarith only [hK_c, hD_le_N4]
  have hK_hi : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K ≤ N)
  have hA_c : (As : ℝ) = 2 * (m : ℝ) * (N : ℝ) + (K : ℝ) + (P : ℝ) := by
    rw [hAs_eq]; push_cast; ring
  have hB_c : (Bs : ℝ) = 2 * (m : ℝ) * (K : ℝ) + (N : ℝ) + (Q : ℝ) := by
    rw [hBs_eq]; push_cast; ring
  have hA_lo : (3 / 4 : ℝ) * m_tot * (N : ℝ) ≤ (As : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hA_c, hK_lo, hP_nn, hm1, hN_pos]
  have hB_lo : (3 / 4 : ℝ) * m_tot * (N : ℝ) ≤ (Bs : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hB_c, hK_lo, hQ_nn, hm1, hN_pos]
  have hA_hi : (As : ℝ) ≤ (5 / 4 : ℝ) * m_tot * (N : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hA_c, hK_hi, hPQ_N, hQ_nn, hm1, hN_pos]
  have hB_hi : (Bs : ℝ) ≤ (5 / 4 : ℝ) * m_tot * (N : ℝ) := by
    dsimp only [m_tot]; nlinarith only [hB_c, hK_hi, hPQ_N, hP_nn, hm1, hN_pos]
  set g1 : ℝ := Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2)
  set gs : ℝ := Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2)
  have hrad1_lo : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 := by
    nlinarith only [hK_lo, hRk_N, hRk_nn, hN_pos]
  have hrads_lo : (m_tot * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2 := by
    have hmN : (N : ℝ) ≤ m_tot * (N : ℝ) := by nlinarith only [hmt_ge3, hN_pos]
    have hRk_m : R_k ≤ m_tot * (N : ℝ) / 16 := by linarith only [hRk_N, hmN]
    nlinarith only [hA_lo, hB_lo, hRk_m, hRk_nn, hmt_ge3, hN_pos]
  have hg1_lo : (N : ℝ) ≤ g1 := by
    dsimp only [g1]; exact (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt hrad1_lo)
  have hgs_lo : m_tot * (N : ℝ) ≤ gs := by
    dsimp only [gs]; exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hrads_lo)
  have hks_eq : ks = (Real.pi / L) * R_k := by
    dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
  have hγ1_eq : wgEvanFreq L ks (N - 1) (K - 1) = (Real.pi / L) * g1 := by
    have hμ1_eq : wgTransFreq L (N - 1) (K - 1) =
        (Real.pi / L) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) := by
      unfold wgTransFreq
      have hNc : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
      have hKc : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by rw [Nat.cast_sub hK1]; push_cast; ring
      rw [hNc, hKc]
    unfold wgEvanFreq
    rw [hμ1_eq, hks_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_sub,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hγs_eq : wgEvanFreq L ks (As - 1) (Bs - 1) = (Real.pi / L) * gs := by
    have hμs_eq : wgTransFreq L (As - 1) (Bs - 1) =
        (Real.pi / L) * Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) := by
      unfold wgTransFreq
      have hAc : ((As - 1 : ℕ) : ℝ) + 1 = (As : ℝ) := by rw [Nat.cast_sub hA1]; push_cast; ring
      have hBc : ((Bs - 1 : ℕ) : ℝ) + 1 = (Bs : ℝ) := by rw [Nat.cast_sub hB1]; push_cast; ring
      rw [hAc, hBc]
    unfold wgEvanFreq
    rw [hμs_eq, hks_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_sub,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  set T_tgt : ℝ := (L / Real.pi) * (1 + (n_lap : ℝ))
  have hT_nn : 0 ≤ T_tgt := by dsimp only [T_tgt]; positivity
  have hT_eq : (Real.pi / L) * T_tgt = 1 + (n_lap : ℝ) := by
    dsimp only [T_tgt]; field_simp [hL.ne', Real.pi_ne_zero]
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hT_le_U : T_tgt ≤ U := by
    have h1 : (1 : ℝ) ≤ m_tot / (2 * (m : ℝ)) := by
      rw [one_le_div (by positivity)]; dsimp only [m_tot]; linarith
    have hT_ct : T_tgt ≤ c_t := by
      dsimp only [c_t]; unfold navierEvanTargetC
      have h2 : T_tgt ≤ Real.sqrt 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + ((P : ℝ) + (Q : ℝ)) := by
        dsimp only [T_tgt]; nlinarith only [hsq2_ge1, hT_nn, hP_nn, hQ_nn]
      calc T_tgt = 1 * T_tgt := (one_mul _).symm
        _ ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) *
              (Real.sqrt 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + ((P : ℝ) + (Q : ℝ))) :=
            mul_le_mul h1 h2 hT_nn (by positivity)
    dsimp only [U]; linarith only [hT_ct, hRk_nn, hP_nn, hQ_nn]
  have hsq_ct_le : Real.sqrt (c_t * (N : ℝ)) ≤ U * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul hct_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ hsqN_pos.le
    have hcU : c_t ≤ U ^ 2 := by
      have h1 : c_t ≤ U := by dsimp only [U]; linarith only [hRk_nn, hP_nn, hQ_nn]
      nlinarith only [h1, hU_ge1]
    exact (Real.sqrt_le_sqrt hcU).trans_eq (Real.sqrt_sq (by linarith only [hU_ge1]))
  have hD_le_U : (D : ℝ) ≤ U * Real.sqrt (N : ℝ) := hD_le_r.trans hsq_ct_le
  set Den : ℝ := m_tot * g1 + gs
  set D0 : ℝ := 2 * m_tot * Real.sqrt 2 * (N : ℝ)
  set Num : ℝ := (m_tot * g1) ^ 2 - gs ^ 2
  have hDen_lo : 2 * m_tot * (N : ℝ) ≤ Den := by
    dsimp only [Den]; nlinarith only [hg1_lo, hgs_lo, hmt_ge3, hN_pos]
  have hDen_pos : 0 < Den := lt_of_lt_of_le (by positivity) hDen_lo
  have hNum_eq : Num = 4 * (m : ℝ) * (D : ℝ) ^ 2 -
      2 * m_tot * (N : ℝ) * ((P : ℝ) + (Q : ℝ)) +
      2 * (D : ℝ) * ((P : ℝ) + 2 * (m : ℝ) * (Q : ℝ)) -
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - (m_tot ^ 2 - 1) * R_k ^ 2 := by
    dsimp only [Num, g1, gs, m_tot]
    rw [mul_pow, Real.sq_sqrt (le_trans (sq_nonneg _) hrad1_lo),
      Real.sq_sqrt (le_trans (sq_nonneg _) hrads_lo), hA_c, hB_c, hK_c]
    ring
  have hTD0_eq : T_tgt * D0 =
      4 * (m : ℝ) * (c_t * (N : ℝ)) - 2 * m_tot * (N : ℝ) * ((P : ℝ) + (Q : ℝ)) := by
    dsimp only [T_tgt, D0, c_t, m_tot]
    unfold navierEvanTargetC
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
    ring
  have hNum_TD0 : |Num - T_tgt * D0| ≤ 8 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
    have hsp : Num - T_tgt * D0 =
        4 * (m : ℝ) * ((D : ℝ) ^ 2 - c_t * (N : ℝ)) +
        2 * (D : ℝ) * ((P : ℝ) + 2 * (m : ℝ) * (Q : ℝ)) -
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) - (m_tot ^ 2 - 1) * R_k ^ 2 := by
      rw [hNum_eq, hTD0_eq]; ring
    rw [hsp]
    have hD2_diff : |(D : ℝ) ^ 2 - c_t * (N : ℝ)| ≤ 2 * U * Real.sqrt (N : ℝ) := by
      have h1 : |(D : ℝ) - Real.sqrt (c_t * (N : ℝ))| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hD_gt_r], by linarith only [hD_le_r]⟩
      have h2 : |(D : ℝ) + Real.sqrt (c_t * (N : ℝ))| ≤ 2 * U * Real.sqrt (N : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        linarith only [hD_le_U, hsq_ct_le]
      have hfac : (D : ℝ) ^ 2 - c_t * (N : ℝ) =
          ((D : ℝ) - Real.sqrt (c_t * (N : ℝ))) * ((D : ℝ) + Real.sqrt (c_t * (N : ℝ))) := by
        have hct0 : 0 ≤ c_t * (N : ℝ) := mul_nonneg hct_pos.le hN_pos.le
        calc (D : ℝ) ^ 2 - c_t * (N : ℝ)
            = (D : ℝ) ^ 2 - Real.sqrt (c_t * (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt hct0]
          _ = ((D : ℝ) - Real.sqrt (c_t * (N : ℝ))) *
                ((D : ℝ) + Real.sqrt (c_t * (N : ℝ))) := by ring
      rw [hfac, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hp1 : |4 * (m : ℝ) * ((D : ℝ) ^ 2 - c_t * (N : ℝ))| ≤
        2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (m : ℝ))]
      have h4m : 4 * (m : ℝ) ≤ 2 * m_tot := by dsimp only [m_tot]; linarith
      have hb : 2 * U ≤ m_tot * U ^ 2 := by nlinarith only [hmt_ge3, hU_ge1, sq_nonneg U]
      calc 4 * (m : ℝ) * |(D : ℝ) ^ 2 - c_t * (N : ℝ)|
          ≤ (2 * m_tot) * (2 * U * Real.sqrt (N : ℝ)) :=
            mul_le_mul h4m hD2_diff (abs_nonneg _) (by positivity)
        _ = 2 * m_tot * (2 * U) * Real.sqrt (N : ℝ) := by ring
        _ ≤ 2 * m_tot * (m_tot * U ^ 2) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hb (by positivity)) hsqN_pos.le
        _ = 2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by ring
    have hp2 : |2 * (D : ℝ) * ((P : ℝ) + 2 * (m : ℝ) * (Q : ℝ))| ≤
        2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have hPQm : (P : ℝ) + 2 * (m : ℝ) * (Q : ℝ) ≤ m_tot * U := by
        dsimp only [m_tot]; nlinarith only [hPQ_le_U, hP_nn, hQ_nn, hm1]
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left hD_le_U zero_le_two)
        hPQm (by positivity) (by positivity)
      have hb : m_tot ≤ m_tot ^ 2 := by nlinarith only [hmt_ge3]
      have hc := mul_le_mul_of_nonneg_right hb
        (by positivity : 0 ≤ 2 * U ^ 2 * Real.sqrt (N : ℝ))
      linarith only [ha, hc,
        show 2 * (U * Real.sqrt (N : ℝ)) * (m_tot * U) =
          m_tot * (2 * U ^ 2 * Real.sqrt (N : ℝ)) by ring,
        show m_tot ^ 2 * (2 * U ^ 2 * Real.sqrt (N : ℝ)) =
          2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) by ring]
    have hp3 : |(P : ℝ) ^ 2 + (Q : ℝ) ^ 2| ≤ 2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (P : ℝ) ^ 2 + (Q : ℝ) ^ 2 ≤ U ^ 2 := by
        nlinarith only [hPQ_le_U, hP_nn, hQ_nn]
      have h2 : (1 : ℝ) ≤ 2 * m_tot ^ 2 * Real.sqrt (N : ℝ) := by
        nlinarith only [hmt_ge3, hsqN_ge4]
      nlinarith only [h1, h2, sq_nonneg U]
    have hp4 : |(m_tot ^ 2 - 1) * R_k ^ 2| ≤ 2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by nlinarith only [hmt_ge3]), abs_of_nonneg (sq_nonneg R_k)]
      have h1 : (m_tot ^ 2 - 1) * R_k ^ 2 ≤ m_tot ^ 2 * U ^ 2 := by
        have hRk2 : R_k ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hRk_nn hRk_le_U 2
        nlinarith only [hRk2, sq_nonneg R_k, sq_nonneg m_tot]
      have h2 : (1 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith only [hsqN_ge4]
      calc (m_tot ^ 2 - 1) * R_k ^ 2
          ≤ m_tot ^ 2 * U ^ 2 := h1
        _ ≤ (m_tot ^ 2 * U ^ 2) * (2 * Real.sqrt (N : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = 2 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by ring
    have ht1 := abs_sub
      (4 * (m : ℝ) * ((D : ℝ) ^ 2 - c_t * (N : ℝ)) +
        2 * (D : ℝ) * ((P : ℝ) + 2 * (m : ℝ) * (Q : ℝ)) -
        ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2))
      ((m_tot ^ 2 - 1) * R_k ^ 2)
    have ht2 := abs_sub
      (4 * (m : ℝ) * ((D : ℝ) ^ 2 - c_t * (N : ℝ)) +
        2 * (D : ℝ) * ((P : ℝ) + 2 * (m : ℝ) * (Q : ℝ)))
      ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2)
    have ht3 := abs_add_le
      (4 * (m : ℝ) * ((D : ℝ) ^ 2 - c_t * (N : ℝ)))
      (2 * (D : ℝ) * ((P : ℝ) + 2 * (m : ℝ) * (Q : ℝ)))
    linarith only [ht1, ht2, ht3, hp1, hp2, hp3, hp4]
  have hD0_Den : |D0 - Den| ≤ 12 * m_tot ^ 2 * U * Real.sqrt (N : ℝ) :=
    navier_rate_den_diff_le rfl hmt_ge3 hN_pos hsqN_ge4 hU_ge1 hPQ_le_U
      hRk_nn hRk_N hRk_le_U hD_le_N4 hD_le_U hK_c hA_c hB_c hA_hi hB_hi hrad1_lo hrads_lo
  have hmain_dimless : |m_tot * g1 - gs - T_tgt| ≤ 20 * m_tot * U ^ 2 / Real.sqrt (N : ℝ) := by
    have hquot : m_tot * g1 - gs - T_tgt =
        ((Num - T_tgt * D0) + T_tgt * (D0 - Den)) / Den := by
      rw [eq_div_iff hDen_pos.ne']
      dsimp only [Num, Den]; ring
    rw [hquot, abs_div, abs_of_pos hDen_pos]
    have hTD : |T_tgt * (D0 - Den)| ≤ 12 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hT_nn]
      exact (mul_le_mul hT_le_U hD0_Den (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum_tot : |(Num - T_tgt * D0) + T_tgt * (D0 - Den)| ≤
        40 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) :=
      (abs_add_le _ _).trans (by
        have hnn : 0 ≤ m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) := by positivity
        linarith only [hNum_TD0, hTD, hnn])
    have hdiv := div_le_div₀ (by positivity) hnum_tot (by positivity) hDen_lo
    refine hdiv.trans_eq ?_
    rw [div_eq_div_iff (by positivity) hsqN_pos.ne']
    calc 40 * m_tot ^ 2 * U ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
        = 40 * m_tot ^ 2 * U ^ 2 * (Real.sqrt (N : ℝ) ^ 2) := by ring
      _ = 40 * m_tot ^ 2 * U ^ 2 * (N : ℝ) := by rw [hsqN2]
      _ = 20 * m_tot * U ^ 2 * (2 * m_tot * (N : ℝ)) := by ring
  rw [hγ1_eq, hγs_eq, ← hT_eq]
  have hfac : m_tot * ((Real.pi / L) * g1) - (Real.pi / L) * gs - (Real.pi / L) * T_tgt =
      (Real.pi / L) * (m_tot * g1 - gs - T_tgt) := by ring
  change |m_tot * ((Real.pi / L) * g1) - (Real.pi / L) * gs - (Real.pi / L) * T_tgt| ≤ _
  rw [hfac, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
  exact (mul_le_mul_of_nonneg_left hmain_dimless (by positivity)).trans_eq (by
    dsimp only [m_tot]; ring)

/-- Combined 2-wave evanescent frequency & rate-gap package for any `N_idx` above the linear
mode/wavenumber threshold. -/
lemma navier_evan_rate_and_mode_bounds {L ks : ℝ} (hL : 0 < L) (hks : 0 ≤ ks)
    {m N_idx P Q n_lap : ℕ} (hm : 1 ≤ m)
    (hN_lo : 16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
      (N_idx : ℝ))
    (hN_k : 16 * (ks * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16 ≤ (N_idx : ℝ)) :
    let c_t := navierEvanTargetC m L P Q n_lap
    let D := Nat.floor (Real.sqrt (c_t * (N_idx : ℝ)))
    let K := N_idx - D
    let As := 2 * m * N_idx + K + P
    let Bs := 2 * m * K + N_idx + Q
    let γ₁ := wgEvanFreq L ks (N_idx - 1) (K - 1)
    let γs := wgEvanFreq L ks (As - 1) (Bs - 1)
    let U := c_t + ks * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1
    1 ≤ K ∧ K ≤ N_idx ∧ 3 * N_idx ≤ 4 * K ∧ 1 ≤ As ∧ 1 ≤ Bs ∧
    ks ^ 2 ≤ wgTransFreq L (N_idx - 1) (K - 1) ^ 2 ∧
    ks ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 ∧
    (N_idx : ℝ) * (Real.pi / L) ≤ γ₁ ∧
    (2 * (m : ℝ) + 1) * (N_idx : ℝ) * (Real.pi / L) ≤ γs ∧
    γ₁ ≤ 2 * (N_idx : ℝ) * (Real.pi / L) ∧
    wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (2 * (m : ℝ) + 1) * (N_idx : ℝ) * (Real.pi / L) ∧
    (1 / 8 : ℝ) ≤ ((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N_idx : ℝ)) /
      (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N_idx : ℝ) ^ 2 + (K : ℝ) ^ 2)) ∧
    |(2 * (m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
  intro c_t D K As Bs γ₁ γs U
  have hct_pos := navierEvanTargetC_pos hm hL P Q n_lap
  have hct_le := navierEvanTargetC_le hm hL P Q n_lap
  have hct_N : 16 * c_t ≤ (N_idx : ℝ) := by
    have h1 : 16 * c_t ≤ 16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ))) :=
      mul_le_mul_of_nonneg_left hct_le (by norm_num)
    linarith only [h1, hN_lo]
  have hN16 : 16 ≤ N_idx := by
    have hRk_nn : (0 : ℝ) ≤ ks * L / Real.pi := by positivity
    have hPQ_nn : (0 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by positivity
    have : (16 : ℝ) ≤ (N_idx : ℝ) := by linarith only [hN_k, hRk_nn, hPQ_nn]
    exact_mod_cast this
  have hRk_N : ks * L / Real.pi ≤ (N_idx : ℝ) / 16 := by
    have hPQ_nn : (0 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by positivity
    linarith only [hN_k, hPQ_nn]
  have hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N_idx : ℝ) / 16 := by
    have hRk_nn : (0 : ℝ) ≤ ks * L / Real.pi := by positivity
    linarith only [hN_k, hRk_nn]
  have hD_le : (D : ℝ) ≤ Real.sqrt (c_t * (N_idx : ℝ)) := Nat.floor_le (by positivity)
  have hD_gt : Real.sqrt (c_t * (N_idx : ℝ)) - 1 < (D : ℝ) := by
    dsimp only [D]; have := Nat.lt_floor_add_one (Real.sqrt (c_t * (N_idx : ℝ)))
    linarith only [this]
  obtain ⟨hK1, hKN, h3N, hA1, hB1, hev1, hevS, hγ1_lo, hγs_lo, hγ1_hi, hμs_hi, hamp⟩ :=
    navier_evan_basic_bounds hL hks hm hct_pos.le hct_N hN16 hRk_N hPQ_N hD_le rfl rfl rfl
  have hrate := navier_evan_rate_gap hL hks hm hN16 hct_N hRk_N hPQ_N hD_le hD_gt
    rfl rfl rfl hK1 hA1 hB1
  exact ⟨hK1, hKN, h3N, hA1, hB1, hev1, hevS, hγ1_lo, hγs_lo, hγ1_hi, hμs_hi, hamp, hrate⟩

/-! #### Pure-`cos × cos` Nonnegative-Offset Decomposition of 2-Wave Transverse Products -/

private lemma cos_mul_cos_two (u v : ℝ) :
    Real.cos u * Real.cos v = (1 / 2 : ℝ) * ∑ e : Bool, Real.cos (u + boolSign e * v) := by
  simp only [Fintype.sum_bool, boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
    Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

private def headStep (M : ℕ) (e : Bool) : ℕ :=
  if e then 2 * M else 0

private lemma headStep_cast (M : ℕ) (e : Bool) :
    (M : ℝ) + boolSign e * (M : ℝ) = (headStep M e : ℝ) := by
  cases e <;>
    simp only [headStep, boolSign, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero] <;>
    ring

private def stepSame (M : ℕ) (e τ : Bool) : ℕ :=
  if e then (if τ then 4 * M else 0) else 2 * M

private lemma stepSame_cast (M : ℕ) (e τ : Bool) :
    2 * (M : ℝ) + boolSign τ * ((M : ℝ) + boolSign e * (M : ℝ)) = (stepSame M e τ : ℝ) := by
  cases e <;> cases τ <;>
    simp only [stepSame, boolSign, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero] <;>
    ring

private def stepSwap (M₁ M₂ : ℕ) (e τ : Bool) : ℕ :=
  if e then (if τ then 2 * M₁ + 2 * M₂ else 0) else (if τ then 2 * M₁ else 2 * M₂)

private lemma stepSwap_cast (M₁ M₂ : ℕ) (e τ : Bool) :
    ((M₁ : ℝ) + (M₂ : ℝ)) + boolSign τ * ((M₁ : ℝ) + boolSign e * (M₂ : ℝ)) =
      (stepSwap M₁ M₂ e τ : ℝ) := by
  cases e <;> cases τ <;>
    simp only [stepSwap, boolSign, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero] <;>
    ring

/-- Pure transverse 4-cosine factor for `(A₁, B₁)` paired with `(A₂, B₂)`. -/
private noncomputable def shearTransFactor (L : ℝ) (A₁ B₁ A₂ B₂ : ℕ) (x : R3) : ℝ :=
  (-1 / 4 : ℝ) *
    ∑ ea : Bool, ∑ eb : Bool,
      dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ ea eb) *
        Real.cos (Real.pi * ((A₁ : ℝ) + boolSign ea * (A₂ : ℝ)) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * ((B₁ : ℝ) + boolSign eb * (B₂ : ℝ)) * (x 2 + L / 2) / L)

private lemma shearTransFactor_continuous (L : ℝ) (A₁ B₁ A₂ B₂ : ℕ) :
    Continuous (shearTransFactor L A₁ B₁ A₂ B₂) := by
  have hterm : ∀ ea eb : Bool, Continuous (fun x : R3 =>
      dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ ea eb) *
        Real.cos (Real.pi * ((A₁ : ℝ) + boolSign ea * (A₂ : ℝ)) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * ((B₁ : ℝ) + boolSign eb * (B₂ : ℝ)) * (x 2 + L / 2) / L)) :=
    fun _ _ =>
      (continuous_const.mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
            continuous_const)).div_const L))).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
            continuous_const)).div_const L))
  unfold shearTransFactor
  simp only [Fintype.sum_bool]
  exact continuous_const.mul (((hterm true true).add (hterm true false)).add
    ((hterm false true).add (hterm false false)))

private lemma abs_shearTransFactor_le_one (L : ℝ) (A₁ B₁ A₂ B₂ : ℕ) (x : R3) :
    |shearTransFactor L A₁ B₁ A₂ B₂ x| ≤ 1 := by
  unfold shearTransFactor
  rw [abs_mul, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]
  have h1 : |∑ ea : Bool, ∑ eb : Bool,
      dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ ea eb) *
        Real.cos (Real.pi * ((A₁ : ℝ) + boolSign ea * (A₂ : ℝ)) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * ((B₁ : ℝ) + boolSign eb * (B₂ : ℝ)) * (x 2 + L / 2) / L)| ≤ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ ea : Bool, |∑ eb : Bool,
        dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ ea eb) *
          Real.cos (Real.pi * ((A₁ : ℝ) + boolSign ea * (A₂ : ℝ)) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * ((B₁ : ℝ) + boolSign eb * (B₂ : ℝ)) * (x 2 + L / 2) / L)| ≤ 2 :=
      fun ea => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _eb : Bool, (1 : ℝ) := by
              refine Finset.sum_le_sum fun eb _ => ?_
              rw [abs_mul, abs_mul]
              exact (mul_le_mul (mul_le_mul
                (abs_dot2_shearPol2_le_one A₁ B₁ A₂ B₂ true true ea eb)
                (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          _ = 2 := by norm_num [Fintype.sum_bool]
    calc _ ≤ ∑ _ea : Bool, (2 : ℝ) := Finset.sum_le_sum fun ea _ => hinner ea
      _ = 4 := by norm_num [Fintype.sum_bool]
  linarith only [h1]

/-- Finite `Type 0` `cos × cos` expansion of a transverse factor `F : R3 → ℝ` around `(P, Q)` with
a UNIQUE resonant index `i₀ : Fin n_terms` (`A_off i₀ = 0`, `B_off i₀ = 0`, `W_amp i₀ = w_res`)
and nonnegative natural frequency offsets `N ≤ A_off i ∨ N ≤ B_off i` for all `i ≠ i₀`! -/
private def HasEvanCosDecomp (L : ℝ) (N P Q k_card : ℕ) (c_pre w_res : ℝ) (F : R3 → ℝ) : Prop :=
  ∃ (n_terms : ℕ) (W_amp : Fin n_terms → ℝ) (A_off B_off : Fin n_terms → ℕ) (i₀ : Fin n_terms),
    n_terms = k_card ∧
    A_off i₀ = 0 ∧ B_off i₀ = 0 ∧ W_amp i₀ = w_res ∧
    (∀ i : Fin n_terms, |W_amp i| ≤ 1) ∧
    (∀ i : Fin n_terms, i ≠ i₀ → N ≤ A_off i ∨ N ≤ B_off i) ∧
    ∀ x : R3, F x = c_pre * ∑ i : Fin n_terms, W_amp i *
      Real.cos (Real.pi * ((P + A_off i : ℕ) : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((Q + B_off i : ℕ) : ℝ) * (x 2 + L / 2) / L)

/-- Helper packaging any `Fintype` `ι` expansion into `HasEvanCosDecomp` via `Fintype.equivFin`. -/
private lemma hasEvanCosDecomp_of_fintype {ι : Type} [Fintype ι]
    {L : ℝ} {N P Q k_card : ℕ} {c_pre w_res : ℝ} {F : R3 → ℝ}
    (W_amp : ι → ℝ) (A_off B_off : ι → ℕ) (i₀ : ι)
    (hcard : Fintype.card ι = k_card)
    (hA0 : A_off i₀ = 0) (hB0 : B_off i₀ = 0) (hW0 : W_amp i₀ = w_res)
    (hWb : ∀ i : ι, |W_amp i| ≤ 1)
    (hgap : ∀ i : ι, i ≠ i₀ → N ≤ A_off i ∨ N ≤ B_off i)
    (hF : ∀ x : R3, F x = c_pre * ∑ i : ι, W_amp i *
      Real.cos (Real.pi * ((P + A_off i : ℕ) : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((Q + B_off i : ℕ) : ℝ) * (x 2 + L / 2) / L)) :
    HasEvanCosDecomp L N P Q k_card c_pre w_res F := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, W_amp ∘ e.symm, A_off ∘ e.symm, B_off ∘ e.symm, e i₀,
    hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hA0
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hB0
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hW0
  · intro j; exact hWb (e.symm j)
  · intro j hj
    refine hgap (e.symm j) fun heq => hj ?_
    rw [← heq, Equiv.apply_symm_apply]
  · intro x
    rw [hF x]
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Base Case 1: `shearTransFactor L As Bs K N` at `(P_base, Q_base)` with `As = P_base + K`
and `Bs = Q_base + N` (`3 * N ≤ 4 * K`). -/
private lemma hasEvanCosDecomp_T2w {L : ℝ} {N K P_base Q_base As Bs : ℕ}
    (h3N : 3 * N ≤ 4 * K)
    (hAs : As = P_base + K) (hBs : Bs = Q_base + N) :
    HasEvanCosDecomp L N P_base Q_base 4 (-1 / 4)
      (-((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ)) /
        (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((K : ℝ) ^ 2 + (N : ℝ) ^ 2)))
      (shearTransFactor L As Bs K N) := by
  refine hasEvanCosDecomp_of_fintype (ι := Bool × Bool)
    (fun e => dot2 (shearPol2 As Bs true true) (shearPol2 K N e.1 e.2))
    (fun e => headStep K e.1) (fun e => headStep N e.2) (false, false)
    (by decide) rfl rfl ?_
    (fun e => abs_dot2_shearPol2_le_one As Bs K N true true e.1 e.2)
    (fun e he => ?_) (fun x => ?_)
  · dsimp only [dot2, shearPol2, boolSign]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    ring
  · obtain ⟨ea, eb⟩ := e
    cases ea <;> cases eb
    · exfalso; exact he rfl
    · right; simp only [headStep, ↓reduceIte]; omega
    · left; simp only [headStep, ↓reduceIte]; omega
    · left; simp only [headStep, ↓reduceIte]; omega
  · unfold shearTransFactor
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun ea _ => Finset.sum_congr rfl fun eb _ => ?_
    have h1 : (As : ℝ) + boolSign ea * (K : ℝ) = ((P_base + headStep K ea : ℕ) : ℝ) := by
      rw [hAs]; push_cast; linarith only [headStep_cast K ea]
    have h2 : (Bs : ℝ) + boolSign eb * (N : ℝ) = ((Q_base + headStep N eb : ℕ) : ℝ) := by
      rw [hBs]; push_cast; linarith only [headStep_cast N eb]
    rw [h1, h2]

/-- Base Case 2: `shearTransFactor L As Bs N K * shearTransFactor L N K K N` at `(P_base, Q_base)`
with `As = P_base + 2 * N + K` and `Bs = Q_base + 2 * K + N` (`3 * N ≤ 4 * K`). -/
private lemma hasEvanCosDecomp_T1w_T12 {L : ℝ} {N K P_base Q_base As Bs : ℕ}
    (h3N : 3 * N ≤ 4 * K)
    (hAs : As = P_base + 2 * N + K) (hBs : Bs = Q_base + 2 * K + N) :
    HasEvanCosDecomp L N P_base Q_base 64 (1 / 64)
      (-(((As : ℝ) * (N : ℝ) + (Bs : ℝ) * (K : ℝ)) /
          (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2))) *
        ((2 * (N : ℝ) * (K : ℝ)) /
          (Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) * Real.sqrt ((K : ℝ) ^ 2 + (N : ℝ) ^ 2))))
      (fun x => shearTransFactor L As Bs N K x * shearTransFactor L N K K N x) := by
  refine hasEvanCosDecomp_of_fintype (ι := (Bool × Bool) × (Bool × Bool) × (Bool × Bool))
    (fun p => dot2 (shearPol2 As Bs true true) (shearPol2 N K p.1.1 p.1.2) *
      dot2 (shearPol2 N K true true) (shearPol2 K N p.2.1.1 p.2.1.2))
    (fun p => headStep N p.1.1 + stepSwap N K p.2.1.1 p.2.2.1)
    (fun p => headStep K p.1.2 + stepSwap K N p.2.1.2 p.2.2.2)
    ((false, false), (true, true), (false, false))
    (by decide) rfl rfl ?_
    (fun p => by
      rw [abs_mul]
      exact (mul_le_mul (abs_dot2_shearPol2_le_one As Bs N K true true p.1.1 p.1.2)
        (abs_dot2_shearPol2_le_one N K K N true true p.2.1.1 p.2.1.2)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    (fun p hp => ?_) (fun x => ?_)
  · dsimp only [dot2, shearPol2, boolSign]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    ring
  · obtain ⟨⟨ea0, eb0⟩, ⟨ea1, eb1⟩, ⟨τa, τb⟩⟩ := p
    by_cases h1 : ea0 = false ∧ ea1 = true ∧ τa = false
    · by_cases h2 : eb0 = false ∧ eb1 = true ∧ τb = false
      · exfalso
        apply hp
        rcases h1 with ⟨rfl, rfl, rfl⟩
        rcases h2 with ⟨rfl, rfl, rfl⟩
        rfl
      · right
        cases eb0 <;> cases eb1 <;> cases τb <;>
          simp only [headStep, stepSwap, Bool.false_eq_true, ↓reduceIte] <;>
          (try exact absurd ⟨rfl, rfl, rfl⟩ h2) <;> omega
    · left
      cases ea0 <;> cases ea1 <;> cases τa <;>
        simp only [headStep, stepSwap, Bool.false_eq_true, ↓reduceIte] <;>
        (try exact absurd ⟨rfl, rfl, rfl⟩ h1) <;> omega
  · dsimp only
    unfold shearTransFactor
    set u : ℝ := Real.pi * (x 1 + L / 2) / L
    set v : ℝ := Real.pi * (x 2 + L / 2) / L
    have hmul_c : ((-1 / 4 : ℝ) * ∑ ea0 : Bool, ∑ eb0 : Bool,
          dot2 (shearPol2 As Bs true true) (shearPol2 N K ea0 eb0) *
            Real.cos (Real.pi * ((As : ℝ) + boolSign ea0 * (N : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((Bs : ℝ) + boolSign eb0 * (K : ℝ)) * (x 2 + L / 2) / L)) *
        ((-1 / 4 : ℝ) * ∑ ea1 : Bool, ∑ eb1 : Bool,
          dot2 (shearPol2 N K true true) (shearPol2 K N ea1 eb1) *
            Real.cos (Real.pi * ((N : ℝ) + boolSign ea1 * (K : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((K : ℝ) + boolSign eb1 * (N : ℝ)) * (x 2 + L / 2) / L)) =
        (1 / 16 : ℝ) * ∑ e0 : Bool × Bool, ∑ e1 : Bool × Bool,
          (dot2 (shearPol2 As Bs true true) (shearPol2 N K e0.1 e0.2) *
            dot2 (shearPol2 N K true true) (shearPol2 K N e1.1 e1.2)) *
          (Real.cos (((As : ℝ) + boolSign e0.1 * (N : ℝ)) * u) *
            Real.cos (((N : ℝ) + boolSign e1.1 * (K : ℝ)) * u)) *
          (Real.cos (((Bs : ℝ) + boolSign e0.2 * (K : ℝ)) * v) *
            Real.cos (((K : ℝ) + boolSign e1.2 * (N : ℝ)) * v)) := by
      simp_rw [Fintype.sum_prod_type]
      have hpre : ∀ a b : ℝ, ((-1 / 4 : ℝ) * a) * ((-1 / 4 : ℝ) * b) = (1 / 16 : ℝ) * (a * b) :=
        fun a b => by ring
      rw [hpre]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ea0 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun eb0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ea1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun eb1 _ => ?_
      dsimp only [u, v]
      have ha0 : Real.pi * ((As : ℝ) + boolSign ea0 * (N : ℝ)) * (x 1 + L / 2) / L =
          ((As : ℝ) + boolSign ea0 * (N : ℝ)) * (Real.pi * (x 1 + L / 2) / L) := by ring
      have ha1 : Real.pi * ((N : ℝ) + boolSign ea1 * (K : ℝ)) * (x 1 + L / 2) / L =
          ((N : ℝ) + boolSign ea1 * (K : ℝ)) * (Real.pi * (x 1 + L / 2) / L) := by ring
      have hb0 : Real.pi * ((Bs : ℝ) + boolSign eb0 * (K : ℝ)) * (x 2 + L / 2) / L =
          ((Bs : ℝ) + boolSign eb0 * (K : ℝ)) * (Real.pi * (x 2 + L / 2) / L) := by ring
      have hb1 : Real.pi * ((K : ℝ) + boolSign eb1 * (N : ℝ)) * (x 2 + L / 2) / L =
          ((K : ℝ) + boolSign eb1 * (N : ℝ)) * (Real.pi * (x 2 + L / 2) / L) := by ring
      rw [ha0, ha1, hb0, hb1]
      ring
    rw [hmul_c,
      Fintype.sum_prod_type (α₁ := Bool × Bool) (α₂ := (Bool × Bool) × (Bool × Bool))]
    have h64 : ∀ s : ℝ, (1 / 16 : ℝ) * ((1 / 4 : ℝ) * s) = (1 / 64 : ℝ) * s := fun s => by ring
    rw [← h64]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e0 _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Bool × Bool) (α₂ := Bool × Bool), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [cos_mul_cos_two (((As : ℝ) + boolSign e0.1 * (N : ℝ)) * u),
      cos_mul_cos_two (((Bs : ℝ) + boolSign e0.2 * (K : ℝ)) * v),
      Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool)]
    have h14 : ∀ (w0 s1 s2 : ℝ),
        w0 * ((1 / 2 : ℝ) * s1) * ((1 / 2 : ℝ) * s2) = (1 / 4 : ℝ) * (w0 * (s1 * s2)) :=
      fun _ _ _ => by ring
    rw [h14]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τa _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τb _ => ?_
    have hfreq1 : ((As : ℝ) + boolSign e0.1 * (N : ℝ)) * u +
        boolSign τa * (((N : ℝ) + boolSign e1.1 * (K : ℝ)) * u) =
        Real.pi * ((P_base + (headStep N e0.1 + stepSwap N K e1.1 τa) : ℕ) : ℝ) *
          (x 1 + L / 2) / L := by
      have hA_id : ((As : ℝ) + boolSign e0.1 * (N : ℝ)) +
          boolSign τa * ((N : ℝ) + boolSign e1.1 * (K : ℝ)) =
          ((P_base + (headStep N e0.1 + stepSwap N K e1.1 τa) : ℕ) : ℝ) := by
        rw [hAs]; push_cast
        linarith only [headStep_cast N e0.1, stepSwap_cast N K e1.1 τa]
      calc _ = (((As : ℝ) + boolSign e0.1 * (N : ℝ)) +
              boolSign τa * ((N : ℝ) + boolSign e1.1 * (K : ℝ))) * u := by ring
        _ = ((P_base + (headStep N e0.1 + stepSwap N K e1.1 τa) : ℕ) : ℝ) * u := by rw [hA_id]
        _ = _ := by dsimp only [u]; ring
    have hfreq2 : ((Bs : ℝ) + boolSign e0.2 * (K : ℝ)) * v +
        boolSign τb * (((K : ℝ) + boolSign e1.2 * (N : ℝ)) * v) =
        Real.pi * ((Q_base + (headStep K e0.2 + stepSwap K N e1.2 τb) : ℕ) : ℝ) *
          (x 2 + L / 2) / L := by
      have hB_id : ((Bs : ℝ) + boolSign e0.2 * (K : ℝ)) +
          boolSign τb * ((K : ℝ) + boolSign e1.2 * (N : ℝ)) =
          ((Q_base + (headStep K e0.2 + stepSwap K N e1.2 τb) : ℕ) : ℝ) := by
        rw [hBs]; push_cast
        linarith only [headStep_cast K e0.2, stepSwap_cast K N e1.2 τb]
      calc _ = (((Bs : ℝ) + boolSign e0.2 * (K : ℝ)) +
              boolSign τb * ((K : ℝ) + boolSign e1.2 * (N : ℝ))) * v := by ring
        _ = ((Q_base + (headStep K e0.2 + stepSwap K N e1.2 τb) : ℕ) : ℝ) * v := by rw [hB_id]
        _ = _ := by dsimp only [v]; ring
    rw [hfreq1, hfreq2]
    ring

/-- Inductive Step: multiplying a `HasEvanCosDecomp` at `(P_cur + 2 * N, Q_cur + 2 * K)` by one
factor of `shearTransFactor L N K N K` shifts the base down to `(P_cur, Q_cur)`, multiplies
`k_card` by `16` and `c_pre` by `-1 / 16`, and preserves `w_res`! -/
private lemma hasEvanCosDecomp_mul_T11 {L : ℝ} {N K P_cur Q_cur k_card : ℕ}
    {c_pre w_res : ℝ} {F : R3 → ℝ}
    (hN1 : 1 ≤ N) (h3N : 3 * N ≤ 4 * K)
    (hF : HasEvanCosDecomp L N (P_cur + 2 * N) (Q_cur + 2 * K) k_card c_pre w_res F) :
    HasEvanCosDecomp L N P_cur Q_cur (16 * k_card) (c_pre * (-1 / 16)) w_res
      (fun x => F x * shearTransFactor L N K N K x) := by
  obtain ⟨n_t, W_amp, A_off, B_off, i₀, hcard, hA0, hB0, hW0, hWb, hgap, hFeq⟩ := hF
  have hdot_self : dot2 (shearPol2 N K true true) (shearPol2 N K true true) = 1 := by
    dsimp only [dot2, shearPol2, boolSign]
    simp only [↓reduceIte, one_mul]
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 + (K : ℝ) ^ 2 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    have hsq : Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) = (N : ℝ) ^ 2 + (K : ℝ) ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hsq, ← sq, ← sq, div_self hpos.ne']
  refine hasEvanCosDecomp_of_fintype (ι := Fin n_t × (Bool × Bool) × (Bool × Bool))
    (fun p => W_amp p.1 * dot2 (shearPol2 N K true true) (shearPol2 N K p.2.1.1 p.2.1.2))
    (fun p => A_off p.1 + stepSame N p.2.1.1 p.2.2.1)
    (fun p => B_off p.1 + stepSame K p.2.1.2 p.2.2.2)
    (i₀, (true, true), (false, false))
    (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcard]
      have hc4 : Fintype.card (Bool × Bool) = 4 := by decide
      rw [hc4]; ring)
    (by dsimp only; rw [hA0]; rfl)
    (by dsimp only; rw [hB0]; rfl)
    (by dsimp only; rw [hW0, hdot_self, mul_one])
    (fun p => by
      rw [abs_mul]
      exact (mul_le_mul (hWb p.1) (abs_dot2_shearPol2_le_one N K N K true true p.2.1.1 p.2.1.2)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    (fun p hp => ?_) (fun x => ?_)
  · obtain ⟨i, ⟨ea, eb⟩, ⟨τa, τb⟩⟩ := p
    by_cases hi : i = i₀
    · subst hi
      by_cases h1 : ea = true ∧ τa = false
      · by_cases h2 : eb = true ∧ τb = false
        · exfalso; apply hp
          rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
        · right
          cases eb <;> cases τb <;>
            simp only [stepSame, Bool.false_eq_true, ↓reduceIte] <;>
            (try exact absurd ⟨rfl, rfl⟩ h2) <;> omega
      · left
        cases ea <;> cases τa <;>
          simp only [stepSame, Bool.false_eq_true, ↓reduceIte] <;>
          (try exact absurd ⟨rfl, rfl⟩ h1) <;> omega
    · rcases hgap i hi with hA | hB
      · left; dsimp only; omega
      · right; dsimp only; omega
  · dsimp only
    rw [hFeq x]
    unfold shearTransFactor
    set u : ℝ := Real.pi * (x 1 + L / 2) / L
    set v : ℝ := Real.pi * (x 2 + L / 2) / L
    have hmul_c : (c_pre * ∑ i : Fin n_t, W_amp i *
          Real.cos (Real.pi * ((P_cur + 2 * N + A_off i : ℕ) : ℝ) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * ((Q_cur + 2 * K + B_off i : ℕ) : ℝ) * (x 2 + L / 2) / L)) *
        ((-1 / 4 : ℝ) * ∑ ea : Bool, ∑ eb : Bool,
          dot2 (shearPol2 N K true true) (shearPol2 N K ea eb) *
            Real.cos (Real.pi * ((N : ℝ) + boolSign ea * (N : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((K : ℝ) + boolSign eb * (K : ℝ)) * (x 2 + L / 2) / L)) =
        (c_pre * (-1 / 4 : ℝ)) * ∑ i : Fin n_t, ∑ e : Bool × Bool,
          (W_amp i * dot2 (shearPol2 N K true true) (shearPol2 N K e.1 e.2)) *
          (Real.cos (((P_cur + 2 * N + A_off i : ℕ) : ℝ) * u) *
            Real.cos (((N : ℝ) + boolSign e.1 * (N : ℝ)) * u)) *
          (Real.cos (((Q_cur + 2 * K + B_off i : ℕ) : ℝ) * v) *
            Real.cos (((K : ℝ) + boolSign e.2 * (K : ℝ)) * v)) := by
      simp_rw [Fintype.sum_prod_type]
      have hpre : ∀ a b : ℝ, (c_pre * a) * ((-1 / 4 : ℝ) * b) =
          (c_pre * (-1 / 4 : ℝ)) * (a * b) := fun a b => by ring
      rw [hpre]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ea _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun eb _ => ?_
      dsimp only [u, v]
      have ha0 : Real.pi * ((P_cur + 2 * N + A_off i : ℕ) : ℝ) * (x 1 + L / 2) / L =
          ((P_cur + 2 * N + A_off i : ℕ) : ℝ) * (Real.pi * (x 1 + L / 2) / L) := by ring
      have ha1 : Real.pi * ((N : ℝ) + boolSign ea * (N : ℝ)) * (x 1 + L / 2) / L =
          ((N : ℝ) + boolSign ea * (N : ℝ)) * (Real.pi * (x 1 + L / 2) / L) := by ring
      have hb0 : Real.pi * ((Q_cur + 2 * K + B_off i : ℕ) : ℝ) * (x 2 + L / 2) / L =
          ((Q_cur + 2 * K + B_off i : ℕ) : ℝ) * (Real.pi * (x 2 + L / 2) / L) := by ring
      have hb1 : Real.pi * ((K : ℝ) + boolSign eb * (K : ℝ)) * (x 2 + L / 2) / L =
          ((K : ℝ) + boolSign eb * (K : ℝ)) * (Real.pi * (x 2 + L / 2) / L) := by ring
      rw [ha0, ha1, hb0, hb1]
      ring
    rw [hmul_c,
      Fintype.sum_prod_type (α₁ := Fin n_t) (α₂ := (Bool × Bool) × (Bool × Bool))]
    have h16 : ∀ s : ℝ, (c_pre * (-1 / 4 : ℝ)) * ((1 / 4 : ℝ) * s) =
        (c_pre * (-1 / 16 : ℝ)) * s := fun s => by ring
    rw [← h16]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Bool × Bool) (α₂ := Bool × Bool), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [cos_mul_cos_two (((P_cur + 2 * N + A_off i : ℕ) : ℝ) * u),
      cos_mul_cos_two (((Q_cur + 2 * K + B_off i : ℕ) : ℝ) * v),
      Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool)]
    have h14 : ∀ (w0 s1 s2 : ℝ),
        w0 * ((1 / 2 : ℝ) * s1) * ((1 / 2 : ℝ) * s2) = (1 / 4 : ℝ) * (w0 * (s1 * s2)) :=
      fun _ _ _ => by ring
    rw [h14]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τa _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τb _ => ?_
    have hfreq1 : ((P_cur + 2 * N + A_off i : ℕ) : ℝ) * u +
        boolSign τa * (((N : ℝ) + boolSign e.1 * (N : ℝ)) * u) =
        Real.pi * ((P_cur + (A_off i + stepSame N e.1 τa) : ℕ) : ℝ) * (x 1 + L / 2) / L := by
      have hA_id : ((P_cur + 2 * N + A_off i : ℕ) : ℝ) +
          boolSign τa * ((N : ℝ) + boolSign e.1 * (N : ℝ)) =
          ((P_cur + (A_off i + stepSame N e.1 τa) : ℕ) : ℝ) := by
        push_cast; linarith only [stepSame_cast N e.1 τa]
      calc _ = (((P_cur + 2 * N + A_off i : ℕ) : ℝ) +
              boolSign τa * ((N : ℝ) + boolSign e.1 * (N : ℝ))) * u := by ring
        _ = ((P_cur + (A_off i + stepSame N e.1 τa) : ℕ) : ℝ) * u := by rw [hA_id]
        _ = _ := by dsimp only [u]; ring
    have hfreq2 : ((Q_cur + 2 * K + B_off i : ℕ) : ℝ) * v +
        boolSign τb * (((K : ℝ) + boolSign e.2 * (K : ℝ)) * v) =
        Real.pi * ((Q_cur + (B_off i + stepSame K e.2 τb) : ℕ) : ℝ) * (x 2 + L / 2) / L := by
      have hB_id : ((Q_cur + 2 * K + B_off i : ℕ) : ℝ) +
          boolSign τb * ((K : ℝ) + boolSign e.2 * (K : ℝ)) =
          ((Q_cur + (B_off i + stepSame K e.2 τb) : ℕ) : ℝ) := by
        push_cast; linarith only [stepSame_cast K e.2 τb]
      calc _ = (((Q_cur + 2 * K + B_off i : ℕ) : ℝ) +
              boolSign τb * ((K : ℝ) + boolSign e.2 * (K : ℝ))) * v := by ring
        _ = ((Q_cur + (B_off i + stepSame K e.2 τb) : ℕ) : ℝ) * v := by rw [hB_id]
        _ = _ := by dsimp only [v]; ring
    rw [hfreq1, hfreq2]
    ring

/-- Iterated `j`-fold multiplication by `shearTransFactor L N K N K`. -/
private lemma hasEvanCosDecomp_mul_T11_pow {L : ℝ} {N K P Q k_card : ℕ}
    {c_pre w_res : ℝ} {F : R3 → ℝ}
    (hN1 : 1 ≤ N) (h3N : 3 * N ≤ 4 * K) :
    ∀ j : ℕ,
      HasEvanCosDecomp L N (P + 2 * j * N) (Q + 2 * j * K) k_card c_pre w_res F →
      HasEvanCosDecomp L N P Q (16 ^ j * k_card) (c_pre * (-1 / 16) ^ j) w_res
        (fun x => F x * shearTransFactor L N K N K x ^ j) := by
  intro j
  induction j generalizing P Q with
  | zero =>
    intro hF
    simpa [Nat.zero_mul, add_zero, pow_zero, one_mul, mul_one] using hF
  | succ j ih =>
    intro hF
    have hP_eq : P + 2 * (j + 1) * N = (P + 2 * N) + 2 * j * N := by ring
    have hQ_eq : Q + 2 * (j + 1) * K = (Q + 2 * K) + 2 * j * K := by ring
    rw [hP_eq, hQ_eq] at hF
    have h1 := ih (P := P + 2 * N) (Q := Q + 2 * K) hF
    have h2 := hasEvanCosDecomp_mul_T11 hN1 h3N h1
    have hcard_eq : 16 * (16 ^ j * k_card) = 16 ^ (j + 1) * k_card := by
      rw [pow_succ']; ring
    have hc_eq : c_pre * (-1 / 16 : ℝ) ^ j * (-1 / 16) = c_pre * (-1 / 16 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; ring
    have hfun_eq : (fun x => (F x * shearTransFactor L N K N K x ^ j) *
        shearTransFactor L N K N K x) =
        (fun x => F x * shearTransFactor L N K N K x ^ (j + 1)) := by
      ext x; rw [pow_succ]; ring
    rwa [hcard_eq, hc_eq, hfun_eq] at h2

/-- Exact pointwise factorization of the rescaled 2-wave evanescent integrand into
`K_ax(x 0) * H_tr(x)` where `H_tr` is purely transverse (`|H_tr x| ≤ 2m + 1`). -/
private noncomputable def navierEvanTransH (L : ℝ) (m N K As Bs : ℕ) (x : R3) : ℝ :=
  shearTransFactor L As Bs K N x * shearTransFactor L N K N K x ^ m +
    2 * (m : ℝ) *
      ((shearTransFactor L As Bs N K x * shearTransFactor L N K K N x) *
        shearTransFactor L N K N K x ^ (m - 1))

private lemma navierEvanTransH_continuous (L : ℝ) (m N K As Bs : ℕ) :
    Continuous (navierEvanTransH L m N K As Bs) := by
  unfold navierEvanTransH
  exact ((shearTransFactor_continuous L As Bs K N).mul
    ((shearTransFactor_continuous L N K N K).pow m)).add
    (continuous_const.mul (((shearTransFactor_continuous L As Bs N K).mul
      (shearTransFactor_continuous L N K K N)).mul
      ((shearTransFactor_continuous L N K N K).pow (m - 1))))

private lemma abs_navierEvanTransH_le (L : ℝ) (m N K As Bs : ℕ) (x : R3) :
    |navierEvanTransH L m N K As Bs x| ≤ 2 * (m : ℝ) + 1 := by
  unfold navierEvanTransH
  have h1 := abs_shearTransFactor_le_one L As Bs K N x
  have h2 := abs_shearTransFactor_le_one L N K N K x
  have h3 := abs_shearTransFactor_le_one L As Bs N K x
  have h4 := abs_shearTransFactor_le_one L N K K N x
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)),
    abs_mul, abs_mul, abs_pow]
  have hp1 : |shearTransFactor L As Bs K N x| * |shearTransFactor L N K N K x| ^ m ≤ 1 :=
    (mul_le_mul h1 (pow_le_one₀ (abs_nonneg _) h2) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hp2 : |shearTransFactor L As Bs N K x| * |shearTransFactor L N K K N x| *
      |shearTransFactor L N K N K x| ^ (m - 1) ≤ 1 :=
    (mul_le_mul (mul_le_mul h3 h4 (abs_nonneg _) zero_le_one)
      (pow_le_one₀ (abs_nonneg _) h2) (by positivity) (by norm_num)).trans_eq (by ring)
  have hp2m := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
  linarith only [hp1, hp2m]

private lemma navier_evan_twoWave_integrand_eq {L mu ω : ℝ} {m N K As Bs : ℕ}
    (hm : 1 ≤ m) (hN1 : 1 ≤ N) (hK1 : 1 ≤ K) (hA1 : 1 ≤ As) (hB1 : 1 ≤ Bs) (x : R3) :
    let ks := ω / Real.sqrt mu
    let γ₁ := wgEvanFreq L ks (N - 1) (K - 1)
    let γs := wgEvanFreq L ks (As - 1) (Bs - 1)
    let u₁ := topFaceShearEvan L mu ω (N - 1) (K - 1)
    let u₂ := topFaceShearEvan L mu ω (K - 1) (N - 1)
    let w := botFaceShearEvan L mu ω (As - 1) (Bs - 1)
    ‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
      2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ =
      (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (2 * m + 1) * Real.sinh (γs * (L / 2 - x 0))) *
        navierEvanTransH L m N K As Bs x := by
  intro ks γ₁ γs u₁ u₂ w
  set h₁ : ℝ := Real.sinh (γ₁ * (x 0 + L / 2))
  set hs : ℝ := Real.sinh (γs * (L / 2 - x 0))
  have hu1_eq : u₁ x = shearWaveguide L (fun _ => h₁) (N - 1) (K - 1) x := rfl
  have hu2_eq : u₂ x = shearWaveguide L (fun _ => h₁) (K - 1) (N - 1) x := by
    dsimp only [u₂, topFaceShearEvan, h₁, γ₁, ks]
    rw [wgEvanFreq_comm L (ω / Real.sqrt mu) (K - 1) (N - 1)]
    rfl
  have hw_eq : w x = shearWaveguide L (fun _ => hs) (As - 1) (Bs - 1) x := rfl
  have h11 : ‖u₁ x‖ ^ 2 = h₁ ^ 2 * shearTransFactor L N K N K x := by
    rw [← real_inner_self_eq_norm_sq, hu1_eq, shear_pair_inner_eq hN1 hK1 hN1 hK1 h₁ h₁ x]
    unfold shearTransFactor; ring
  have h2w : ⟪u₂ x, w x⟫_ℝ = (h₁ * hs) * shearTransFactor L As Bs K N x := by
    rw [real_inner_comm, hu2_eq, hw_eq, shear_pair_inner_eq hA1 hB1 hK1 hN1 hs h₁ x]
    unfold shearTransFactor; ring
  have h1w : ⟪u₁ x, w x⟫_ℝ = (h₁ * hs) * shearTransFactor L As Bs N K x := by
    rw [real_inner_comm, hu1_eq, hw_eq, shear_pair_inner_eq hA1 hB1 hN1 hK1 hs h₁ x]
    unfold shearTransFactor; ring
  have h12 : ⟪u₁ x, u₂ x⟫_ℝ = h₁ ^ 2 * shearTransFactor L N K K N x := by
    rw [hu1_eq, hu2_eq, shear_pair_inner_eq hN1 hK1 hK1 hN1 h₁ h₁ x]
    unfold shearTransFactor; ring
  have hnorm_2m : ‖u₁ x‖ ^ (2 * m) = h₁ ^ (2 * m) * shearTransFactor L N K N K x ^ m := by
    rw [pow_mul, h11, mul_pow, ← pow_mul]
  have hnorm_2m1 : ‖u₁ x‖ ^ (2 * (m - 1)) =
      h₁ ^ (2 * (m - 1)) * shearTransFactor L N K N K x ^ (m - 1) := by
    rw [pow_mul, h11, mul_pow, ← pow_mul]
  rw [hnorm_2m, hnorm_2m1, h2w, h1w, h12]
  have hpow1 : h₁ ^ (2 * m) * (h₁ * hs) = h₁ ^ (2 * m + 1) * hs := by
    rw [pow_succ h₁ (2 * m)]; ring
  have hpow2 : h₁ ^ (2 * (m - 1)) * h₁ ^ 2 * (h₁ * hs) = h₁ ^ (2 * m + 1) * hs := by
    have hexp : 2 * (m - 1) + 2 + 1 = 2 * m + 1 := by omega
    calc h₁ ^ (2 * (m - 1)) * h₁ ^ 2 * (h₁ * hs)
        = (h₁ ^ (2 * (m - 1)) * h₁ ^ 2 * h₁ ^ 1) * hs := by rw [pow_one]; ring
      _ = h₁ ^ (2 * (m - 1) + 2 + 1) * hs := by rw [← pow_add, ← pow_add]
      _ = h₁ ^ (2 * m + 1) * hs := by rw [hexp]
  unfold navierEvanTransH
  linear_combination
    (shearTransFactor L As Bs K N x * shearTransFactor L N K N K x ^ m) * hpow1 +
    (2 * (m : ℝ) * ((shearTransFactor L As Bs N K x * shearTransFactor L N K K N x) *
      shearTransFactor L N K N K x ^ (m - 1))) * hpow2

/-- Box integral bound `|∫ W(x) * K(x 0) * H(x)| ≤ M_W * M_H * L² * ∫ |K|`
via `boxIntegral_sep3`. -/
private lemma navier_axial_kernel_diff_le {L M_W M_H E_ax : ℝ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hMH : 0 ≤ M_H)
    {W H_tr : R3 → ℝ} {K : ℝ → ℝ}
    (hW_c : Continuous W) (hH_c : Continuous H_tr) (hK_c : Continuous K)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hH_b : ∀ x : R3, |H_tr x| ≤ M_H)
    (hK_int : ∫ t in (-L / 2)..(L / 2), |K t| ≤ E_ax) :
    |∫ x in boxSetND b3 L, W x * K (x 0) * H_tr x| ≤ M_W * M_H * L ^ 2 * E_ax := by
  have hc : Continuous (fun x : R3 => W x * K (x 0) * H_tr x) :=
    (hW_c.mul (hK_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c
  have hc_maj : Continuous (fun x : R3 => (M_W * M_H * |K (x 0)|) * 1 * 1) :=
    ((continuous_const.mul (hK_c.abs.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul
      continuous_const).mul continuous_const
  refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
  refine (MeasureTheory.setIntegral_mono_on
    (integrableOn_boxSetND_of_continuousR b3 L hc).abs
    (integrableOn_boxSetND_of_continuousR b3 L hc_maj)
    (measurableSet_boxSetND b3 L) fun x hx => ?_).trans ?_
  · have hxcl := dfh_boxSetND_subset_closedBox3 hx
    rw [abs_mul, abs_mul, mul_one, mul_one]
    calc |W x| * |K (x 0)| * |H_tr x|
        ≤ (M_W * |K (x 0)|) * M_H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hW_b x hxcl) (abs_nonneg _))
            (hH_b x) (abs_nonneg _) (mul_nonneg hMW (abs_nonneg _))
      _ = M_W * M_H * |K (x 0)| := by ring
  · rw [boxIntegral_sep3 hL (f0 := fun t => M_W * M_H * |K t|)
        (f1 := fun _ => 1) (f2 := fun _ => 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show (L / 2 - -L / 2) * (1 : ℝ) = L by ring]
    have hmul := mul_le_mul_of_nonneg_left hK_int (by positivity : 0 ≤ M_W * M_H * L ^ 2)
    linarith only [hmul,
      show M_W * M_H * (∫ t in (-L / 2)..(L / 2), |K t|) * L * L =
        M_W * M_H * L ^ 2 * (∫ t in (-L / 2)..(L / 2), |K t|) by ring]

/-- Axial kernel replacement for the normalized 2-wave evanescent integral (`sinh^{2m+1} * sinh`
→ `exp((1 + n_lap)(x 0 + L/2))`). -/
private lemma navier_evan_axial_replace_le {L M_W γ₁ γs U : ℝ}
    {m N_idx n_lap : ℕ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hm : 1 ≤ m)
    (hN_ge4 : (4 : ℝ) ≤ (N_idx : ℝ)) (hU_ge1 : (1 : ℝ) ≤ U)
    (hγ1_lo : (N_idx : ℝ) * (Real.pi / L) ≤ γ₁)
    (hγs_lo : (2 * (m : ℝ) + 1) * (N_idx : ℝ) * (Real.pi / L) ≤ γs)
    (hrate : |(2 * (m : ℝ) + 1) * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * U ^ 2 / Real.sqrt (N_idx : ℝ))
    (hN_rate : (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * U ^ 2 ≤ Real.sqrt (N_idx : ℝ))
    {W H_tr : R3 → ℝ} (hW_c : Continuous W) (hH_c : Continuous H_tr)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hH_b : ∀ x : R3, |H_tr x| ≤ 2 * (m : ℝ) + 1) :
    let K_ax : ℝ → ℝ := fun t => (2 : ℝ) ^ (2 * m + 2) * Real.exp (-γs * L) *
      (Real.sinh (γ₁ * (t + L / 2)) ^ (2 * m + 1) * Real.sinh (γs * (L / 2 - t)))
    |(∫ x in boxSetND b3 L, W x * K_ax (x 0) * H_tr x) -
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * H_tr x)| ≤
      M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
  intro K_ax
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set m_tot : ℝ := 2 * (m : ℝ) + 1
  have hmt_pos : 0 < m_tot := by dsimp only [m_tot]; positivity
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by linarith only [hN_ge4]
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq hN_pos.le)
  have hγ1_pos : 0 < γ₁ := lt_of_lt_of_le (by positivity) hγ1_lo
  have hγs_pos : 0 < γs := lt_of_lt_of_le (by positivity) hγs_lo
  set R_ax : ℝ := (n_lap : ℝ) + 2
  have hrate_le_one : |m_tot * γ₁ - γs - (1 + (n_lap : ℝ))| ≤ 1 := by
    have h1 : (20 * Real.pi / L) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) ≤ 1 :=
      (div_le_one hsqN_pos).mpr hN_rate
    exact hrate.trans h1
  have hmax_ge : max ((((2 * m : ℕ) : ℝ) + 1) * γ₁ - γs) (1 + (n_lap : ℝ)) ≤ R_ax := by
    have hcast : ((2 * m : ℕ) : ℝ) + 1 = m_tot := by dsimp only [m_tot]; push_cast; ring
    rw [hcast]
    refine max_le ?_ (by dsimp only [R_ax]; linarith)
    have h1 := (le_abs_self _).trans hrate_le_one
    dsimp only [R_ax]; linarith only [h1]
  have hK_c : Continuous K_ax := continuous_const.mul
    (((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add continuous_const))).pow
      (2 * m + 1)).mul
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have hE_c : Continuous (fun t : ℝ => Real.exp ((1 + (n_lap : ℝ)) * (t + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))
  have hiK : IntegrableOn (fun x : R3 => W x * K_ax (x 0) * H_tr x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      ((hW_c.mul (hK_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c)
  have hiE : IntegrableOn (fun x : R3 => W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      H_tr x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L
      ((hW_c.mul (hE_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c)
  have hsub : (∫ x in boxSetND b3 L, W x * K_ax (x 0) * H_tr x) -
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * H_tr x) =
      ∫ x in boxSetND b3 L, W x * (K_ax (x 0) - Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))) *
        H_tr x := by
    rw [← MeasureTheory.integral_sub hiK hiE]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
  rw [hsub]
  have hK_int := integral_abs_evan_sinh_kernel_sub_exp_le_maxR (m := 2 * m) hL hγ1_pos hγs_pos
    (by positivity : (0 : ℝ) ≤ 1 + (n_lap : ℝ)) hmax_ge
  have hcast : ((2 * m : ℕ) : ℝ) + 1 = m_tot := by dsimp only [m_tot]; push_cast; ring
  rw [hcast] at hK_int
  have hbox := navier_axial_kernel_diff_le hL hMW hmt_pos.le hW_c hH_c (hK_c.sub hE_c)
    hW_b hH_b hK_int
  dsimp only [R_ax] at hbox
  refine hbox.trans ?_
  have h1 : m_tot / (2 * γ₁) ≤ (L / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
    have ha : m_tot / (2 * γ₁) ≤ m_tot / (2 * ((N_idx : ℝ) * (Real.pi / L))) :=
      div_le_div_of_nonneg_left hmt_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left hγ1_lo zero_le_two)
    have hb : m_tot / (2 * ((N_idx : ℝ) * (Real.pi / L))) ≤
        (L / Real.pi) * m_tot / Real.sqrt (N_idx : ℝ) := by
      have heq : m_tot / (2 * ((N_idx : ℝ) * (Real.pi / L))) =
          ((L / (2 * Real.pi)) * m_tot) / (N_idx : ℝ) := by
        field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']
      rw [heq]
      refine (div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le).trans ?_
      refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
      have hpos : 0 ≤ (L / Real.pi) * m_tot := by positivity
      linarith only [hpos, show (L / (2 * Real.pi)) * m_tot = ((L / Real.pi) * m_tot) / 2 by ring]
    have hU2 : (1 : ℝ) ≤ U ^ 2 := by nlinarith only [hU_ge1]
    exact (ha.trans hb).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU2) hsqN_pos.le)
  have h2 : 1 / (2 * γs) ≤ (L / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
    have hγ1_le_s : (N_idx : ℝ) * (Real.pi / L) ≤ γs := by
      have : (N_idx : ℝ) * (Real.pi / L) ≤ m_tot * (N_idx : ℝ) * (Real.pi / L) := by
        have hpos : 0 ≤ (N_idx : ℝ) * (Real.pi / L) := by positivity
        dsimp only [m_tot]; nlinarith only [hm1, hpos]
      exact this.trans hγs_lo
    have h1_le_mt : (1 : ℝ) ≤ m_tot := by dsimp only [m_tot]; linarith only [hm1]
    calc 1 / (2 * γs) ≤ m_tot / (2 * ((N_idx : ℝ) * (Real.pi / L))) :=
          div_le_div₀ hmt_pos.le h1_le_mt (by positivity)
            (mul_le_mul_of_nonneg_left hγ1_le_s zero_le_two)
      _ = ((L / (2 * Real.pi)) * m_tot) / (N_idx : ℝ) := by
          field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']
      _ ≤ ((L / Real.pi) * m_tot) / Real.sqrt (N_idx : ℝ) := by
          refine (div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le).trans ?_
          refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
          have hpos : 0 ≤ (L / Real.pi) * m_tot := by positivity
          linarith only [hpos,
            show (L / (2 * Real.pi)) * m_tot = ((L / Real.pi) * m_tot) / 2 by ring]
      _ ≤ (L / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
          have hU2 : (1 : ℝ) ≤ U ^ 2 := by nlinarith only [hU_ge1]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU2) hsqN_pos.le
  have h3 : L ^ 2 * |m_tot * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      (20 * Real.pi * L) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) :=
    (mul_le_mul_of_nonneg_left hrate (sq_nonneg L)).trans_eq (by
      field_simp [hL.ne', hsqN_pos.ne'])
  have hsum : m_tot / (2 * γ₁) + 1 / (2 * γs) + L ^ 2 * |m_tot * γ₁ - γs - (1 + (n_lap : ℝ))| ≤
      L * (25 * Real.pi + 2 / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
    have hpos : 0 ≤ L * Real.pi * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) := by positivity
    linarith only [h1, h2, h3, hpos,
      show L * (25 * Real.pi + 2 / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) =
        (L / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) +
        (L / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) +
        (20 * Real.pi * L) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ) +
        5 * (L * Real.pi * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ)) by
        field_simp [Real.pi_ne_zero, hsqN_pos.ne']; ring]
  calc M_W * m_tot * L ^ 2 * (Real.exp (((n_lap : ℝ) + 2) * L) *
        (m_tot / (2 * γ₁) + 1 / (2 * γs) + L ^ 2 * |m_tot * γ₁ - γs - (1 + (n_lap : ℝ))|))
      = (M_W * m_tot * L ^ 2 * Real.exp (((n_lap : ℝ) + 2) * L)) *
          (m_tot / (2 * γ₁) + 1 / (2 * γs) + L ^ 2 * |m_tot * γ₁ - γs - (1 + (n_lap : ℝ))|) := by
        ring
    _ ≤ (M_W * m_tot * L ^ 2 * Real.exp (((n_lap : ℝ) + 2) * L)) *
          (L * (25 * Real.pi + 2 / Real.pi) * m_tot * U ^ 2 / Real.sqrt (N_idx : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
          Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N_idx : ℝ) := by
        dsimp only [m_tot]; ring

/-- Complete `HasEvanCosDecomp` isolation of `evanRawMom L W true true P Q n_lap` from ANY single
`HasEvanCosDecomp` component given a uniform bound `E_sp` on every spurious `(P + A_off, Q + B_off)`
integral with `N ≤ A_off ∨ N ≤ B_off`. -/
private lemma evanCosDecomp_integral_split {L E_sp : ℝ} {N P Q n_lap k_card : ℕ}
    {c_pre w_res : ℝ} {W F : R3 → ℝ}
    (_hL : 0 < L) (hEsp : 0 ≤ E_sp) (hW_c : Continuous W)
    (hF : HasEvanCosDecomp L N P Q k_card c_pre w_res F)
    (hsp : ∀ P' Q' : ℕ, N ≤ P' ∨ N ≤ Q' →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)| ≤ E_sp) :
    |(∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F x) -
      (c_pre * w_res) * evanRawMom L W true true P Q n_lap| ≤
      (|c_pre| * (k_card : ℝ)) * E_sp := by
  obtain ⟨n_t, W_amp, A_off, B_off, i₀, hcard, hA0, hB0, hW0, hWb, hgap, hFeq⟩ := hF
  let T : Fin n_t → R3 → ℝ := fun i x =>
    W_amp i * (W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      Real.cos (Real.pi * ((P + A_off i : ℕ) : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((Q + B_off i : ℕ) : ℝ) * (x 2 + L / 2) / L))
  have hT_int : ∀ i : Fin n_t, IntegrableOn (T i) (boxSetND b3 L) volume := fun i =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul (((hW_c.mul
        (Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
            continuous_const)).div_const L))).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
            continuous_const)).div_const L))))
  have hpt : ∀ x : R3, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F x =
      c_pre * ∑ i : Fin n_t, T i x := fun x => by
    rw [hFeq x, ← mul_assoc, mul_comm _ c_pre, mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by dsimp only [T]; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, sl_integral_finset_sum Finset.univ (fun i _ => hT_int i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi0 : (∫ x in boxSetND b3 L, T i₀ x) = w_res * evanRawMom L W true true P Q n_lap := by
    dsimp only [T]
    rw [MeasureTheory.integral_const_mul, hW0, hA0, hB0, add_zero, add_zero]
    rfl
  rw [hi0]
  have hsub : c_pre * (w_res * evanRawMom L W true true P Q n_lap +
        ∑ i ∈ (Finset.univ : Finset (Fin n_t)).erase i₀, ∫ x in boxSetND b3 L, T i x) -
      (c_pre * w_res) * evanRawMom L W true true P Q n_lap =
      c_pre * ∑ i ∈ (Finset.univ : Finset (Fin n_t)).erase i₀, ∫ x in boxSetND b3 L, T i x := by
    ring
  rw [hsub, abs_mul]
  have hsum_b : |∑ i ∈ (Finset.univ : Finset (Fin n_t)).erase i₀, ∫ x in boxSetND b3 L, T i x| ≤
      (k_card : ℝ) * E_sp := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n_t)).erase i₀, E_sp := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          dsimp only [T]
          rw [MeasureTheory.integral_const_mul, abs_mul]
          have hbig : N ≤ P + A_off i ∨ N ≤ Q + B_off i := by
            rcases hgap i hne with hA | hB
            · left; omega
            · right; omega
          exact (mul_le_mul (hWb i) (hsp (P + A_off i) (Q + B_off i) hbig)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (((Finset.univ : Finset (Fin n_t)).erase i₀).card : ℝ) * E_sp := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k_card : ℝ) * E_sp := by
          refine mul_le_mul_of_nonneg_right ?_ hEsp
          have hc : ((Finset.univ : Finset (Fin n_t)).erase i₀).card ≤ k_card :=
            (Finset.card_le_univ _).trans_eq ((Fintype.card_fin n_t).trans hcard)
          exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left hsum_b (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- Both components of `navierEvanTransH L m N K As Bs` satisfy `HasEvanCosDecomp` at `(P, Q)`
with identical prefactor `(-1)^(m+1) / 4^(2m+1)` and aligned resonant sign (`|c_tot| ≥
1 / (8 * 4^(2m+1))`). -/
private lemma navierEvanTransH_decomp {L : ℝ} {m N K P Q As Bs : ℕ}
    (hm : 1 ≤ m) (hN1 : 1 ≤ N) (h3N : 3 * N ≤ 4 * K)
    (hAs : As = 2 * m * N + K + P) (hBs : Bs = 2 * m * K + N + Q)
    (hamp_lo : (1 / 8 : ℝ) ≤ ((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ)) /
      (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2))) :
    ∃ (w₁ w₂ : ℝ),
      HasEvanCosDecomp L N P Q (4 ^ (2 * m + 1))
        ((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) w₁
        (fun x => shearTransFactor L As Bs K N x * shearTransFactor L N K N K x ^ m) ∧
      HasEvanCosDecomp L N P Q (4 ^ (2 * m + 1))
        ((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) w₂
        (fun x => (shearTransFactor L As Bs N K x * shearTransFactor L N K K N x) *
          shearTransFactor L N K N K x ^ (m - 1)) ∧
      (1 / (8 * (4 : ℝ) ^ (2 * m + 1))) ≤
        |((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) * w₁ +
          2 * (m : ℝ) * (((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) * w₂)| := by
  set w₁ : ℝ := -((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ)) /
    (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((K : ℝ) ^ 2 + (N : ℝ) ^ 2))
  set w₂ : ℝ := -(((As : ℝ) * (N : ℝ) + (Bs : ℝ) * (K : ℝ)) /
      (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2))) *
    ((2 * (N : ℝ) * (K : ℝ)) /
      (Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) * Real.sqrt ((K : ℝ) ^ 2 + (N : ℝ) ^ 2)))
  have hb1 := hasEvanCosDecomp_T2w (L := L) h3N
    (P_base := P + 2 * m * N) (Q_base := Q + 2 * m * K)
    (by omega : As = (P + 2 * m * N) + K) (by omega : Bs = (Q + 2 * m * K) + N)
  have hd1 := hasEvanCosDecomp_mul_T11_pow hN1 h3N m hb1
  have hcard1 : 16 ^ m * 4 = 4 ^ (2 * m + 1) := by
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_succ]
  have hc1 : (-1 / 4 : ℝ) * (-1 / 16 : ℝ) ^ m = (-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1) := by
    have h16 : (-1 / 16 : ℝ) = (-1 : ℝ) / (4 : ℝ) ^ 2 := by norm_num
    rw [h16, div_pow, ← pow_mul, show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by ring,
      div_mul_div_comm, show (-1 : ℝ) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m + 1) by rw [pow_succ]; ring,
      show (4 : ℝ) * (4 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * m + 1) by rw [pow_succ]; ring]
  rw [hcard1, hc1] at hd1
  have hAs2 : As = (P + 2 * (m - 1) * N) + 2 * N + K := by
    have : 2 * (m - 1) * N + 2 * N = 2 * m * N := by
      calc 2 * (m - 1) * N + 2 * N = 2 * ((m - 1) + 1) * N := by ring
        _ = 2 * m * N := by rw [Nat.sub_add_cancel hm]
    omega
  have hBs2 : Bs = (Q + 2 * (m - 1) * K) + 2 * K + N := by
    have : 2 * (m - 1) * K + 2 * K = 2 * m * K := by
      calc 2 * (m - 1) * K + 2 * K = 2 * ((m - 1) + 1) * K := by ring
        _ = 2 * m * K := by rw [Nat.sub_add_cancel hm]
    omega
  have hb2 := hasEvanCosDecomp_T1w_T12 (L := L) h3N hAs2 hBs2
  have hd2 := hasEvanCosDecomp_mul_T11_pow hN1 h3N (m - 1) hb2
  have hcard2 : 16 ^ (m - 1) * 64 = 4 ^ (2 * m + 1) := by
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, show (64 : ℕ) = 4 ^ 3 by norm_num,
      ← pow_mul, ← pow_add]
    congr 1; omega
  have hc2 : (1 / 64 : ℝ) * (-1 / 16 : ℝ) ^ (m - 1) =
      (-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1) := by
    have h16 : (-1 / 16 : ℝ) = (-1 : ℝ) / (4 : ℝ) ^ 2 := by norm_num
    have h64 : (1 / 64 : ℝ) = (1 : ℝ) / (4 : ℝ) ^ 3 := by norm_num
    have hsign : (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (m + 1) := by
      have hexp : m + 1 = (m - 1) + 2 := by omega
      rw [hexp, pow_add]; norm_num
    have hpow4 : (4 : ℝ) ^ 3 * (4 : ℝ) ^ (2 * (m - 1)) = (4 : ℝ) ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h16, h64, div_pow, ← pow_mul, div_mul_div_comm, one_mul, hsign, hpow4]
  rw [hcard2, hc2] at hd2
  refine ⟨w₁, w₂, hd1, hd2, ?_⟩
  have hfac : ((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) * w₁ +
      2 * (m : ℝ) * (((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) * w₂) =
      ((-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)) * (w₁ + 2 * (m : ℝ) * w₂) := by ring
  rw [hfac, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (2 * m + 1))]
  have hw1_neg : -w₁ ≥ 1 / 8 := by
    dsimp only [w₁]
    rw [add_comm ((K : ℝ) ^ 2) ((N : ℝ) ^ 2), neg_div, neg_neg]
    exact hamp_lo
  have hw2_nonpos : w₂ ≤ 0 := by
    dsimp only [w₂]
    have hpos1 : 0 ≤ ((As : ℝ) * (N : ℝ) + (Bs : ℝ) * (K : ℝ)) /
        (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2)) := by
      positivity
    have hpos2 : 0 ≤ (2 * (N : ℝ) * (K : ℝ)) /
        (Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) * Real.sqrt ((K : ℝ) ^ 2 + (N : ℝ) ^ 2)) := by
      positivity
    nlinarith only [hpos1, hpos2]
  have hw_abs : (1 / 8 : ℝ) ≤ |w₁ + 2 * (m : ℝ) * w₂| := by
    have hm_nn : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    have h2m_w2 : 2 * (m : ℝ) * w₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_nn hw2_nonpos
    rw [abs_of_neg (by linarith only [hw1_neg, h2m_w2])]
    linarith only [hw1_neg, h2m_w2]
  calc 1 / (8 * (4 : ℝ) ^ (2 * m + 1))
      = (1 / (4 : ℝ) ^ (2 * m + 1)) * (1 / 8) := by ring
    _ ≤ (1 / (4 : ℝ) ^ (2 * m + 1)) * |w₁ + 2 * (m : ℝ) * w₂| :=
        mul_le_mul_of_nonneg_left hw_abs (by positivity)

/-- Unified transverse isolation of `|evanRawMom L W true true P Q n_lap|` from a bound `B_exp_int`
on `|∫ W * exp((1 + n_lap)(x₀ + L/2)) * navierEvanTransH|` and a uniform bound `E_sp` on every
spurious `(P', Q')` cosine integral with `N ≤ P' ∨ N ≤ Q'`. -/
private lemma navier_evanTransH_isolate {L B_exp_int E_sp : ℝ}
    {m N K P Q n_lap As Bs : ℕ} {W : R3 → ℝ}
    (hL : 0 < L) (hEsp : 0 ≤ E_sp) (hm : 1 ≤ m) (hN1 : 1 ≤ N) (h3N : 3 * N ≤ 4 * K)
    (hAs : As = 2 * m * N + K + P) (hBs : Bs = 2 * m * K + N + Q)
    (hamp_lo : (1 / 8 : ℝ) ≤ ((As : ℝ) * (K : ℝ) + (Bs : ℝ) * (N : ℝ)) /
      (Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) * Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2)))
    (hW_c : Continuous W)
    (hI_b : |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      navierEvanTransH L m N K As Bs x| ≤ B_exp_int)
    (hsp : ∀ P' Q' : ℕ, N ≤ P' ∨ N ≤ Q' →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)| ≤ E_sp) :
    |evanRawMom L W true true P Q n_lap| ≤
      (8 * (4 : ℝ) ^ (2 * m + 1)) * (B_exp_int + (2 * (m : ℝ) + 1) * E_sp) := by
  obtain ⟨w₁, w₂, hd1, hd2, hctot_lo⟩ :=
    navierEvanTransH_decomp hm hN1 h3N hAs hBs hamp_lo
  set c_pre : ℝ := (-1 : ℝ) ^ (m + 1) / (4 : ℝ) ^ (2 * m + 1)
  set c_tot : ℝ := c_pre * w₁ + 2 * (m : ℝ) * (c_pre * w₂)
  have hc_abs : |c_pre| * ((4 ^ (2 * m + 1) : ℕ) : ℝ) = 1 := by
    dsimp only [c_pre]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (2 * m + 1)), Nat.cast_pow,
      Nat.cast_ofNat, one_div_mul_cancel (by positivity)]
  have hsp1 := evanCosDecomp_integral_split hL hEsp hW_c hd1 hsp
  have hsp2 := evanCosDecomp_integral_split hL hEsp hW_c hd2 hsp
  rw [hc_abs, one_mul] at hsp1 hsp2
  set F₁ : R3 → ℝ := fun x => shearTransFactor L As Bs K N x * shearTransFactor L N K N K x ^ m
  set F₂ : R3 → ℝ := fun x => (shearTransFactor L As Bs N K x * shearTransFactor L N K K N x) *
    shearTransFactor L N K N K x ^ (m - 1)
  have hF1_c : Continuous F₁ :=
    (shearTransFactor_continuous L As Bs K N).mul ((shearTransFactor_continuous L N K N K).pow m)
  have hF2_c : Continuous F₂ :=
    ((shearTransFactor_continuous L As Bs N K).mul (shearTransFactor_continuous L N K K N)).mul
      ((shearTransFactor_continuous L N K N K).pow (m - 1))
  have hE_c : Continuous (fun x : R3 => W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))) :=
    hW_c.mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))
  have hi1 : IntegrableOn (fun x : R3 => W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      F₁ x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (hE_c.mul hF1_c)
  have hi2 : IntegrableOn (fun x : R3 => 2 * (m : ℝ) *
      (W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₂ x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul (hE_c.mul hF2_c))
  have hH_split : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        navierEvanTransH L m N K As Bs x) =
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₁ x) +
      2 * (m : ℝ) *
        (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₂ x) := by
    have hpt : ∀ x : R3, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        navierEvanTransH L m N K As Bs x =
        (W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₁ x) +
        2 * (m : ℝ) * (W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₂ x) := fun x => by
      unfold navierEvanTransH; dsimp only [F₁, F₂]; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul]
  have hdiff_tot :
      |(∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
          navierEvanTransH L m N K As Bs x) -
        c_tot * evanRawMom L W true true P Q n_lap| ≤
      (2 * (m : ℝ) + 1) * E_sp := by
    rw [hH_split]
    have hrew : ((∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
            F₁ x) +
          2 * (m : ℝ) *
            (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₂ x)) -
        c_tot * evanRawMom L W true true P Q n_lap =
        ((∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₁ x) -
          (c_pre * w₁) * evanRawMom L W true true P Q n_lap) +
        2 * (m : ℝ) *
          ((∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) * F₂ x) -
            (c_pre * w₂) * evanRawMom L W true true P Q n_lap) := by
      dsimp only [c_tot]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
    have h2m := mul_le_mul_of_nonneg_left hsp2 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    linarith only [hsp1, h2m]
  have hct_b : |c_tot * evanRawMom L W true true P Q n_lap| ≤
      B_exp_int + (2 * (m : ℝ) + 1) * E_sp := by
    have htri := abs_sub_le (c_tot * evanRawMom L W true true P Q n_lap)
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        navierEvanTransH L m N K As Bs x) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith only [htri, hI_b, hdiff_tot]
  rw [abs_mul] at hct_b
  have hden_pos : 0 < 8 * (4 : ℝ) ^ (2 * m + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hct_b hden_pos.le
  have h1_le_ctot : 1 ≤ (8 * (4 : ℝ) ^ (2 * m + 1)) * |c_tot| :=
    calc (1 : ℝ)
        = (8 * (4 : ℝ) ^ (2 * m + 1)) * (1 / (8 * (4 : ℝ) ^ (2 * m + 1))) :=
          (mul_one_div_cancel hden_pos.ne').symm
      _ ≤ (8 * (4 : ℝ) ^ (2 * m + 1)) * |c_tot| :=
          mul_le_mul_of_nonneg_left hctot_lo hden_pos.le
  have hlo := mul_le_mul_of_nonneg_right h1_le_ctot
    (abs_nonneg (evanRawMom L W true true P Q n_lap))
  linarith only [hmul, hlo,
    show 1 * |evanRawMom L W true true P Q n_lap| = |evanRawMom L W true true P Q n_lap| from
      one_mul _,
    show (8 * (4 : ℝ) ^ (2 * m + 1)) * |c_tot| * |evanRawMom L W true true P Q n_lap| =
      (8 * (4 : ℝ) ^ (2 * m + 1)) * (|c_tot| * |evanRawMom L W true true P Q n_lap|) by ring]

/-- **Quantitative `C¹` Evanescent Laplace–Cosine Moment Bound (`m ≥ 1`):**
Bounds `|evanRawMom L W true true P Q n_lap|` for `W = q m - p m` (`ContDiff ℝ 1 W`) from the
rescaled 2-wave evanescent integral bound `E_dtn`. -/
theorem navier_evanRawMom_bound_C1
    {L mu ω M_W M_dW E_dtn : ℝ} {m N_idx P Q n_lap : ℕ}
    (hL : 0 < L) (hmu : 0 < mu) (hω_nn : 0 ≤ ω)
    (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW) (hEdtn : 0 ≤ E_dtn) (hm : 1 ≤ m)
    (hN_lo : 16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
      (N_idx : ℝ))
    (hN_k : 16 * ((ω / Real.sqrt mu) * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16 ≤
      (N_idx : ℝ))
    (hN_rate : (20 * Real.pi / L) * (2 * (m : ℝ) + 1) *
      (navierEvanTargetC m L P Q n_lap + (ω / Real.sqrt mu) * L / Real.pi +
        (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ Real.sqrt (N_idx : ℝ))
    {W : R3 → ℝ} (hW_cd : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j W x| ≤ M_dW)
    (hI_b :
      let c_t := navierEvanTargetC m L P Q n_lap
      let D := Nat.floor (Real.sqrt (c_t * (N_idx : ℝ)))
      let K := N_idx - D
      let As := 2 * m * N_idx + K + P
      let Bs := 2 * m * K + N_idx + Q
      let γs := wgEvanFreq L (ω / Real.sqrt mu) (As - 1) (Bs - 1)
      let u₁ := topFaceShearEvan L mu ω (N_idx - 1) (K - 1)
      let u₂ := topFaceShearEvan L mu ω (K - 1) (N_idx - 1)
      let w := botFaceShearEvan L mu ω (As - 1) (Bs - 1)
      Real.exp (-γs * L) *
        |∫ x in boxSetND b3 L, W x *
          (‖u₁ x‖ ^ (2 * m) * ⟪u₂ x, w x⟫_ℝ +
            2 * (m : ℝ) * ‖u₁ x‖ ^ (2 * (m - 1)) * ⟪u₁ x, u₂ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ)| ≤ E_dtn) :
    let U := navierEvanTargetC m L P Q n_lap + (ω / Real.sqrt mu) * L / Real.pi +
      (P : ℝ) + (Q : ℝ) + 1
    |evanRawMom L W true true P Q n_lap| ≤
      (32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn +
      Real.exp (((n_lap : ℝ) + 2) * L) *
        ((8 * (4 : ℝ) ^ (2 * m + 1)) * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 *
          (25 * Real.pi + 3 / Real.pi) * (2 * M_W + L * M_dW) *
          U ^ 2 / Real.sqrt (N_idx : ℝ)) := by
  intro U
  set ks : ℝ := ω / Real.sqrt mu
  have hks_nn : 0 ≤ ks := div_nonneg hω_nn (Real.sqrt_nonneg _)
  set c_t := navierEvanTargetC m L P Q n_lap
  set D := Nat.floor (Real.sqrt (c_t * (N_idx : ℝ)))
  set K := N_idx - D
  set As := 2 * m * N_idx + K + P
  set Bs := 2 * m * K + N_idx + Q
  set γ₁ := wgEvanFreq L ks (N_idx - 1) (K - 1)
  set γs := wgEvanFreq L ks (As - 1) (Bs - 1)
  obtain ⟨hK1, _, h3N, hA1, hB1, _, _, hγ1_lo, hγs_lo, _, _, hamp_lo, hrate⟩ :=
    navier_evan_rate_and_mode_bounds hL hks_nn hm hN_lo hN_k
  have hN_ge16 : (16 : ℝ) ≤ (N_idx : ℝ) := by
    have hRk_nn : (0 : ℝ) ≤ ks * L / Real.pi := by positivity
    have hPQ_nn : (0 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by positivity
    linarith only [hN_k, hRk_nn, hPQ_nn]
  have hN_ge4 : (4 : ℝ) ≤ (N_idx : ℝ) := by linarith only [hN_ge16]
  have hN1 : 1 ≤ N_idx := by exact_mod_cast (by linarith only [hN_ge4] : (1 : ℝ) ≤ (N_idx : ℝ))
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by linarith only [hN_ge4]
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hN_ge4])).trans_eq (Real.sqrt_sq hN_pos.le)
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have hct_pos := navierEvanTargetC_pos hm hL P Q n_lap
    have hRk_nn : (0 : ℝ) ≤ ks * L / Real.pi := by positivity
    dsimp only [U]
    linarith only [hct_pos, hRk_nn, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  set K_ax : ℝ → ℝ := fun t => (2 : ℝ) ^ (2 * m + 2) * Real.exp (-γs * L) *
    (Real.sinh (γ₁ * (t + L / 2)) ^ (2 * m + 1) * Real.sinh (γs * (L / 2 - t)))
  have hKax_b : |∫ x in boxSetND b3 L, W x * K_ax (x 0) * navierEvanTransH L m N_idx K As Bs x| ≤
      (2 : ℝ) ^ (2 * m + 2) * E_dtn := by
    have heq : (∫ x in boxSetND b3 L, W x * K_ax (x 0) * navierEvanTransH L m N_idx K As Bs x) =
        ((2 : ℝ) ^ (2 * m + 2) * Real.exp (-γs * L)) *
          (∫ x in boxSetND b3 L, W x *
            (‖topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x‖ ^ (2 * m) *
              ⟪topFaceShearEvan L mu ω (K - 1) (N_idx - 1) x,
                botFaceShearEvan L mu ω (As - 1) (Bs - 1) x⟫_ℝ +
              2 * (m : ℝ) *
                ‖topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x‖ ^ (2 * (m - 1)) *
                ⟪topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x,
                  topFaceShearEvan L mu ω (K - 1) (N_idx - 1) x⟫_ℝ *
                ⟪topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x,
                  botFaceShearEvan L mu ω (As - 1) (Bs - 1) x⟫_ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [navier_evan_twoWave_integrand_eq hm hN1 hK1 hA1 hB1 x]
      dsimp only [K_ax, γ₁, γs, ks]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 2)),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left hI_b (by positivity)
  have hax_rep := navier_evan_axial_replace_le hL hMW hm hN_ge4 hU_ge1 hγ1_lo hγs_lo hrate hN_rate
    hW_cd.continuous (navierEvanTransH_continuous L m N_idx K As Bs)
    hW_b (abs_navierEvanTransH_le L m N_idx K As Bs)
  set E_ax : ℝ := M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
    Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N_idx : ℝ)
  have hExp_b : |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
      navierEvanTransH L m N_idx K As Bs x| ≤
      (2 : ℝ) ^ (2 * m + 2) * E_dtn + E_ax := by
    have htri := abs_sub_le
      (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        navierEvanTransH L m N_idx K As Bs x)
      (∫ x in boxSetND b3 L, W x * K_ax (x 0) * navierEvanTransH L m N_idx K As Bs x) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith only [htri, hKax_b, hax_rep]
  set E_sp : ℝ := L ^ 3 * Real.exp (((n_lap : ℝ) + 2) * L) *
    (2 * M_W + L * M_dW) / (Real.pi * Real.sqrt (N_idx : ℝ))
  have hsp : ∀ P' Q' : ℕ, N_idx ≤ P' ∨ N_idx ≤ Q' →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)| ≤ E_sp := by
    intro P' Q' hbig
    have hexp_b : ∀ x ∈ closedBox3 L,
        |Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2))| ≤ Real.exp (((n_lap : ℝ) + 2) * L) :=
      fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]
        have hx0 := dfh_mem_closedBox3_coord hx 0
        exact Real.exp_le_exp.mpr (by nlinarith only [hx0.2, hL, Nat.cast_nonneg (α := ℝ) n_lap])
    rcases hbig with hP' | hQ'
    · let H : R3 → ℝ := fun x => Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)
      have hH_c : Continuous H :=
        (Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          (Real.continuous_cos.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
              continuous_const)).div_const L))
      have hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ Real.exp (((n_lap : ℝ) + 2) * L) := fun x hx => by
        dsimp only [H]; rw [abs_mul]
        exact (mul_le_mul (hexp_b x hx) (Real.abs_cos_le_one _)
          (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
      have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 1 t y) = H (boxPoint b3 1 0 y) :=
        fun y t => by
          dsimp only [H]
          have h0 : (boxPoint b3 1 t y) (0 : Fin 3) = (boxPoint b3 1 0 y) (0 : Fin 3) := by
            have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
            rw [← sl_inner_b3, ← sl_inner_b3, ← h10, boxPoint_inner_succAbove,
              boxPoint_inner_succAbove]
          have h2 : (boxPoint b3 1 t y) (2 : Fin 3) = (boxPoint b3 1 0 y) (2 : Fin 3) := by
            have h12 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
            rw [← sl_inner_b3, ← sl_inner_b3, ← h12, boxPoint_inner_succAbove,
              boxPoint_inner_succAbove]
          rw [h0, h2]
      have hΩ_ge : Real.pi * Real.sqrt (N_idx : ℝ) / L ≤ |Real.pi * (P' : ℝ) / L| := by
        have hP_ge : Real.sqrt (N_idx : ℝ) ≤ (P' : ℝ) :=
          hsqN_le.trans (by exact_mod_cast hP')
        rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * (P' : ℝ) / L)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP_ge Real.pi_pos.le) hL.le
      have hΩ_ne : Real.pi * (P' : ℝ) / L ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (by positivity) hΩ_ge)
      have hrew : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
            Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)) =
          ∫ x in boxSetND b3 L, W x * H x *
            Real.cos ((Real.pi * (P' : ℝ) / L) * (x 1 + L / 2) + 0) :=
        MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          dsimp only [H]; rw [add_zero, show Real.pi * (P' : ℝ) * (x 1 + L / 2) / L =
            (Real.pi * (P' : ℝ) / L) * (x 1 + L / 2) by ring]; ring
      rw [hrew]
      refine (abs_boxIntegral_mul_cos_coord_le hL hMW hMdW (Real.exp_pos _).le hΩ_ne 1
        hW_cd hH_c hH_ind hH_b hW_b (hdW_b 1) (φ := 0)).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_ge).trans_eq ?_
      dsimp only [E_sp]
      field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne']
    · let H : R3 → ℝ := fun x => Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L)
      have hH_c : Continuous H :=
        (Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          (Real.continuous_cos.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
              continuous_const)).div_const L))
      have hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ Real.exp (((n_lap : ℝ) + 2) * L) := fun x hx => by
        dsimp only [H]; rw [abs_mul]
        exact (mul_le_mul (hexp_b x hx) (Real.abs_cos_le_one _)
          (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
      have hH_ind : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 2 t y) = H (boxPoint b3 2 0 y) :=
        fun y t => by
          dsimp only [H]
          have h0 : (boxPoint b3 2 t y) (0 : Fin 3) = (boxPoint b3 2 0 y) (0 : Fin 3) := by
            have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
            rw [← sl_inner_b3, ← sl_inner_b3, ← h20, boxPoint_inner_succAbove,
              boxPoint_inner_succAbove]
          have h1 : (boxPoint b3 2 t y) (1 : Fin 3) = (boxPoint b3 2 0 y) (1 : Fin 3) := by
            have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
            rw [← sl_inner_b3, ← sl_inner_b3, ← h21, boxPoint_inner_succAbove,
              boxPoint_inner_succAbove]
          rw [h0, h1]
      have hΩ_ge : Real.pi * Real.sqrt (N_idx : ℝ) / L ≤ |Real.pi * (Q' : ℝ) / L| := by
        have hQ_ge : Real.sqrt (N_idx : ℝ) ≤ (Q' : ℝ) :=
          hsqN_le.trans (by exact_mod_cast hQ')
        rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * (Q' : ℝ) / L)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ_ge Real.pi_pos.le) hL.le
      have hΩ_ne : Real.pi * (Q' : ℝ) / L ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (by positivity) hΩ_ge)
      have hrew : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
            Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)) =
          ∫ x in boxSetND b3 L, W x * H x *
            Real.cos ((Real.pi * (Q' : ℝ) / L) * (x 2 + L / 2) + 0) :=
        MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          dsimp only [H]; rw [add_zero, show Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L =
            (Real.pi * (Q' : ℝ) / L) * (x 2 + L / 2) by ring]; ring
      rw [hrew]
      refine (abs_boxIntegral_mul_cos_coord_le hL hMW hMdW (Real.exp_pos _).le hΩ_ne 2
        hW_cd hH_c hH_ind hH_b hW_b (hdW_b 2) (φ := 0)).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_ge).trans_eq ?_
      dsimp only [E_sp]
      field_simp [hL.ne', Real.pi_ne_zero, hsqN_pos.ne']
  have hiso := navier_evanTransH_isolate hL (by dsimp only [E_sp]; positivity)
    hm hN1 h3N rfl rfl hamp_lo hW_cd.continuous hExp_b hsp
  refine hiso.trans ?_
  have h16_le : (8 * (4 : ℝ) ^ (2 * m + 1)) * (2 : ℝ) ^ (2 * m + 2) ≤
      32 * (16 : ℝ) ^ (2 * m + 1) := by
    have h42 : (4 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ (2 * m + 1) = (8 : ℝ) ^ (2 * m + 1) := by
      rw [← mul_pow]; norm_num
    have h8_le : (8 : ℝ) ^ (2 * m + 1) ≤ (16 : ℝ) ^ (2 * m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hrew : (8 * (4 : ℝ) ^ (2 * m + 1)) * (2 : ℝ) ^ (2 * m + 2) =
        16 * ((4 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ (2 * m + 1)) := by
      rw [pow_succ (2 : ℝ) (2 * m + 1)]; ring
    rw [hrew, h42]
    have h16_pos : (0 : ℝ) ≤ (16 : ℝ) ^ (2 * m + 1) := by positivity
    have hmul8 := mul_le_mul_of_nonneg_left h8_le (by norm_num : (0 : ℝ) ≤ 16)
    linarith only [h16_pos, hmul8]
  have hdtn_term : (8 * (4 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (2 * m + 2) * E_dtn) ≤
      (32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h16_le hEdtn
  have hMW_le : M_W ≤ 2 * M_W + L * M_dW := by nlinarith only [hMW, hMdW, hL]
  have hm1_r : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [this]
  have hU2_ge1 : (1 : ℝ) ≤ U ^ 2 := by nlinarith only [hU_ge1]
  have hEax_le : E_ax ≤
      (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) * U ^ 2 /
        Real.sqrt (N_idx : ℝ) := by
    dsimp only [E_ax]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hpos : 0 ≤ (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hMW_le hpos
    linarith only [hmul,
      show (2 * M_W + L * M_dW) *
          ((2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
            Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2) =
        (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
          Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) * U ^ 2 by ring]
  have hEsp_le : (2 * (m : ℝ) + 1) * E_sp ≤
      (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (1 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) * U ^ 2 /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : (2 * (m : ℝ) + 1) * E_sp =
        ((2 * (m : ℝ) + 1) * (L ^ 3 * (1 / Real.pi) *
          Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW))) /
          Real.sqrt (N_idx : ℝ) := by
      dsimp only [E_sp]; field_simp [Real.pi_ne_zero, hsqN_pos.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hfac_nn : 0 ≤ L ^ 3 * (1 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) := by positivity
    have h2m_U : 2 * (m : ℝ) + 1 ≤ (2 * (m : ℝ) + 1) ^ 2 * U ^ 2 := by
      have hsq : 2 * (m : ℝ) + 1 ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith only [hm1_r]
      exact hsq.trans (le_mul_of_one_le_right (by positivity) hU2_ge1)
    have hmul := mul_le_mul_of_nonneg_right h2m_U hfac_nn
    linarith only [hmul,
      show ((2 * (m : ℝ) + 1) ^ 2 * U ^ 2) *
          (L ^ 3 * (1 / Real.pi) * Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW)) =
        (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (1 / Real.pi) *
          Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) * U ^ 2 by ring]
  have hsum_err : E_ax + (2 * (m : ℝ) + 1) * E_sp ≤
      (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 3 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) * U ^ 2 /
        Real.sqrt (N_idx : ℝ) := by
    have hadd := add_le_add hEax_le hEsp_le
    refine hadd.trans_eq ?_
    rw [← add_div]
    congr 1; ring
  have hmul_err := mul_le_mul_of_nonneg_left hsum_err
    (by positivity : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ (2 * m + 1))
  have hcomb : (8 * (4 : ℝ) ^ (2 * m + 1)) *
      (((2 : ℝ) ^ (2 * m + 2) * E_dtn + E_ax) + (2 * (m : ℝ) + 1) * E_sp) =
      (8 * (4 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (2 * m + 2) * E_dtn) +
      (8 * (4 : ℝ) ^ (2 * m + 1)) * (E_ax + (2 * (m : ℝ) + 1) * E_sp) := by ring
  have hrhs_err : (8 * (4 : ℝ) ^ (2 * m + 1)) *
      ((2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 3 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * (2 * M_W + L * M_dW) * U ^ 2 /
        Real.sqrt (N_idx : ℝ)) =
      Real.exp (((n_lap : ℝ) + 2) * L) *
        ((8 * (4 : ℝ) ^ (2 * m + 1)) * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 *
          (25 * Real.pi + 3 / Real.pi) * (2 * M_W + L * M_dW) * U ^ 2 /
          Real.sqrt (N_idx : ℝ)) := by
    field_simp [hsqN_pos.ne']
  rw [hcomb]
  rw [hrhs_err] at hmul_err
  linarith only [hdtn_term, hmul_err]

/-- **Zero-`C¹` (`Continuous` `W` only!) Exact Evanescent Moment Vanishing (`m ≥ 1`):**
Combines `navier_evan_axial_replace_le`, `navier_evanTransH_isolate`, and Parseval
Riemann–Lebesgue decay (`evanRot_riemann_lebesgue_bound`) to send `N_idx → ∞` without ANY
differentiability assumption on `W`! -/
theorem navier_evanRawMom_eq_zero_C0
    {L mu ω : ℝ} {m P Q n_lap : ℕ}
    (hL : 0 < L) (_hmu : 0 < mu) (hω_nn : 0 ≤ ω) (hm : 1 ≤ m)
    {W : R3 → ℝ} (hW_c : Continuous W)
    (hI_zero : ∀ N_idx : ℕ,
      let c_t := navierEvanTargetC m L P Q n_lap
      let D := Nat.floor (Real.sqrt (c_t * (N_idx : ℝ)))
      let K := N_idx - D
      let As := 2 * m * N_idx + K + P
      let Bs := 2 * m * K + N_idx + Q
      (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L (N_idx - 1) (K - 1) ^ 2 →
      (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 →
      ∫ x in boxSetND b3 L, W x *
        (‖topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x‖ ^ (2 * m) *
          ⟪topFaceShearEvan L mu ω (K - 1) (N_idx - 1) x,
            botFaceShearEvan L mu ω (As - 1) (Bs - 1) x⟫_ℝ +
          2 * (m : ℝ) *
            ‖topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x‖ ^ (2 * (m - 1)) *
            ⟪topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x,
              topFaceShearEvan L mu ω (K - 1) (N_idx - 1) x⟫_ℝ *
            ⟪topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x,
              botFaceShearEvan L mu ω (As - 1) (Bs - 1) x⟫_ℝ) = 0) :
    evanRawMom L W true true P Q n_lap = 0 := by
  obtain ⟨M_W0, hMW0⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hW_c.continuousOn
  set M_W : ℝ := max M_W0 0
  have hMW : 0 ≤ M_W := le_max_right M_W0 0
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hMW0 x hx : |W x| ≤ M_W0).trans (le_max_left M_W0 0)
  suffices hε_all : ∀ ε : ℝ, 0 < ε → |evanRawMom L W true true P Q n_lap| ≤ ε by
    by_contra hne
    have hpos : 0 < |evanRawMom L W true true P Q n_lap| := abs_pos.mpr hne
    linarith only [hε_all (|evanRawMom L W true true P Q n_lap| / 2) (half_pos hpos), hpos]
  intro ε hε
  set c_iso : ℝ := 8 * (4 : ℝ) ^ (2 * m + 1)
  have hciso_pos : 0 < c_iso := by dsimp only [c_iso]; positivity
  set ε_sp : ℝ := ε / (2 * c_iso * (2 * (m : ℝ) + 1))
  have hεsp_pos : 0 < ε_sp := by dsimp only [ε_sp]; positivity
  obtain ⟨N_RL, hRL_b⟩ := evanRot_riemann_lebesgue_bound hL
    (hW_c.mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))) hεsp_pos
  set ks : ℝ := ω / Real.sqrt mu
  have hks_nn : 0 ≤ ks := div_nonneg hω_nn (Real.sqrt_nonneg _)
  set c_t := navierEvanTargetC m L P Q n_lap
  set U : ℝ := c_t + ks * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have hRk_nn : (0 : ℝ) ≤ ks * L / Real.pi := by positivity
    dsimp only [U]
    linarith only [navierEvanTargetC_pos hm hL P Q n_lap, hRk_nn,
      Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
  set C_ax : ℝ := c_iso * (M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
    Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2)
  set R_req : ℝ :=
    max (16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1))
      (max (16 * (ks * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16)
        (max (N_RL : ℝ)
          (max (((20 * Real.pi / L) * (2 * (m : ℝ) + 1) * U ^ 2) ^ 2)
            ((2 * (C_ax + 1) / ε) ^ 2))))
  set N_idx : ℕ := Nat.ceil (max R_req 16)
  have hN_ge_req : R_req ≤ (N_idx : ℝ) := (le_max_left R_req 16).trans (Nat.le_ceil _)
  have hN_ge16 : (16 : ℝ) ≤ (N_idx : ℝ) := (le_max_right R_req 16).trans (Nat.le_ceil _)
  have hN_ge4 : (4 : ℝ) ≤ (N_idx : ℝ) := by linarith only [hN_ge16]
  have hN1 : 1 ≤ N_idx := by exact_mod_cast (by linarith only [hN_ge4] : (1 : ℝ) ≤ (N_idx : ℝ))
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr (by linarith only [hN_ge4])
  have hN_lo : 16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
      (N_idx : ℝ) := (le_max_left _ _).trans hN_ge_req
  have hN_k : 16 * (ks * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16 ≤ (N_idx : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge_req
  have hN_RL : N_RL ≤ N_idx := by
    have : (N_RL : ℝ) ≤ (N_idx : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_req
    exact_mod_cast this
  have hN_rate : (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * U ^ 2 ≤ Real.sqrt (N_idx : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt
      (((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_req))
  have hCax_le : C_ax / Real.sqrt (N_idx : ℝ) ≤ ε / 2 := by
    have h2 : 2 * (C_ax + 1) / ε ≤ Real.sqrt (N_idx : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt
        (((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_req))
    rw [div_le_iff₀ hsqN_pos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [(div_le_iff₀ hε).mp h2]
  set D := Nat.floor (Real.sqrt (c_t * (N_idx : ℝ)))
  set K := N_idx - D
  set As := 2 * m * N_idx + K + P
  set Bs := 2 * m * K + N_idx + Q
  set γ₁ := wgEvanFreq L ks (N_idx - 1) (K - 1)
  set γs := wgEvanFreq L ks (As - 1) (Bs - 1)
  obtain ⟨hK1, _, h3N, hA1, hB1, hev1, hevS, hγ1_lo, hγs_lo, _, _, hamp_lo, hrate⟩ :=
    navier_evan_rate_and_mode_bounds hL hks_nn hm hN_lo hN_k
  have hKax_zero : ∫ x in boxSetND b3 L, W x *
      ((2 : ℝ) ^ (2 * m + 2) * Real.exp (-γs * L) *
        (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (2 * m + 1) * Real.sinh (γs * (L / 2 - x 0)))) *
      navierEvanTransH L m N_idx K As Bs x = 0 := by
    have heq : (∫ x in boxSetND b3 L, W x *
        ((2 : ℝ) ^ (2 * m + 2) * Real.exp (-γs * L) *
          (Real.sinh (γ₁ * (x 0 + L / 2)) ^ (2 * m + 1) * Real.sinh (γs * (L / 2 - x 0)))) *
        navierEvanTransH L m N_idx K As Bs x) =
      ((2 : ℝ) ^ (2 * m + 2) * Real.exp (-γs * L)) *
        (∫ x in boxSetND b3 L, W x *
          (‖topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x‖ ^ (2 * m) *
            ⟪topFaceShearEvan L mu ω (K - 1) (N_idx - 1) x,
              botFaceShearEvan L mu ω (As - 1) (Bs - 1) x⟫_ℝ +
            2 * (m : ℝ) *
              ‖topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x‖ ^ (2 * (m - 1)) *
              ⟪topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x,
                topFaceShearEvan L mu ω (K - 1) (N_idx - 1) x⟫_ℝ *
              ⟪topFaceShearEvan L mu ω (N_idx - 1) (K - 1) x,
                botFaceShearEvan L mu ω (As - 1) (Bs - 1) x⟫_ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [navier_evan_twoWave_integrand_eq hm hN1 hK1 hA1 hB1 x]
      dsimp only [γ₁, γs, ks]; ring
    rw [heq, hI_zero N_idx hev1 hevS, mul_zero]
  have hax_rep := navier_evan_axial_replace_le hL hMW hm hN_ge4 hU_ge1 hγ1_lo hγs_lo hrate hN_rate
    hW_c (navierEvanTransH_continuous L m N_idx K As Bs)
    hW_b (abs_navierEvanTransH_le L m N_idx K As Bs)
  dsimp only at hax_rep
  rw [hKax_zero, zero_sub, abs_neg] at hax_rep
  have hsp : ∀ P' Q' : ℕ, N_idx ≤ P' ∨ N_idx ≤ Q' →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n_lap : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (P' : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (Q' : ℝ) * (x 2 + L / 2) / L)| ≤ ε_sp := fun P' Q' hbig => by
    have hbig' : N_RL ≤ P' ∨ N_RL ≤ Q' :=
      hbig.elim (fun h => Or.inl (hN_RL.trans h)) (fun h => Or.inr (hN_RL.trans h))
    simpa using hRL_b true true P' Q' hbig'
  have hiso := navier_evanTransH_isolate hL hεsp_pos.le hm hN1 h3N rfl rfl hamp_lo hW_c hax_rep hsp
  refine hiso.trans ?_
  have hsp_cancel : c_iso * ((2 * (m : ℝ) + 1) * ε_sp) = ε / 2 := by
    dsimp only [ε_sp]
    have h2m_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hciso_pos.ne', h2m_ne]
  have hax_eq : c_iso * (M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
      Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N_idx : ℝ)) =
      C_ax / Real.sqrt (N_idx : ℝ) := by
    dsimp only [C_ax]; ring
  linarith only [hsp_cancel, hax_eq, hCax_le,
    show (8 * (4 : ℝ) ^ (2 * m + 1)) *
      (M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N_idx : ℝ) +
        (2 * (m : ℝ) + 1) * ε_sp) =
      c_iso * (M_W * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 * (25 * Real.pi + 2 / Real.pi) *
        Real.exp (((n_lap : ℝ) + 2) * L) * U ^ 2 / Real.sqrt (N_idx : ℝ)) +
      c_iso * ((2 * (m : ℝ) + 1) * ε_sp) by dsimp only [c_iso]; ring]

/-! ### Section 4: Parameter Selection & Headline Theorems 2, 3, 4, 5 -/

private lemma nav_exp_three_lt_27 : Real.exp 3 < 27 := by
  have h1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h3]
  nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]

private lemma nav_log_gt_three {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    3 < Real.log (1 / δ) := by
  have h27 : (27 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlt : Real.exp 3 < 1 / δ := lt_of_lt_of_le nav_exp_three_lt_27 h27
  have h := Real.log_lt_log (Real.exp_pos 3) hlt
  rwa [Real.log_exp] at h

private lemma nav_log_log_gt_one {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    1 < Real.log (Real.log (1 / δ)) := by
  have h1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hlt : Real.exp 1 < Real.log (1 / δ) := lt_trans h1 (nav_log_gt_three hδ_pos hδ_le)
  have h := Real.log_lt_log (Real.exp_pos 1) hlt
  rwa [Real.log_exp] at h

private lemma nav_pow_le_factorial_mul_exp (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ r ≤ (r.factorial : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx r
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rwa [div_le_iff₀ hf, mul_comm] at h

private lemma nav_pow_div_exp_le (r : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ r / Real.exp (a * x) ≤ (r.factorial : ℝ) / a ^ r := by
  have h := nav_pow_le_factorial_mul_exp r (mul_nonneg ha.le hx)
  rw [mul_pow] at h
  rw [div_le_div_iff₀ (Real.exp_pos _) (pow_pos ha r)]
  linarith [h]

private lemma nav_eq_zero_on_closedBox3_of_evanRawMom_zero
    {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W)
    (hmom : ∀ P Q n : ℕ, evanRawMom L W true true P Q n = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hW.continuousOn
  set M_W : ℝ := max M_raw 0
  have hMW : 0 ≤ M_W := le_max_right M_raw 0
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hM_raw x hx : |W x| ≤ M_raw).trans (le_max_left M_raw 0)
  have hcoeff_zero : ∀ n : Fin 3 → ℕ, mixBasisCoeff L ![false, true, true] W n = 0 := by
    intro n
    have hn_eq : n = ![n 0, n 1, n 2] := by ext i; fin_cases i <;> rfl
    rw [hn_eq]
    by_contra hne
    have hpos : 0 < |mixBasisCoeff L ![false, true, true] W ![n 0, n 1, n 2]| := abs_pos.mpr hne
    set C_n : ℝ := M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
      (2 + 3 * (Real.pi * ((n 0 : ℝ) + 1) / L) + (Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2)
    set K : ℕ :=
      max 2 (Nat.floor (C_n / |mixBasisCoeff L ![false, true, true] W ![n 0, n 1, n 2]|) + 1)
    have hK2 : 2 ≤ K := le_max_left _ _
    have hK_gt : C_n / |mixBasisCoeff L ![false, true, true] W ![n 0, n 1, n 2]| < (K : ℝ) := by
      have hfl := Nat.lt_floor_add_one
        (C_n / |mixBasisCoeff L ![false, true, true] W ![n 0, n 1, n 2]|)
      have hle :
          (Nat.floor (C_n / |mixBasisCoeff L ![false, true, true] W ![n 0, n 1, n 2]|) + 1 : ℝ) ≤
          (K : ℝ) := by exact_mod_cast le_max_right 2 _
      linarith
    have hb := abs_mixBasisCoeff_le_of_evanRawMom (η := 0) hL hMW le_rfl true true hW hW_b hK2
      (m₀ := n 0) (p := n 1) (q := n 2) fun k _ => by
        rw [hmom _ _ k, abs_zero, zero_mul]
    simp only [mul_zero, zero_mul, add_zero] at hb
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hK2
    have hlt : C_n / (K : ℝ) < |mixBasisCoeff L ![false, true, true] W ![n 0, n 1, n 2]| := by
      rw [div_lt_iff₀ hK_pos]
      have h1 := (div_lt_iff₀ hpos).mp hK_gt
      linarith
    linarith
  exact mixBasis3D_eq_zero_of_all_coeff_zero hL ![false, true, true] hW hcoeff_zero

private lemma nav_evan_low_coeff_bound {L M_W η T B_exp C_lap C_mom_pre C_low : ℝ}
    {K M_cut : ℕ} {W : R3 → ℝ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hη_nn : 0 ≤ η) (hT_pos : 0 < T) (hT_ge1 : 1 ≤ T)
    (hBe_def : B_exp = (3 * Real.exp L + 1) / (Real.exp L - 1))
    (hlogBe_pos : 0 < Real.log B_exp)
    (hK2 : 2 ≤ K) (hK_ge : T / (8 * Real.log B_exp) ≤ (K : ℝ))
    (hM_le : (M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5))
    (hClap_def : C_lap = M_W * Real.sqrt (2 / L) *
      (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
      (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * (8 * Real.log B_exp))
    (hη_BeK : (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) * (η * B_exp ^ K) ≤
      C_mom_pre / T ^ ((3 : ℝ) / 5))
    (hClow_def : C_low = C_lap + C_mom_pre)
    (hW_c : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    {n : Fin 3 → ℕ} (hn0 : n 0 < M_cut)
    (hmom : ∀ n_lap : ℕ, n_lap ≤ K →
      |evanRawMom L W true true (n 1) (n 2) n_lap| ≤
        η * Real.exp (((n_lap : ℝ) + 2) * L)) :
    |mixBasisCoeff L ![false, true, true] W n| ≤ C_low / T ^ ((3 : ℝ) / 5) := by
  have hn_eq : n = ![n 0, n 1, n 2] := by ext i; fin_cases i <;> rfl
  rw [hn_eq]
  have hmb := abs_mixBasisCoeff_le_of_evanRawMom hL hMW hη_nn true true hW_c hW_b hK2
    (m₀ := n 0) (p := n 1) (q := n 2) fun n_lap hnl => by
      simpa using hmom n_lap hnl
  have hT15_ge1 : (1 : ℝ) ≤ T ^ ((1 : ℝ) / 5) := Real.one_le_rpow hT_ge1 (by positivity)
  have hm0_le : ((n 0 : ℝ) + 1) ≤ T ^ ((1 : ℝ) / 5) :=
    (by exact_mod_cast (hn0 : n 0 + 1 ≤ M_cut) : ((n 0 : ℝ) + 1) ≤ (M_cut : ℝ)).trans hM_le
  have hquad : 2 + 3 * (Real.pi * ((n 0 : ℝ) + 1) / L) + (Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2 ≤
      (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * T ^ ((2 : ℝ) / 5) := by
    have hT25 : T ^ ((2 : ℝ) / 5) = (T ^ ((1 : ℝ) / 5)) ^ 2 := by
      rw [← Real.rpow_natCast (T ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul hT_pos.le]
      congr 1; norm_num
    have hT25_ge1 : (1 : ℝ) ≤ T ^ ((2 : ℝ) / 5) := Real.one_le_rpow hT_ge1 (by positivity)
    have hm0_le_T25 : ((n 0 : ℝ) + 1) ≤ T ^ ((2 : ℝ) / 5) :=
      hm0_le.trans (by rw [hT25]; nlinarith only [hT15_ge1])
    have hm0_sq : ((n 0 : ℝ) + 1) ^ 2 ≤ T ^ ((2 : ℝ) / 5) := by
      rw [hT25]; exact pow_le_pow_left₀ (by positivity) hm0_le 2
    rw [show (Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2 = (Real.pi / L) ^ 2 * ((n 0 : ℝ) + 1) ^ 2 by ring,
      show Real.pi * ((n 0 : ℝ) + 1) / L = (Real.pi / L) * ((n 0 : ℝ) + 1) by ring]
    have hLp : 0 < Real.pi / L := by positivity
    nlinarith only [hLp, hT25_ge1, hm0_le_T25, hm0_sq, sq_nonneg (Real.pi / L)]
  have hT25_div_T : T ^ ((2 : ℝ) / 5) / T = 1 / T ^ ((3 : ℝ) / 5) := by
    rw [div_eq_div_iff hT_pos.ne' (Real.rpow_pos_of_pos hT_pos _).ne', one_mul,
      ← Real.rpow_add hT_pos]; norm_num
  have hterm1 : M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
      (2 + 3 * (Real.pi * ((n 0 : ℝ) + 1) / L) + (Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2) / (K : ℝ) ≤
      C_lap / T ^ ((3 : ℝ) / 5) := by
    have hfac_nn : 0 ≤
        M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) := by positivity
    calc _ ≤ M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
            ((2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * T ^ ((2 : ℝ) / 5)) /
            (T / (8 * Real.log B_exp)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hquad hfac_nn)
            (by positivity) hK_ge
      _ = C_lap * (T ^ ((2 : ℝ) / 5) / T) := by
          rw [hClap_def]; field_simp [hT_pos.ne', hlogBe_pos.ne']
      _ = C_lap / T ^ ((3 : ℝ) / 5) := by rw [hT25_div_T]; ring
  have hterm2 : (2 / L) * η * Real.sqrt (2 / L) * Real.exp (2 * L) *
      ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K ≤ C_mom_pre / T ^ ((3 : ℝ) / 5) := by
    rw [← hBe_def]
    calc (2 / L) * η * Real.sqrt (2 / L) * Real.exp (2 * L) * B_exp ^ K
        = (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) * (η * B_exp ^ K) := by ring
      _ ≤ C_mom_pre / T ^ ((3 : ℝ) / 5) := hη_BeK
  refine hmb.trans ?_
  rw [hClow_def]
  linarith only [hterm1, hterm2,
    show (C_lap + C_mom_pre) / T ^ ((3 : ℝ) / 5) =
      C_lap / T ^ ((3 : ℝ) / 5) + C_mom_pre / T ^ ((3 : ℝ) / 5) by ring]

private lemma nav_evan_core_box_combine {L M_W C_low T : ℝ} {M_cut : ℕ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hClow : 0 ≤ C_low) (hT_pos : 0 < T) (hT_ge1 : 1 ≤ T)
    (hM_ge : T ^ ((1 : ℝ) / 5) / 2 ≤ (M_cut : ℝ))
    (hM_le : (M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5)) :
    C_low / T ^ ((3 : ℝ) / 5) * Real.sqrt ((M_cut : ℝ) ^ 3) +
      L / (Real.pi * (M_cut : ℝ)) * M_W * Real.sqrt (L ^ 3) ≤
    (C_low + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) + 1) / T ^ ((1 : ℝ) / 5) := by
  have hsqrtM3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ T ^ ((3 : ℝ) / 10) := by
    have h1 : (M_cut : ℝ) ^ 3 ≤ (T ^ ((1 : ℝ) / 5)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 3
    rw [← Real.rpow_natCast (T ^ ((1 : ℝ) / 5)) 3, ← Real.rpow_mul hT_pos.le] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le] at h2
    norm_num at h2; rwa [← Real.sqrt_eq_rpow] at h2
  have hp1 : C_low / T ^ ((3 : ℝ) / 5) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
      C_low / T ^ ((1 : ℝ) / 5) := by
    have hT_ratio : T ^ ((3 : ℝ) / 10) / T ^ ((3 : ℝ) / 5) = 1 / T ^ ((3 : ℝ) / 10) := by
      rw [div_eq_div_iff (Real.rpow_pos_of_pos hT_pos _).ne' (Real.rpow_pos_of_pos hT_pos _).ne',
        one_mul, ← Real.rpow_add hT_pos]
      congr 1; norm_num
    have hT_cmp : T ^ ((1 : ℝ) / 5) ≤ T ^ ((3 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    calc C_low / T ^ ((3 : ℝ) / 5) * Real.sqrt ((M_cut : ℝ) ^ 3)
        ≤ C_low / T ^ ((3 : ℝ) / 5) * T ^ ((3 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hsqrtM3 (by positivity)
      _ = C_low * (T ^ ((3 : ℝ) / 10) / T ^ ((3 : ℝ) / 5)) := by ring
      _ = C_low / T ^ ((3 : ℝ) / 10) := by rw [hT_ratio]; ring
      _ ≤ C_low / T ^ ((1 : ℝ) / 5) :=
          div_le_div_of_nonneg_left hClow (by positivity) hT_cmp
  have hp2 : L / (Real.pi * (M_cut : ℝ)) * M_W * Real.sqrt (L ^ 3) ≤
      (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) / T ^ ((1 : ℝ) / 5) := by
    have hdiv : L / (Real.pi * (M_cut : ℝ)) ≤ (2 * L / Real.pi) / T ^ ((1 : ℝ) / 5) := by
      calc L / (Real.pi * (M_cut : ℝ))
          ≤ L / (Real.pi * (T ^ ((1 : ℝ) / 5) / 2)) :=
            div_le_div_of_nonneg_left hL.le (by positivity)
              (mul_le_mul_of_nonneg_left hM_ge Real.pi_pos.le)
        _ = (2 * L / Real.pi) / T ^ ((1 : ℝ) / 5) := by
            field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos hT_pos _).ne']
    calc L / (Real.pi * (M_cut : ℝ)) * M_W * Real.sqrt (L ^ 3)
        ≤ ((2 * L / Real.pi) / T ^ ((1 : ℝ) / 5)) * M_W * Real.sqrt (L ^ 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv hMW) (Real.sqrt_nonneg _)
      _ = (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) / T ^ ((1 : ℝ) / 5) := by ring
  have h1pos : 0 ≤ 1 / T ^ ((1 : ℝ) / 5) := by positivity
  linarith only [hp1, hp2, h1pos,
    show (C_low + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) + 1) / T ^ ((1 : ℝ) / 5) =
      C_low / T ^ ((1 : ℝ) / 5) +
      (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) / T ^ ((1 : ℝ) / 5) +
      1 / T ^ ((1 : ℝ) / 5) by ring]

private lemma nav_tail_ratio_eq {C_U T S : ℝ} (hT : 0 < T) (hS : 0 < S) :
    (C_U * T) ^ 2 * Real.exp (T / 4) / (Real.exp (T / 2) / S) =
      C_U ^ 2 * S * (T ^ 3 / Real.exp (T / 4)) / T := by
  have h_exp : Real.exp (T / 2) = Real.exp (T / 4) * Real.exp (T / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h_exp]
  field_simp [hT.ne', hS.ne', (Real.exp_pos (T / 4)).ne']

private lemma nav_evan_params {L mu : ℝ} (hL : 0 < L) (hmu : 0 < mu) {m : ℕ} (hm : 1 ≤ m) :
    ∃ T₀ C_dtn_s C_tail_s : ℝ,
      1 ≤ T₀ ∧ 0 < C_dtn_s ∧ 0 < C_tail_s ∧
      ∀ {ω δ : ℝ}, 0 ≤ ω → 0 < δ → δ ≤ 1 / 27 →
        let T := Real.log (Real.log (1 / δ))
        T₀ ≤ T → ω / Real.sqrt mu ≤ T →
        let B_exp := (3 * Real.exp L + 1) / (Real.exp L - 1)
        let a_N := 2 * (2 * (m : ℝ) + 1) * Real.pi + 1
        let K := Nat.floor (T / (4 * Real.log B_exp))
        let M_cut := Nat.floor (T ^ ((1 : ℝ) / 5))
        let N_idx := Nat.floor (Real.exp T / (2 * ((m : ℝ) + 2) * a_N))
        2 ≤ K ∧ 1 ≤ M_cut ∧ 1 ≤ N_idx ∧
        ((M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5)) ∧
        (T ^ ((1 : ℝ) / 5) / 2 ≤ (M_cut : ℝ)) ∧
        (T / (8 * Real.log B_exp) ≤ (K : ℝ)) ∧
        (B_exp ^ K ≤ Real.exp (T / 4)) ∧
        (∀ P Q n_lap : ℕ, P ≤ M_cut → Q ≤ M_cut → n_lap ≤ K →
          16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
            (N_idx : ℝ) ∧
          16 * ((ω / Real.sqrt mu) * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16 ≤
            (N_idx : ℝ) ∧
          (20 * Real.pi / L) * (2 * (m : ℝ) + 1) *
            (navierEvanTargetC m L P Q n_lap + (ω / Real.sqrt mu) * L / Real.pi +
              (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ Real.sqrt (N_idx : ℝ) ∧
          (navierEvanTargetC m L P Q n_lap + (ω / Real.sqrt mu) * L / Real.pi +
              (P : ℝ) + (Q : ℝ) + 1) ^ 2 * B_exp ^ K / Real.sqrt (N_idx : ℝ) ≤
            C_tail_s / T ^ ((3 : ℝ) / 5)) ∧
        (1 + ω) ^ (2 * m + 3) * Real.exp (a_N * (N_idx : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K ≤ C_dtn_s / T ^ ((3 : ℝ) / 5) := by
  obtain ⟨B_exp, hBe_gt1, hBe_eq⟩ :
      ∃ x : ℝ, 1 < x ∧ x = (3 * Real.exp L + 1) / (Real.exp L - 1) := by
    refine ⟨_, ?_, rfl⟩
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    rw [one_lt_div (by linarith only [h1])]; linarith only [h1]
  have hBe_pos : 0 < B_exp := lt_trans zero_lt_one hBe_gt1
  have hlogBe_pos : 0 < Real.log B_exp := Real.log_pos hBe_gt1
  obtain ⟨a_N, haN_pos, haN_eq⟩ :
      ∃ x : ℝ, 0 < x ∧ x = 2 * (2 * (m : ℝ) + 1) * Real.pi + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨α, hα_pos, hα_eq⟩ : ∃ x : ℝ, 0 < x ∧ x = 2 * ((m : ℝ) + 2) * a_N :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_U, hCU_pos, hCU_eq⟩ : ∃ x : ℝ, 0 < x ∧ x = 7 * (L / Real.pi) + 7 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨R_lo, hRlo_pos, hRlo_eq⟩ : ∃ x : ℝ, 0 < x ∧ x = 16 * (6 * (L / Real.pi) + 5) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨R_rate, hRrate_pos, hRrate_eq⟩ :
      ∃ x : ℝ, 0 < x ∧ x = (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * C_U ^ 2 :=
    ⟨_, by positivity, rfl⟩
  let r : ℕ := (2 * m + 3) + 1
  have hrfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  obtain ⟨T₀, hT0_eq⟩ : ∃ x : ℝ, x = max 32 (max (16 * Real.log B_exp)
      (max (4 * α) (max (8 * α * R_lo)
        (max (48 * Real.sqrt (4 * α) * R_rate) (8 * ((m : ℝ) + 2)))))) := ⟨_, rfl⟩
  have hT0_ge32 : 32 ≤ T₀ := by rw [hT0_eq]; exact le_max_left _ _
  have hT0_ge1 : 1 ≤ T₀ := by linarith only [hT0_ge32]
  have hT0_log : 16 * Real.log B_exp ≤ T₀ := by
    rw [hT0_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hT0_4α : 4 * α ≤ T₀ := by
    rw [hT0_eq]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hT0_Rlo : 8 * α * R_lo ≤ T₀ := by
    rw [hT0_eq]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hT0_Rrate : 48 * Real.sqrt (4 * α) * R_rate ≤ T₀ := by
    rw [hT0_eq]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hT0_m : 8 * ((m : ℝ) + 2) ≤ T₀ := by
    rw [hT0_eq]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨C_tail_s, hCtail_pos, hCtail_eq⟩ :
      ∃ x : ℝ, 0 < x ∧ x = C_U ^ 2 * Real.sqrt (4 * α) * (6 * 64) :=
    ⟨_, mul_pos (mul_pos (sq_pos_of_pos hCU_pos) (Real.sqrt_pos.mpr (by positivity)))
      (by norm_num), rfl⟩
  obtain ⟨C_dtn_s, hCdtn_pos, hCdtn_eq⟩ :
      ∃ x : ℝ, 0 < x ∧
        x = (1 + Real.sqrt mu) ^ (2 * m + 3) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r) :=
    ⟨_, mul_pos (by positivity) (mul_pos hrfac_pos (by positivity)), rfl⟩
  refine ⟨T₀, C_dtn_s, C_tail_s, hT0_ge1, hCdtn_pos, hCtail_pos, ?_⟩
  intro ω δ hω_nn hδ_pos hδ_le T hT_ge hks_le B_exp' a_N' K M_cut N_idx
  have hBe_def : B_exp' = B_exp := hBe_eq.symm
  have haN_def : a_N' = a_N := haN_eq.symm
  have hK_def : K = Nat.floor (T / (4 * Real.log B_exp)) := by dsimp only [K]; rw [hBe_def]
  have hN_def : N_idx = Nat.floor (Real.exp T / α) := by
    dsimp only [N_idx]; rw [haN_def, ← hα_eq]
  let ks : ℝ := ω / Real.sqrt mu
  have hsmu_pos : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  have hT_ge32 : 32 ≤ T := le_trans hT0_ge32 hT_ge
  have hT_pos : 0 < T := by linarith only [hT_ge32]
  have hT_ge1 : 1 ≤ T := by linarith only [hT_ge32]
  have hS_pos : 0 < Real.log (1 / δ) := lt_trans (by norm_num) (nav_log_gt_three hδ_pos hδ_le)
  have hexpT : Real.exp T = Real.log (1 / δ) := Real.exp_log hS_pos
  have hK_arg : 4 ≤ T / (4 * Real.log B_exp) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hlogBe_pos)]
    linarith only [hT0_log, hT_ge]
  have hK2 : 2 ≤ K := by rw [hK_def]; have : 4 ≤ _ := Nat.le_floor hK_arg; omega
  have hK_le : (K : ℝ) ≤ T / (4 * Real.log B_exp) := by
    rw [hK_def]; exact Nat.floor_le (by positivity)
  have hK_ge : T / (8 * Real.log B_exp) ≤ (K : ℝ) := by
    rw [hK_def]
    have hfl := Nat.sub_one_lt_floor (T / (4 * Real.log B_exp))
    have hdiv : T / (8 * Real.log B_exp) = (T / (4 * Real.log B_exp)) / 2 := by ring
    have h1 : (1 : ℝ) ≤ T / (8 * Real.log B_exp) := by linarith only [hK_arg, hdiv]
    have hsp : T / (4 * Real.log B_exp) - 1 = T / (8 * Real.log B_exp) +
        (T / (8 * Real.log B_exp) - 1) := by ring
    linarith only [hfl, h1, hsp]
  have hBeK : B_exp ^ K ≤ Real.exp (T / 4) := by
    have h1 : B_exp ^ K = Real.exp ((K : ℝ) * Real.log B_exp) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hBe_pos, mul_comm]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hlogBe_pos)).mp hK_le
    linarith only [h2]
  have hT15_ge2 : (2 : ℝ) ≤ T ^ ((1 : ℝ) / 5) := by
    have h1 : (2 : ℝ) ^ (5 : ℕ) ≤ T := by norm_num; linarith only [hT_ge32]
    have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤ T ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have hM1 : 1 ≤ M_cut := by have : 2 ≤ M_cut := Nat.le_floor hT15_ge2; omega
  have hM_le : (M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hM_ge : T ^ ((1 : ℝ) / 5) / 2 ≤ (M_cut : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (T ^ ((1 : ℝ) / 5))
    linarith only [hfl, hT15_ge2]
  have hM_le_T : (M_cut : ℝ) ≤ T := by
    have h1 : T ^ ((1 : ℝ) / 5) ≤ T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hM_le.trans h1
  have hK_le_T : (K : ℝ) ≤ T := by
    have hBe3 : (3 : ℝ) ≤ B_exp := by
      have h1 : (1 : ℝ) < Real.exp L := Real.one_lt_exp_iff.mpr hL
      rw [hBe_eq, le_div_iff₀ (by linarith only [h1])]; linarith only [h1]
    have hlog3 : (1 : ℝ) ≤ Real.log B_exp := by
      have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have := Real.log_le_log (Real.exp_pos 1) (he1.trans hBe3)
      rwa [Real.log_exp] at this
    calc (K : ℝ) ≤ T / (4 * Real.log B_exp) := hK_le
      _ ≤ T / 4 := div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith only [hlog3])
      _ ≤ T := by linarith only [hT_pos]
  have hexpT_ge_sq : T ^ 2 / 2 ≤ Real.exp T := by
    have h := nav_pow_le_factorial_mul_exp 2 hT_pos.le
    norm_num [Nat.factorial] at h; linarith only [h]
  have hexpT_ge_4α : 4 * α ≤ Real.exp T := by
    have hT_4α : 4 * α ≤ T := hT0_4α.trans hT_ge
    nlinarith only [hexpT_ge_sq, hT_ge32, hT_4α]
  have hN_ge : Real.exp T / (4 * α) ≤ (N_idx : ℝ) := by
    rw [hN_def]
    have hfl := Nat.sub_one_lt_floor (Real.exp T / α)
    have h1 : (1 : ℝ) ≤ Real.exp T / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hexpT_ge_4α, hα_pos]
    have h2 : Real.exp T / α - 1 = Real.exp T / (2 * α) + (Real.exp T / (2 * α) - 1) := by ring
    have h3 : Real.exp T / (4 * α) ≤ Real.exp T / (2 * α) :=
      div_le_div_of_nonneg_left (Real.exp_pos T).le (by positivity) (by linarith only [hα_pos])
    linarith only [hfl, h1, h2, h3]
  have hN1 : 1 ≤ N_idx := by
    have h1 : (1 : ℝ) ≤ Real.exp T / (4 * α) :=
      (one_le_div (by positivity)).mpr hexpT_ge_4α
    exact_mod_cast h1.trans hN_ge
  have hN_le : (N_idx : ℝ) ≤ Real.exp T / α := by
    rw [hN_def]; exact Nat.floor_le (by positivity)
  have hrtN_ge : Real.exp (T / 2) / Real.sqrt (4 * α) ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hN_ge
    rw [Real.sqrt_div (Real.exp_pos T).le] at h1
    have hrt_exp : Real.sqrt (Real.exp T) = Real.exp (T / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (T / 2)).le, sq, ← Real.exp_add, add_halves]
    rwa [hrt_exp] at h1
  have hT35_le : T ^ ((3 : ℝ) / 5) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : ((3 : ℝ) / 5) ≤ 1)
    rwa [Real.rpow_one] at this
  have hK_ge' : T / (8 * Real.log B_exp') ≤ (K : ℝ) := by rwa [hBe_def]
  have hBeK' : B_exp' ^ K ≤ Real.exp (T / 4) := by rwa [hBe_def]
  refine ⟨hK2, hM1, hN1, hM_le, hM_ge, hK_ge', hBeK', ?_, ?_⟩
  · intro P Q n_lap hP hQ hnlap
    have hPT : (P : ℝ) ≤ T := (by exact_mod_cast hP : (P : ℝ) ≤ (M_cut : ℝ)).trans hM_le_T
    have hQT : (Q : ℝ) ≤ T := (by exact_mod_cast hQ : (Q : ℝ) ≤ (M_cut : ℝ)).trans hM_le_T
    have hnlT : (n_lap : ℝ) ≤ T := (by exact_mod_cast hnlap : (n_lap : ℝ) ≤ (K : ℝ)).trans hK_le_T
    have hT_Rlo : 8 * α * R_lo ≤ T := hT0_Rlo.trans hT_ge
    have hRloT_le_N : R_lo * T ≤ (N_idx : ℝ) := by
      have h1 : R_lo * T ≤ T ^ 2 / (8 * α) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hT_Rlo, hT_pos, hRlo_pos]
      have h2 : T ^ 2 / (8 * α) ≤ Real.exp T / (4 * α) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hexpT_ge_sq, hα_pos]
      exact (h1.trans h2).trans hN_ge
    have h1_lo : 16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
        (N_idx : ℝ) := by
      have hb : 16 * (3 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
          R_lo * T := by
        have hLp : 0 < L / Real.pi := by positivity
        rw [hRlo_eq]; nlinarith only [hLp, hT_ge1, hPT, hQT, hnlT]
      exact hb.trans hRloT_le_N
    have h2_k : 16 * (ks * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16 ≤ (N_idx : ℝ) := by
      have hb : 16 * (ks * L / Real.pi) + 16 * ((P : ℝ) + (Q : ℝ)) + 16 ≤ R_lo * T := by
        have hLp : 0 < L / Real.pi := by positivity
        have hksLp : ks * L / Real.pi = ks * (L / Real.pi) := by ring
        rw [hksLp, hRlo_eq]; nlinarith only [hLp, hT_ge1, hks_le, hPT, hQT]
      exact hb.trans hRloT_le_N
    have hct_le := navierEvanTargetC_le hm hL P Q n_lap
    have hU_le : navierEvanTargetC m L P Q n_lap + ks * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 ≤
        C_U * T := by
      have hLp : 0 < L / Real.pi := by positivity
      have hksLp : ks * L / Real.pi = ks * (L / Real.pi) := by ring
      rw [hksLp, hCU_eq]
      nlinarith only [hct_le, hLp, hT_ge1, hPT, hQT, hnlT, hks_le]
    have hU_nn : 0 ≤ navierEvanTargetC m L P Q n_lap + ks * L / Real.pi +
        (P : ℝ) + (Q : ℝ) + 1 := by
      have hct_pos := navierEvanTargetC_pos hm hL P Q n_lap
      have hks_nn : 0 ≤ ks * L / Real.pi := by dsimp only [ks]; positivity
      linarith only [hct_pos, hks_nn, Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) Q]
    have hU2_le : (navierEvanTargetC m L P Q n_lap + ks * L / Real.pi +
        (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ (C_U * T) ^ 2 := pow_le_pow_left₀ hU_nn hU_le 2
    have h3_rate : (20 * Real.pi / L) * (2 * (m : ℝ) + 1) *
        (navierEvanTargetC m L P Q n_lap + ks * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
        Real.sqrt (N_idx : ℝ) := by
      have hT_Rrate : 48 * Real.sqrt (4 * α) * R_rate ≤ T := hT0_Rrate.trans hT_ge
      have hexp3 : (T / 2) ^ 3 / 6 ≤ Real.exp (T / 2) := by
        have h := nav_pow_le_factorial_mul_exp 3 (by positivity : 0 ≤ T / 2)
        norm_num [Nat.factorial] at h; linarith only [h, hRrate_pos]
      have h1 : R_rate * T ^ 2 ≤ Real.exp (T / 2) / Real.sqrt (4 * α) := by
        rw [le_div_iff₀ (by positivity)]
        have h48 : (T / 2) ^ 3 / 6 = T ^ 3 / 48 := by ring
        have hmul := mul_le_mul_of_nonneg_right hT_Rrate (sq_nonneg T)
        linarith only [hexp3, h48, hmul, show R_rate * T ^ 2 * Real.sqrt (4 * α) =
          (48 * Real.sqrt (4 * α) * R_rate) * T ^ 2 / 48 by ring, show T * T ^ 2 = T ^ 3 by ring]
      calc (20 * Real.pi / L) * (2 * (m : ℝ) + 1) *
            (navierEvanTargetC m L P Q n_lap + ks * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2
          ≤ (20 * Real.pi / L) * (2 * (m : ℝ) + 1) * (C_U * T) ^ 2 :=
            mul_le_mul_of_nonneg_left hU2_le (by positivity)
        _ = R_rate * T ^ 2 := by rw [hRrate_eq]; ring
        _ ≤ Real.exp (T / 2) / Real.sqrt (4 * α) := h1
        _ ≤ Real.sqrt (N_idx : ℝ) := hrtN_ge
    have h4_tail : (navierEvanTargetC m L P Q n_lap + ks * L / Real.pi +
        (P : ℝ) + (Q : ℝ) + 1) ^ 2 * B_exp' ^ K / Real.sqrt (N_idx : ℝ) ≤
        C_tail_s / T ^ ((3 : ℝ) / 5) := by
      rw [hBe_def]
      have hT3_div_exp : T ^ 3 / Real.exp (T / 4) ≤ 6 * 64 := by
        have h := nav_pow_div_exp_le 3 (a := 1 / 4) (by norm_num) hT_pos.le
        rw [show (1 / 4 : ℝ) * T = T / 4 by ring] at h
        norm_num [Nat.factorial] at h ⊢; exact h
      have hS4_pos : 0 < Real.sqrt (4 * α) := Real.sqrt_pos.mpr (by positivity)
      calc (navierEvanTargetC m L P Q n_lap + ks * L / Real.pi +
              (P : ℝ) + (Q : ℝ) + 1) ^ 2 * B_exp ^ K / Real.sqrt (N_idx : ℝ)
          ≤ (C_U * T) ^ 2 * Real.exp (T / 4) / (Real.exp (T / 2) / Real.sqrt (4 * α)) :=
            div_le_div₀ (mul_nonneg (sq_nonneg (C_U * T)) (Real.exp_pos _).le)
              (mul_le_mul hU2_le hBeK (by positivity) (sq_nonneg (C_U * T)))
              (div_pos (Real.exp_pos _) hS4_pos) hrtN_ge
        _ = C_U ^ 2 * Real.sqrt (4 * α) * (T ^ 3 / Real.exp (T / 4)) / T :=
            nav_tail_ratio_eq hT_pos hS4_pos
        _ ≤ C_U ^ 2 * Real.sqrt (4 * α) * (6 * 64) / T :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT3_div_exp (mul_nonneg (sq_nonneg C_U) hS4_pos.le))
              hT_pos.le
        _ = C_tail_s / T := by rw [hCtail_eq]
        _ ≤ C_tail_s / T ^ ((3 : ℝ) / 5) :=
            div_le_div_of_nonneg_left hCtail_pos.le (Real.rpow_pos_of_pos hT_pos _) hT35_le
    exact ⟨h1_lo, h2_k, h3_rate, h4_tail⟩
  · rw [haN_def, hBe_def]
    have hδ_eq : δ ^ (1 / ((m : ℝ) + 2)) = Real.exp (-Real.exp T / ((m : ℝ) + 2)) := by
      rw [Real.rpow_def_of_pos hδ_pos]
      congr 1
      have hlogδ : Real.log δ = -Real.exp T := by
        rw [hexpT, Real.log_div one_ne_zero hδ_pos.ne', Real.log_one, zero_sub, neg_neg]
      rw [hlogδ]; ring
    have haN_N : a_N * (N_idx : ℝ) ≤ Real.exp T / (2 * ((m : ℝ) + 2)) := by
      calc a_N * (N_idx : ℝ) ≤ a_N * (Real.exp T / α) :=
            mul_le_mul_of_nonneg_left hN_le haN_pos.le
        _ = Real.exp T / (2 * ((m : ℝ) + 2)) := by rw [hα_eq]; field_simp [haN_pos.ne']
    have hω_le : ω ≤ Real.sqrt mu * T := by
      have h1 := (div_le_iff₀ hsmu_pos).mp hks_le
      linarith only [h1, mul_comm T (Real.sqrt mu)]
    have h1ω_le : (1 + ω) ^ (2 * m + 3) ≤ ((1 + Real.sqrt mu) * T) ^ (2 * m + 3) :=
      pow_le_pow_left₀ (by linarith only [hω_nn]) (by linarith only [hω_le, hT_ge1]) _
    have hcomb_exp : Real.exp (a_N * (N_idx : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K ≤
        Real.exp (-Real.exp T / (2 * ((m : ℝ) + 2)) + T / 4) := by
      rw [hδ_eq]
      calc Real.exp (a_N * (N_idx : ℝ)) * Real.exp (-Real.exp T / ((m : ℝ) + 2)) * B_exp ^ K
          ≤ Real.exp (Real.exp T / (2 * ((m : ℝ) + 2))) *
              Real.exp (-Real.exp T / ((m : ℝ) + 2)) * Real.exp (T / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr haN_N) (Real.exp_pos _).le)
              hBeK (by positivity) (by positivity)
        _ = Real.exp (Real.exp T / (2 * ((m : ℝ) + 2)) +
              (-Real.exp T / ((m : ℝ) + 2)) + T / 4) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp (-Real.exp T / (2 * ((m : ℝ) + 2)) + T / 4) := by
            have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
            congr 1; field_simp [hm2_ne]; ring
    have hexp_ge_T : T / 4 ≤ Real.exp T / (4 * ((m : ℝ) + 2)) := by
      have hT_m : 8 * ((m : ℝ) + 2) ≤ T := hT0_m.trans hT_ge
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hexpT_ge_sq, hT_m, hT_pos]
    have hdecay : Real.exp (-Real.exp T / (2 * ((m : ℝ) + 2)) + T / 4) ≤
        Real.exp (-T / (4 * ((m : ℝ) + 2))) := by
      apply Real.exp_le_exp.mpr
      have hT_le_exp : T ≤ Real.exp T := by linarith only [Real.add_one_le_exp T]
      have h2 : T / (4 * ((m : ℝ) + 2)) ≤ Real.exp T / (4 * ((m : ℝ) + 2)) :=
        div_le_div_of_nonneg_right hT_le_exp (by positivity)
      have hsplit2 : -Real.exp T / (2 * ((m : ℝ) + 2)) =
          -(Real.exp T / (4 * ((m : ℝ) + 2))) - Real.exp T / (4 * ((m : ℝ) + 2)) := by
        have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm2_ne]; ring
      have hneg_t : -T / (4 * ((m : ℝ) + 2)) = -(T / (4 * ((m : ℝ) + 2))) := neg_div _ _
      rw [hsplit2, hneg_t]
      linarith only [hexp_ge_T, h2]
    have hpow_exp : T ^ r / Real.exp (T / (4 * ((m : ℝ) + 2))) ≤
        (r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r := by
      have h := nav_pow_div_exp_le r (a := 1 / (4 * ((m : ℝ) + 2))) (by positivity) hT_pos.le
      rw [show (1 / (4 * ((m : ℝ) + 2))) * T = T / (4 * ((m : ℝ) + 2)) by ring,
        one_div_pow, one_div, div_inv_eq_mul] at h
      exact h
    have hmul_eq : ((1 + Real.sqrt mu) * T) ^ (2 * m + 3) *
        Real.exp (-T / (4 * ((m : ℝ) + 2))) =
        (1 + Real.sqrt mu) ^ (2 * m + 3) *
          (T ^ r / Real.exp (T / (4 * ((m : ℝ) + 2)))) / T := by
      rw [mul_pow, show -T / (4 * ((m : ℝ) + 2)) = -(T / (4 * ((m : ℝ) + 2))) by ring,
        Real.exp_neg, show T ^ r = T ^ (2 * m + 3) * T by dsimp only [r]; rw [pow_succ]]
      field_simp [hT_pos.ne', (Real.exp_pos _).ne']
    calc (1 + ω) ^ (2 * m + 3) * Real.exp (a_N * (N_idx : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K
        = (1 + ω) ^ (2 * m + 3) *
            (Real.exp (a_N * (N_idx : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K) := by ring
      _ ≤ ((1 + Real.sqrt mu) * T) ^ (2 * m + 3) * Real.exp (-T / (4 * ((m : ℝ) + 2))) :=
          mul_le_mul h1ω_le (hcomb_exp.trans hdecay) (by positivity) (by positivity)
      _ = (1 + Real.sqrt mu) ^ (2 * m + 3) *
            (T ^ r / Real.exp (T / (4 * ((m : ℝ) + 2)))) / T := hmul_eq
      _ ≤ (1 + Real.sqrt mu) ^ (2 * m + 3) *
            ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r) / T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) hT_pos.le
      _ = C_dtn_s / T := by rw [hCdtn_eq]
      _ ≤ C_dtn_s / T ^ ((3 : ℝ) / 5) :=
          div_le_div_of_nonneg_left hCdtn_pos.le (Real.rpow_pos_of_pos hT_pos _) hT35_le

/-- Core evanescent stability estimate in the regime `T = log(log(1/δ)) ≥ T₀` and
`ω / √μ ≤ T`, valid for EVERY nonlinear order `m ∈ Finset.Icc 1 N`. -/
private lemma navier_disjoint_evanescent_core_3D
    {L lam mu M_q M_dq : ℝ} (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu)
    (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ T₀ C_core : ℝ, 1 ≤ T₀ ∧ 0 < C_core ∧
      ∀ {ω δ : ℝ} (hg : IsNavierLameSpectralGap L lam mu ω)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 27),
        let T := Real.log (Real.log (1 / δ))
        T₀ ≤ T → ω / Real.sqrt mu ≤ T →
        ∀ {q p : ℕ → R3 → ℝ}
          (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
          (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
          (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
          (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
          (_hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
          (_hqp_cd1 : ContDiff ℝ 1 (fun x => q m x - p m x))
          (_hdqp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
            |dirDerivR b3 j (fun y => q m y - p m y) x| ≤ M_dq)
          (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
            (hg_c : Continuous g)
            (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
            (_hg_top : NavierDataOffTopFace L lam mu g)
            (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
            (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
            (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
            (_hw'_bot : NavierDataOffBotFace L lam mu w'),
            |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
                hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
              weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
                hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
              δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (q m x - p m x) * φ x| ≤
            (C_core / T ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  obtain ⟨c_R, hcR_pos, hcR⟩ := exists_navierPolyRadius_poly_lower hL hmu hl2m hMq N
  obtain ⟨C_G, hCG_pos, hCG⟩ := exists_navierGreenBoundConst_poly hL hmu hl2m
  obtain ⟨T₀, C_dtn_s, C_tail_s, hT0_ge1, hCdtn_pos, hCtail_pos, hparams⟩ :=
    nav_evan_params hL hmu hm1
  let B_exp : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  have hBe_gt1 : 1 < B_exp := by
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    dsimp only [B_exp]; rw [one_lt_div (by linarith only [h1])]; linarith only [h1]
  have hBe_pos : 0 < B_exp := lt_trans zero_lt_one hBe_gt1
  have hlogBe_pos : 0 < Real.log B_exp := Real.log_pos hBe_gt1
  let M_W : ℝ := 2 * M_q
  have hMW_nn : 0 ≤ M_W := by dsimp only [M_W]; positivity
  have hlin_pos := navierEvanLinConst_pos hL hMq hcR_pos hCG_pos N m
  obtain ⟨C_dtn_pre, hCdtn_pre_nn, hCdtn_pre_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = (32 * (16 : ℝ) ^ (2 * m + 1)) * navierEvanLinConst L M_q c_R C_G N m :=
    ⟨_, mul_nonneg (by positivity) hlin_pos.le, rfl⟩
  obtain ⟨C_tail_pre, hCtail_pre_nn, hCtail_pre_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = (8 * (4 : ℝ) ^ (2 * m + 1)) * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 *
        (25 * Real.pi + 3 / Real.pi) * (2 * M_W + L * M_dq) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_mom_pre, hCmom_nn, hCmom_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) *
        (C_dtn_pre * C_dtn_s + C_tail_pre * C_tail_s) :=
    ⟨_, mul_nonneg (by positivity) (add_nonneg (mul_nonneg hCdtn_pre_nn hCdtn_pos.le)
      (mul_nonneg hCtail_pre_nn hCtail_pos.le)), rfl⟩
  obtain ⟨C_lap, hClap_nn, hClap_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = M_W * Real.sqrt (2 / L) *
        (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
        (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * (8 * Real.log B_exp) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_low, hClow_nn, hClow_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = C_lap + C_mom_pre :=
    ⟨_, add_nonneg hClap_nn hCmom_nn, rfl⟩
  obtain ⟨C_core, hCcore_pos, hCcore_eq⟩ :
      ∃ x : ℝ, 0 < x ∧ x = C_low + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) + 1 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨T₀, C_core, hT0_ge1, hCcore_pos, ?_⟩
  intro ω δ hg hδ_pos hδ_le T hT_ge hks_le q p hq_c hq_b hp_c hp_b hmatch hqp_cd1 hdqp_b
    hdata φ hφ hφ_bdry
  have hω_nn : 0 ≤ ω := hg.1.le
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hT_ge1 : 1 ≤ T := hT0_ge1.trans hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  let a_N : ℝ := 2 * (2 * (m : ℝ) + 1) * Real.pi + 1
  let K_lap : ℕ := Nat.floor (T / (4 * Real.log B_exp))
  let M_cut : ℕ := Nat.floor (T ^ ((1 : ℝ) / 5))
  let N_idx : ℕ := Nat.floor (Real.exp T / (2 * ((m : ℝ) + 2) * a_N))
  obtain ⟨hK2, hM1, hN1, hM_le, hM_ge, hK_ge, _, hmode_all, hdtn_exp⟩ :=
    hparams hω_nn hδ_pos hδ_le hT_ge hks_le
  let W : R3 → ℝ := fun x => q m x - p m x
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W := fun x hx => by
    dsimp only [W, M_W]
    have h1 := abs_sub (q m x) (p m x)
    linarith only [h1, hq_b m hm x hx, hp_b m hm x hx]
  let E_dtn : ℝ := navierEvanLinConst L M_q c_R C_G N m * (1 + ω) ^ (2 * m + 3) *
    Real.exp (a_N * (N_idx : ℝ)) * δ ^ (1 / ((m : ℝ) + 2))
  have hEdtn_nn : 0 ≤ E_dtn := by dsimp only [E_dtn]; positivity
  obtain ⟨η, hη_nn, hη_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = (32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn +
        C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K_lap)) :=
    ⟨_, by positivity, rfl⟩
  have hη_BeK : η * B_exp ^ K_lap ≤ (C_dtn_pre * C_dtn_s + C_tail_pre * C_tail_s) /
      T ^ ((3 : ℝ) / 5) := by
    have hBeK_pos : 0 < B_exp ^ K_lap := pow_pos hBe_pos _
    have h1 : ((32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn) * B_exp ^ K_lap ≤
        C_dtn_pre * (C_dtn_s / T ^ ((3 : ℝ) / 5)) := by
      have heq : ((32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn) * B_exp ^ K_lap =
          C_dtn_pre * ((1 + ω) ^ (2 * m + 3) * Real.exp (a_N * (N_idx : ℝ)) *
            δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_lap) := by
        rw [hCdtn_pre_eq]; dsimp only [E_dtn]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdtn_exp hCdtn_pre_nn
    have h2 : (C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K_lap))) * B_exp ^ K_lap =
        (C_tail_pre * C_tail_s) / T ^ ((3 : ℝ) / 5) := by
      field_simp [hBeK_pos.ne', (Real.rpow_pos_of_pos hT_pos _).ne']
    rw [hη_eq, add_mul, h2]
    linarith only [h1,
      show C_dtn_pre * (C_dtn_s / T ^ ((3 : ℝ) / 5)) +
          (C_tail_pre * C_tail_s) / T ^ ((3 : ℝ) / 5) =
        (C_dtn_pre * C_dtn_s + C_tail_pre * C_tail_s) / T ^ ((3 : ℝ) / 5) by ring]
  have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_cut) →
      |mixBasisCoeff L ![false, true, true] W n| ≤ C_low / T ^ ((3 : ℝ) / 5) := by
    intro n hn
    have hP_le : n 1 ≤ M_cut := (hn 1).le
    have hQ_le : n 2 ≤ M_cut := (hn 2).le
    have hmom : ∀ n_lap : ℕ, n_lap ≤ K_lap →
        |evanRawMom L W true true (n 1) (n 2) n_lap| ≤
          η * Real.exp (((n_lap : ℝ) + 2) * L) := by
      intro n_lap hnl
      obtain ⟨hN_lo, hN_k, hN_rate, hU_tail⟩ := hmode_all (n 1) (n 2) n_lap hP_le hQ_le hnl
      let ks : ℝ := ω / Real.sqrt mu
      have hks_nn : 0 ≤ ks := div_nonneg hω_nn (Real.sqrt_nonneg _)
      obtain ⟨_, _, _, _, _, hev1, hevS, _, _, hγ1_hi, hμs_hi, _, _⟩ :=
        navier_evan_rate_and_mode_bounds hL hks_nn hm1 hN_lo hN_k
      have hI_b := navier_disjoint_twoWave_evan_bound hL hg hMq hcR_pos hCG_pos
        (hcR ω hω_nn) (hCG ω hω_nn) hδ_pos hδ_le1 hm hN1 hev1 hevS hγ1_hi hμs_hi
        hq_c hq_b hp_c hp_b hmatch hdata
      have hraw := navier_evanRawMom_bound_C1 hL hmu hω_nn hMW_nn
        hMdq hEdtn_nn hm1 hN_lo hN_k hN_rate hqp_cd1 hW_b hdqp_b hI_b
      refine hraw.trans ?_
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((n_lap : ℝ) + 2) * L) :=
        Real.one_le_exp (by positivity)
      have ht1 : (32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn ≤
          (32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn * Real.exp (((n_lap : ℝ) + 2) * L) :=
        le_mul_of_one_le_right (by positivity) hexp_ge1
      have hBeK_pos : 0 < B_exp ^ K_lap := pow_pos hBe_pos _
      have hU_div : (navierEvanTargetC m L (n 1) (n 2) n_lap + ks * L / Real.pi +
            (n 1 : ℝ) + (n 2 : ℝ) + 1) ^ 2 / Real.sqrt (N_idx : ℝ) ≤
          C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K_lap) := by
        have h1 := div_le_div_of_nonneg_right hU_tail hBeK_pos.le
        have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN1))
        have hlhs : ((navierEvanTargetC m L (n 1) (n 2) n_lap + ks * L / Real.pi +
              (n 1 : ℝ) + (n 2 : ℝ) + 1) ^ 2 * B_exp ^ K_lap / Real.sqrt (N_idx : ℝ)) /
              B_exp ^ K_lap =
            (navierEvanTargetC m L (n 1) (n 2) n_lap + ks * L / Real.pi +
              (n 1 : ℝ) + (n 2 : ℝ) + 1) ^ 2 / Real.sqrt (N_idx : ℝ) := by
          field_simp [hBeK_pos.ne', hsqN_pos.ne']
        have hrhs : (C_tail_s / T ^ ((3 : ℝ) / 5)) / B_exp ^ K_lap =
            C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K_lap) := div_div _ _ _
        rwa [hlhs, hrhs] at h1
      have ht2 : Real.exp (((n_lap : ℝ) + 2) * L) *
          (C_tail_pre * ((navierEvanTargetC m L (n 1) (n 2) n_lap + ks * L / Real.pi +
            (n 1 : ℝ) + (n 2 : ℝ) + 1) ^ 2 / Real.sqrt (N_idx : ℝ))) ≤
          Real.exp (((n_lap : ℝ) + 2) * L) *
            (C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K_lap))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_div hCtail_pre_nn)
          (Real.exp_pos _).le
      have hrew1 : ((8 * (4 : ℝ) ^ (2 * m + 1)) * (2 * (m : ℝ) + 1) ^ 2 * L ^ 3 *
            (25 * Real.pi + 3 / Real.pi) * (2 * M_W + L * M_dq) *
            (navierEvanTargetC m L (n 1) (n 2) n_lap + ks * L / Real.pi +
              (n 1 : ℝ) + (n 2 : ℝ) + 1) ^ 2 / Real.sqrt (N_idx : ℝ)) =
          C_tail_pre * ((navierEvanTargetC m L (n 1) (n 2) n_lap + ks * L / Real.pi +
            (n 1 : ℝ) + (n 2 : ℝ) + 1) ^ 2 / Real.sqrt (N_idx : ℝ)) := by
        rw [hCtail_pre_eq]; ring
      have hrew2 : η * Real.exp (((n_lap : ℝ) + 2) * L) =
          (32 * (16 : ℝ) ^ (2 * m + 1)) * E_dtn * Real.exp (((n_lap : ℝ) + 2) * L) +
          Real.exp (((n_lap : ℝ) + 2) * L) *
            (C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K_lap))) := by
        rw [hη_eq]; ring
      rw [hrew1]; linarith only [hrew2, ht1, ht2]
    have hmom_pre : (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) * (η * B_exp ^ K_lap) ≤
        C_mom_pre / T ^ ((3 : ℝ) / 5) := by
      refine (mul_le_mul_of_nonneg_left hη_BeK (by positivity)).trans_eq ?_
      rw [hCmom_eq]; ring
    exact nav_evan_low_coeff_bound hL hMW_nn hη_nn
      hT_pos hT_ge1 rfl hlogBe_pos hK2 hK_ge hM_le hClap_eq hmom_pre hClow_eq
      hqp_cd1.continuous hW_b (hn 0) hmom
  have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound (M_W := M_W)
    (E_low := C_low / T ^ ((3 : ℝ) / 5)) hL hMW_nn
    (div_nonneg hClow_nn (Real.rpow_pos_of_pos hT_pos _).le) ![false, true, true]
    hqp_cd1.continuous hW_b M_cut hM1 hlow hφ hφ_bdry
  refine hbox.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [hCcore_eq]
  exact nav_evan_core_box_combine hL hMW_nn
    hClow_nn hT_pos hT_ge1 hM_ge hM_le

/-- **HEADLINE THEOREM 2 (Disjoint-Face All-Order 2-Wave Evanescent Stability):**
For EVERY nonlinear order `m ∈ Finset.Icc 1 N` (`q_j = p_j` on `closedBox3 L` for `1 ≤ j < m`),
EVERY spectral-gap frequency `ω > 0` (`IsNavierLameSpectralGap L lam mu ω`), and EVERY noise
level `0 < δ ≤ 1/27`, disjoint opposite-face (`F_+ × F_-`) weak-`H¹` Navier-slip Cauchy data
bound `q_m - p_m` in `H⁻¹(Q_L)` at the uniform single-stage rate
`O((1 + ω)^{1/5} / (log log(1/δ))^{1/5})`! -/
theorem disjointFace_nonlinear_navier_lame_evanescent_stability_3D
    {L lam mu M_q M_dq : ℝ} (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu)
    (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ω δ : ℝ} (hg : IsNavierLameSpectralGap L lam mu ω)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 27)
        {q p : ℕ → R3 → ℝ}
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
        (_hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
        (_hqp_cd1 : ContDiff ℝ 1 (fun x => q m x - p m x))
        (_hdqp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
          |dirDerivR b3 j (fun y => q m y - p m y) x| ≤ M_dq)
        (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
          (hg_c : Continuous g)
          (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
          (_hg_top : NavierDataOffTopFace L lam mu g)
          (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
          (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
          (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
          (_hw'_bot : NavierDataOffBotFace L lam mu w'),
          |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
            weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
            δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q m x - p m x) * φ x| ≤
          (C * (1 + ω) ^ ((1 : ℝ) / 5) / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) *
            ‖embH1 L hL φ hφ‖ := by
  obtain ⟨T₀, C_core, hT0_ge1, hCcore_pos, hcore⟩ :=
    navier_disjoint_evanescent_core_3D hL hmu hl2m hMq hMdq hm
  set K_fb : ℝ := max (T₀ ^ ((1 : ℝ) / 5)) ((1 / Real.sqrt mu) ^ ((1 : ℝ) / 5))
  set C_triv : ℝ := (2 * M_q) * Real.sqrt (L ^ 3) * K_fb
  set C : ℝ := max C_core C_triv + 1
  refine ⟨C, by positivity, ?_⟩
  intro ω δ hg hδ_pos hδ_le q p hq_c hq_b hp_c hp_b hmatch hqp_cd1 hdqp_b hdata φ hφ hφ_bdry
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_gt1 : 1 < T := nav_log_log_gt_one hδ_pos hδ_le
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have h1ω_ge1 : (1 : ℝ) ≤ (1 + ω) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow (by linarith [hg.1]) (by positivity)
  by_cases hreg : T₀ ≤ T ∧ ω / Real.sqrt mu ≤ T
  · have hb := hcore hg hδ_pos hδ_le hreg.1 hreg.2 hq_c hq_b hp_c hp_b hmatch
      hqp_cd1 hdqp_b hdata hφ hφ_bdry
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hT_pos _).le
    have hC_ge : C_core ≤ C := le_trans (le_max_left _ _) (by linarith [hT0_ge1])
    exact hC_ge.trans (le_mul_of_one_le_right (by positivity) h1ω_ge1)
  · have hW_b : ∀ x ∈ closedBox3 L, |q m x - p m x| ≤ 2 * M_q := fun x hx => by
      have := abs_sub (q m x) (p m x); linarith [hq_b m hm x hx, hp_b m hm x hx]
    have htr := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_q)
      hqp_cd1.continuous hW_b hφ hφ_bdry
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hratio : (1 : ℝ) ≤ K_fb * (1 + ω) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5) := by
      rw [one_le_div (Real.rpow_pos_of_pos hT_pos _)]
      by_cases hT_lt : T < T₀
      · calc T ^ ((1 : ℝ) / 5) ≤ T₀ ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow hT_pos.le hT_lt.le (by positivity)
          _ ≤ K_fb := le_max_left _ _
          _ ≤ K_fb * (1 + ω) ^ ((1 : ℝ) / 5) :=
              le_mul_of_one_le_right (by dsimp only [K_fb]; positivity) h1ω_ge1
      · push Not at hT_lt
        have hks_gt : T < ω / Real.sqrt mu := by
          by_contra hks_le; push Not at hks_le; exact hreg ⟨hT_lt, hks_le⟩
        have hT_le_prod : T ≤ (1 / Real.sqrt mu) * (1 + ω) := by
          have h1 : ω / Real.sqrt mu ≤ (1 / Real.sqrt mu) * (1 + ω) := by
            rw [div_eq_inv_mul, one_div]
            exact mul_le_mul_of_nonneg_left (by linarith [hg.1]) (by positivity)
          exact hks_gt.le.trans h1
        calc T ^ ((1 : ℝ) / 5) ≤ ((1 / Real.sqrt mu) * (1 + ω)) ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow hT_pos.le hT_le_prod (by positivity)
          _ = (1 / Real.sqrt mu) ^ ((1 : ℝ) / 5) * (1 + ω) ^ ((1 : ℝ) / 5) :=
              Real.mul_rpow (by positivity) (by linarith [hg.1])
          _ ≤ K_fb * (1 + ω) ^ ((1 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hC_ge : C_triv ≤ C := le_trans (le_max_right _ _) (by dsimp only [C]; linarith only)
    calc 2 * M_q * Real.sqrt (L ^ 3)
        ≤ 2 * M_q * Real.sqrt (L ^ 3) *
            (K_fb * (1 + ω) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5)) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = C_triv * (1 + ω) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5) := by dsimp only [C_triv]; ring
      _ ≤ C * (1 + ω) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (by positivity)

/-- **HEADLINE THEOREM 3 (Uniform Low-to-High Frequency Hybrid Increasing Stability):**
Combines Headline Theorem 1
(`disjointFace_nonlinear_navier_lame_propagating_increasing_stability_3D`)
for `√μ T < ω` with the `m = 1` 2-wave evanescent core for `ω ≤ √μ T`, delivering uniform
`C₁ (1 + ω)⁵ δ^{2/5} + C₃ / (ω^{1/5} + (log log(1/δ))^{1/5})` stability across ALL spectral-gap
frequencies `ω ≥ √μ π / L` and ALL `0 < δ ≤ 1/27`! -/
theorem disjointFace_nonlinear_navier_lame_hybrid_increasing_stability_3D
    {L lam mu M_q M_dq : ℝ} {N : ℕ}
    (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu)
    (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) (hN1 : 1 ≤ N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {ω δ : ℝ} (hg : IsNavierLameSpectralGap L lam mu ω)
        (_hω_lo : Real.sqrt mu * Real.pi / L ≤ ω)
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1 / 27)
        {q p : ℕ → R3 → ℝ}
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
        (_hqp_cd1 : ContDiff ℝ 1 (fun x => q 1 x - p 1 x))
        (_hdqp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
          |dirDerivR b3 j (fun y => q 1 y - p 1 y) x| ≤ M_dq)
        (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
          (hg_c : Continuous g)
          (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
          (_hg_top : NavierDataOffTopFace L lam mu g)
          (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
          (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
          (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
          (_hw'_bot : NavierDataOffBotFace L lam mu w'),
          |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
            weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
            δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q 1 x - p 1 x) * φ x| ≤
          (C₁ * (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) +
            C₃ / (ω ^ ((1 : ℝ) / 5) + (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5))) *
            ‖embH1 L hL φ hφ‖ := by
  have hm1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  obtain ⟨C₁, C₂, hC1_pos, hC2_pos, hprop⟩ :=
    disjointFace_nonlinear_navier_lame_propagating_increasing_stability_3D
      hL hmu hl2m hMq hMdq hN1
  obtain ⟨T₀, C_core, hT0_ge1, hCcore_pos, hcore⟩ :=
    navier_disjoint_evanescent_core_3D hL hmu hl2m hMq hMdq hm1
  set K_prop : ℝ := 1 + (1 / Real.sqrt mu) ^ ((1 : ℝ) / 5)
  set K_ev : ℝ := 1 + (Real.sqrt mu) ^ ((1 : ℝ) / 5)
  set C_triv : ℝ := (2 * M_q) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5)
  set C₃ : ℝ := max (K_prop * C₂) (max (K_ev * C_core) (K_ev * C_triv)) + 1
  refine ⟨C₁, C₃, hC1_pos, by dsimp only [C₃, K_prop, K_ev, C_triv]; positivity, ?_⟩
  intro ω δ hg hω_lo hδ_pos hδ_le q p hq_c hq_b hp_c hp_b hqp_cd1 hdqp_b hdata φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hω_pos : 0 < ω := hg.1
  have hsmu_pos : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_pos : 0 < T := lt_trans zero_lt_one (nav_log_log_gt_one hδ_pos hδ_le)
  have hden_pos : 0 < ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5) := by positivity
  have h1st_nn : 0 ≤ C₁ * (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) := by positivity
  by_cases hω_ev : ω ≤ Real.sqrt mu * T
  · -- Evanescent regime (`ω ≤ √μ T`, i.e., `ω / √μ ≤ T`):
    have hks_le : ω / Real.sqrt mu ≤ T :=
      (div_le_iff₀ hsmu_pos).mpr (by linarith only [hω_ev, mul_comm T (Real.sqrt mu)])
    have hω15_le : ω ^ ((1 : ℝ) / 5) ≤ (Real.sqrt mu) ^ ((1 : ℝ) / 5) * T ^ ((1 : ℝ) / 5) :=
      (Real.rpow_le_rpow hω_pos.le hω_ev (by positivity)).trans_eq
        (Real.mul_rpow hsmu_pos.le hT_pos.le)
    have hinvT : 1 / T ^ ((1 : ℝ) / 5) ≤ K_ev / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) hden_pos]
      dsimp only [K_ev]; linarith only [hω15_le]
    by_cases hT0 : T₀ ≤ T
    · have hmatch_vac : ∀ j ∈ Finset.Icc 1 (1 - 1), ∀ x ∈ closedBox3 L, q j x = p j x :=
        fun j hj => by have := Finset.mem_Icc.mp hj; omega
      have hb := hcore hg hδ_pos hδ_le hT0 hks_le hq_c hq_b hp_c hp_b hmatch_vac
        hqp_cd1 hdqp_b hdata hφ hφ_bdry
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hC3_ge : K_ev * C_core ≤ C₃ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith [hT0_ge1])
      have h2 : C_core / T ^ ((1 : ℝ) / 5) ≤
          C₃ / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        calc C_core / T ^ ((1 : ℝ) / 5) = C_core * (1 / T ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C_core * (K_ev / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))) :=
              mul_le_mul_of_nonneg_left hinvT hCcore_pos.le
          _ = (K_ev * C_core) / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C₃ / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) :=
              div_le_div_of_nonneg_right hC3_ge hden_pos.le
      linarith only [h2, h1st_nn]
    · push Not at hT0
      have hW_b : ∀ x ∈ closedBox3 L, |q 1 x - p 1 x| ≤ 2 * M_q := fun x hx => by
        have := abs_sub (q 1 x) (p 1 x); linarith [hq_b 1 hm1 x hx, hp_b 1 hm1 x hx]
      have htr := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_q)
        hqp_cd1.continuous hW_b hφ hφ_bdry
      refine htr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hT15_le_T0 : T ^ ((1 : ℝ) / 5) ≤ T₀ ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow hT_pos.le hT0.le (by positivity)
      have hC3_ge : K_ev * C_triv ≤ C₃ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
      have h2 : 2 * M_q * Real.sqrt (L ^ 3) ≤
          C₃ / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        calc 2 * M_q * Real.sqrt (L ^ 3)
            ≤ 2 * M_q * Real.sqrt (L ^ 3) * (T₀ ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5)) :=
              le_mul_of_one_le_right (by positivity)
                ((one_le_div (Real.rpow_pos_of_pos hT_pos _)).mpr hT15_le_T0)
          _ = C_triv * (1 / T ^ ((1 : ℝ) / 5)) := by dsimp only [C_triv]; ring
          _ ≤ C_triv * (K_ev / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))) :=
              mul_le_mul_of_nonneg_left hinvT (by dsimp only [C_triv]; positivity)
          _ = (K_ev * C_triv) / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C₃ / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) :=
              div_le_div_of_nonneg_right hC3_ge hden_pos.le
      linarith only [h2, h1st_nn]
  · -- Propagating regime (`√μ T < ω`):
    push Not at hω_ev
    have hb := hprop ω δ hg hω_lo hδ_pos hδ_le1 q p hq_c hq_b hp_c hp_b hqp_cd1 hdqp_b
      hdata hφ hφ_bdry
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hT_le_ω : T ≤ (1 / Real.sqrt mu) * ω := by
      rw [one_div_mul_eq_div, le_div_iff₀ hsmu_pos]
      linarith only [hω_ev, mul_comm T (Real.sqrt mu)]
    have hT15_le : T ^ ((1 : ℝ) / 5) ≤ (1 / Real.sqrt mu) ^ ((1 : ℝ) / 5) * ω ^ ((1 : ℝ) / 5) :=
      (Real.rpow_le_rpow hT_pos.le hT_le_ω (by positivity)).trans_eq
        (Real.mul_rpow (by positivity) hω_pos.le)
    have hinvω : 1 / ω ^ ((1 : ℝ) / 5) ≤ K_prop / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hω_pos _) hden_pos]
      dsimp only [K_prop]; linarith only [hT15_le]
    have hC3_ge : K_prop * C₂ ≤ C₃ := le_trans (le_max_left _ _) (by linarith)
    have hterm2 : C₂ / ω ^ ((1 : ℝ) / 5) ≤
        C₃ / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
      calc C₂ / ω ^ ((1 : ℝ) / 5) = C₂ * (1 / ω ^ ((1 : ℝ) / 5)) := by ring
        _ ≤ C₂ * (K_prop / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))) :=
            mul_le_mul_of_nonneg_left hinvω hC2_pos.le
        _ = (K_prop * C₂) / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by ring
        _ ≤ C₃ / (ω ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) :=
            div_le_div_of_nonneg_right hC3_ge hden_pos.le
    linarith only [hterm2]

/-- **HEADLINE THEOREM 4 (Zero-`C¹` Simultaneous All-Order Inductive Uniqueness):**
Assuming ONLY `Continuous` `q_j, p_j` (`j ∈ Finset.Icc 1 N`) — ZERO differentiability or
boundary-jet hypotheses! — equality of the disjoint opposite-face (`F_+ × F_-`) weak-`H¹`
Navier-slip Cauchy maps at ANY single spectral-gap frequency `ω > 0` forces `q_j = p_j`
pointwise on `closedBox3 L` for ALL `j ∈ Finset.Icc 1 N`! -/
theorem disjointFace_nonlinear_navier_lame_simultaneous_uniqueness_3D
    {L lam mu ω M_q : ℝ} {N : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω) (hMq : 0 ≤ M_q)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hdata_eq : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) =
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))) :
    ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, q j x = p j x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x :=
      fun j hj x hx => by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm1 : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
        have hjm : j < m := by omega
        exact ih j hjm (Finset.mem_Icc.mpr ⟨hj1, hjm.le.trans hmN⟩) x hx
    have hW_c : Continuous (fun x => q m x - p m x) := (hq_c m hm).sub (hp_c m hm)
    have hmom_zero : ∀ P Q n_lap : ℕ,
        evanRawMom L (fun x => q m x - p m x) true true P Q n_lap = 0 :=
      fun P Q n_lap =>
        navier_evanRawMom_eq_zero_C0 hL hg.2.1 hg.1.le hm1 hW_c fun N_idx hev1 hevS =>
          navier_disjoint_twoWave_evan_eq_zero hL hg hMq hm hev1 hevS
            hq_c hq_b hp_c hp_b hmatch hdata_eq
    have hzero := nav_eq_zero_on_closedBox3_of_evanRawMom_zero hL hW_c hmom_zero
    exact fun x hx => sub_eq_zero.mp (hzero x hx)

/-- **HEADLINE THEOREM 5 (Concrete Non-Vacuous Poisson-Solid Disjoint-Face Witness):**
For EVERY cube size `L > 0` and EVERY mode index `M : ℕ`, the Poisson solid `λ = μ = 1`
(`c_P = √3`, `c_S = 1`, `ν = 1/4`) at explicit frequency `ω_M = poissonSolidFreq L 1 M`
admits:
1. Simultaneous P/S spectral gap `IsNavierLameSpectralGap L 1 1 ω_M` with `(π/L) √(3M) ≤ ω_M`;
2. Smooth linear Navier–Lamé solutions `(g, w')` with `NavierDataOffTopFace L 1 1 g` (vanishing
   on all 5 non-top faces!) and `NavierDataOffBotFace L 1 1 w'` (vanishing on all 5 non-bottom
   faces!), smallness `‖g‖_{C(Q̄_L)} ≤ navierPolyRadius L 1 1 1 1 ω_M`, realizable weak-`H¹`
   nonlinear displacement `u_q ∈ H1Box3Vec L` (`u_q - embH1Vec g ∈ H1Nav0Box3 L hL`), and
   strictly separated disjoint opposite-face (`F_+ × F_-`) weak-`H¹` Navier-slip Cauchy maps for
   `q₁ = 1` vs `p₁ = 0`! -/
theorem concrete_poisson_solid_disjointFace_nonlinear_navier_lame_witness_3D
    {L : ℝ} (hL : 0 < L) (M : ℕ) :
    let ω : ℝ := poissonSolidFreq L 1 M
    let q : ℕ → R3 → ℝ := fun _ _ => 1
    let p : ℕ → R3 → ℝ := fun _ _ => 0
    ∃ (hg : IsNavierLameSpectralGap L 1 1 ω),
      (Real.pi / L) * Real.sqrt (3 * (M : ℝ)) ≤ ω ∧
      ∃ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
        (hg_c : Continuous g)
        (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω g x = 0)
        (_hg_top : NavierDataOffTopFace L 1 1 g)
        (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L 1 1 1 1 ω)
        (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
        (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω w' x = 0)
        (_hw'_bot : NavierDataOffBotFace L 1 1 w'),
        (let u_q := weakNavierPolySolH1 hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q)
          (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
          g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall
        u_q - embH1Vec L hL g (fun d => (hg2 d).of_le (by norm_num)) ∈ H1Nav0Box3 L hL ∧
        weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q)
          (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
          g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall w'
          (fun d => (hw'2 d).of_le (by norm_num)) ≠
        weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := p)
          (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
          g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall w'
          (fun d => (hw'2 d).of_le (by norm_num))) := by
  intro ω q p
  have hg : IsNavierLameSpectralGap L 1 1 ω :=
    isNavierLameSpectralGap_poissonSolidFreq hL (by norm_num) M
  have hω_ge : (Real.pi / L) * Real.sqrt (3 * (M : ℝ)) ≤ ω := by
    simpa using poissonSolidFreq_ge hL (by norm_num : (0 : ℝ) < 1) M
  refine ⟨hg, hω_ge, ?_⟩
  have hex : ∃ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω g x = 0)
      (_hg_top : NavierDataOffTopFace L 1 1 g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L 1 1 1 1 ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp 1 1 ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L 1 1 w'),
      weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q)
        (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
        g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall w'
        (fun d => (hw'2 d).of_le (by norm_num)) ≠
      weakNavierCauchyMap hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := p)
        (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
        g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall w'
        (fun d => (hw'2 d).of_le (by norm_num)) := by
    by_contra hall
    push Not at hall
    have huniq := disjointFace_nonlinear_navier_lame_simultaneous_uniqueness_3D
      hL hg (by norm_num : (0 : ℝ) ≤ 1) (N := 1) (q := q) (p := p)
      (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num)
      (fun _ _ => continuous_const) (fun _ _ _ _ => by norm_num) hall
    have h0_mem : (0 : R3) ∈ closedBox3 L :=
      boxSetND_subset_closedBox3 L (fun j => by simp [b3]; constructor <;> linarith)
    have h10 : (1 : ℝ) = 0 := huniq 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) 0 h0_mem
    norm_num at h10
  obtain ⟨g, hg2, hg_c, hg_sol, hg_top, hsmall, w', hw'2, hw'_sol, hw'_bot, hsep⟩ := hex
  exact ⟨g, hg2, hg_c, hg_sol, hg_top, hsmall, w', hw'2, hw'_sol, hw'_bot,
    weakNavierPolySolH1_sub_mem_H1Nav0 hL hg (by norm_num) (fun _ _ => continuous_const)
      (fun _ _ _ _ => by norm_num) g (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall,
    hsep⟩

end DisjointFaceNonlinearNavierLameElasticity3D
end MathlibExt.Analysis.Scattering
