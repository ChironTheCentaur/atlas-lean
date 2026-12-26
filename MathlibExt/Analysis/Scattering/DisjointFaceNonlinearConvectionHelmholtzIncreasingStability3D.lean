/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzEvanMoments3D

/-!
# Track I Rung 3 (Capstone): Unweighted Gauge-Free Disjoint Opposite-Face (`F_+ × F_-`)
# 3D Nonlinear Convection-Reaction Helmholtz Evanescent, Hybrid, Uniqueness & Witness

This capstone completes Track I Rung 3 on top of
`DisjointFaceNonlinearConvectionHelmholtzProp3D` (Headline Theorem 1) and
`DisjointFaceNonlinearConvectionHelmholtzEvanMoments3D` (Sections 4–5.5: rotated-pair
evanescent mode construction, Chebyshev–Laplace moment inversion, `3×3` non-vanishing
determinant `3√2 - 2√5 ≠ 0`, and `C¹` / zero-`C¹` convection & reaction moment isolation),
proving Headline Theorems 2A, 2B, 3, 4, and 5 for the 3D polynomial nonlinear
convection-reaction Helmholtz equation on `Q_L = (-L/2, L/2)³`:
$$-\Delta u - k^2 u + \sum_{j=1}^N \Bigl(u^j \langle A_j(x), \nabla u \rangle
  + q_{j+1}(x)\, u^{j+1}\Bigr) = 0 \quad \text{in } Q_L, \qquad u|_{\partial Q_L} = g,$$
from **disjoint opposite single-face (`F_+ × F_-`)** weak-`H¹` Dirichlet-to-Neumann data.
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
open MathlibExt.Analysis.Scattering.NonlinearConvectionHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering
namespace DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D

private abbrev R3 := Rd 3

/-! ### Section 5.6: Parameter Selection, Stage-1 / Stage-2 Cores, and Headline Theorems 2A–5 -/

private lemma dfc_exp_three_lt_27 : Real.exp 3 < 27 := by
  have h1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h3]
  nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]

private lemma dfc_log_gt_three {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    3 < Real.log (1 / δ) := by
  have h27 : (27 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]; linarith
  have hlt : Real.exp 3 < 1 / δ := lt_of_lt_of_le dfc_exp_three_lt_27 h27
  have h := Real.log_lt_log (Real.exp_pos 3) hlt
  rwa [Real.log_exp] at h

private lemma dfc_log_log_gt_one {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    1 < Real.log (Real.log (1 / δ)) := by
  have h1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hlt : Real.exp 1 < Real.log (1 / δ) := lt_trans h1 (dfc_log_gt_three hδ_pos hδ_le)
  have h := Real.log_lt_log (Real.exp_pos 1) hlt
  rwa [Real.log_exp] at h

private lemma dfc_log_log_log_pos {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    0 < Real.log (Real.log (Real.log (1 / δ))) :=
  Real.log_pos (dfc_log_log_gt_one hδ_pos hδ_le)

private lemma dfc_pow_le_factorial_mul_exp (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ r ≤ (r.factorial : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx r
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rwa [div_le_iff₀ hf, mul_comm] at h

private lemma dfc_pow_div_exp_le (r : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ r / Real.exp (a * x) ≤ (r.factorial : ℝ) / a ^ r := by
  have h := dfc_pow_le_factorial_mul_exp r (mul_nonneg ha.le hx)
  rw [mul_pow] at h
  rw [div_le_div_iff₀ (Real.exp_pos _) (pow_pos ha r)]
  linarith [h]

private lemma dfc_trivial_h1_dual_bound {L M_W : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
  have hcs := abs_boxIntegral_mul_le_l2_sup hL hMW hφ.continuous hW hW_b
  have hpt : (∫ x in boxSetND b3 L, W x * φ x) = ∫ x in boxSetND b3 L, φ x * W x :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => mul_comm _ _
  rw [hpt]
  have hL2_le_H1 : Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) ≤ ‖embH1 L hL φ hφ‖ := by
    have hval : ‖h1ValLp L (embH1 L hL φ hφ)‖ =
        Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) := by
      have hsq : ‖h1ValLp L (embH1 L hL φ hφ)‖ ^ 2 = ∫ x in boxSetND b3 L, φ x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [h1ValLp_embH1_coeFn L hL φ hφ] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [← hval]
    have hsq : ‖h1ValLp L (embH1 L hL φ hφ)‖ ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by
      rw [h1_norm_sq_eq L (embH1 L hL φ hφ)]; unfold h1ValNormSq h1GradNormSq
      linarith [sq_nonneg ‖h1GradLp L (embH1 L hL φ hφ)‖]
    nlinarith [norm_nonneg (h1ValLp L (embH1 L hL φ hφ)), norm_nonneg (embH1 L hL φ hφ)]
  calc |∫ x in boxSetND b3 L, φ x * W x|
      ≤ Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) * (M_W * Real.sqrt (L ^ 3)) :=
        hcs.trans_eq (by ring)
    _ ≤ ‖embH1 L hL φ hφ‖ * (M_W * Real.sqrt (L ^ 3)) :=
        mul_le_mul_of_nonneg_right hL2_le_H1 (by positivity)
    _ = M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by ring

private lemma dfc_eq_zero_on_closedBox3_of_evanRawMom_zero
    {L : ℝ} (hL : 0 < L) (c₁ c₂ : Bool) {W : R3 → ℝ} (hW : Continuous W)
    (hmom : ∀ P Q n : ℕ, evanRawMom L W c₁ c₂ P Q n = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hW.continuousOn
  set M_W : ℝ := max M_raw 0
  have hMW : 0 ≤ M_W := le_max_right M_raw 0
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hM_raw x hx : |W x| ≤ M_raw).trans (le_max_left M_raw 0)
  have hcoeff_zero : ∀ n : Fin 3 → ℕ, mixBasisCoeff L ![false, c₁, c₂] W n = 0 := by
    intro n
    have hn_eq : n = ![n 0, n 1, n 2] := by ext i; fin_cases i <;> rfl
    rw [hn_eq]
    by_contra hne
    have hpos : 0 < |mixBasisCoeff L ![false, c₁, c₂] W ![n 0, n 1, n 2]| := abs_pos.mpr hne
    set C_n : ℝ := M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
      (2 + 3 * (Real.pi * ((n 0 : ℝ) + 1) / L) + (Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2)
    set K : ℕ := max 2 (Nat.floor (C_n / |mixBasisCoeff L ![false, c₁, c₂] W ![n 0, n 1, n 2]|) + 1)
    have hK2 : 2 ≤ K := le_max_left _ _
    have hK_gt : C_n / |mixBasisCoeff L ![false, c₁, c₂] W ![n 0, n 1, n 2]| < (K : ℝ) := by
      have hfl := Nat.lt_floor_add_one
        (C_n / |mixBasisCoeff L ![false, c₁, c₂] W ![n 0, n 1, n 2]|)
      have hle : (Nat.floor (C_n / |mixBasisCoeff L ![false, c₁, c₂] W ![n 0, n 1, n 2]|) + 1 : ℝ) ≤
          (K : ℝ) := by exact_mod_cast le_max_right 2 _
      linarith
    have hb := abs_mixBasisCoeff_le_of_evanRawMom (η := 0) hL hMW le_rfl c₁ c₂ hW hW_b hK2
      (m₀ := n 0) (p := n 1) (q := n 2) fun k _ => by
        rw [hmom _ _ k, abs_zero, zero_mul]
    simp only [mul_zero, zero_mul, add_zero] at hb
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hK2
    have hlt : C_n / (K : ℝ) < |mixBasisCoeff L ![false, c₁, c₂] W ![n 0, n 1, n 2]| := by
      rw [div_lt_iff₀ hK_pos]
      have h1 := (div_lt_iff₀ hpos).mp hK_gt
      linarith
    linarith
  exact mixBasis3D_eq_zero_of_all_coeff_zero hL ![false, c₁, c₂] hW hcoeff_zero

private lemma evanRot_DtN_eval_bound
    {L M_A M_q k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N m N_idx P Q n_lap : ℕ} (hm : m ∈ Finset.Icc 1 N)
    (hN_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
      (N_idx : ℝ))
    (hN_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N_idx : ℝ))
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (dir : Fin 3) :
    let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N_idx : ℝ)))
    let A_m := evanRotA dir m N_idx D
    let B_m := evanRotB dir m N_idx D
    let As := evanRotAs dir m N_idx D P
    let Bs := evanRotBs dir m N_idx D Q
    let γs := wgEvanFreq L k (As - 1) (Bs - 1)
    let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A_m i - 1) (B_m i - 1)
    let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
    Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
      ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
          ((A m x 0 - B m x 0) * gradR3 (gs i) x 0 +
            (A m x 1 - B m x 1) * gradR3 (gs i) x 1 +
            (A m x 2 - B m x 2) * gradR3 (gs i) x 2)) +
        (((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x)) * ∏ j : Fin (m + 1), gs j x)| ≤
      dfConvEvanLinConst L M_A M_q N m * (1 + k) ^ (2 * (m + 1)) *
        Real.exp ((4 * Real.pi * ((m : ℝ) + 1) + 1) * (N_idx : ℝ)) *
        δ ^ (1 / ((m : ℝ) + 2)) := by
  intro D A_m B_m As Bs γs gs h
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hk_nn : 0 ≤ k := hk.1.le
  have hN1 : 1 ≤ N_idx := by
    have : (1 : ℝ) ≤ (N_idx : ℝ) := by
      have : (0 : ℝ) ≤ (L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) := by positivity
      linarith
    exact_mod_cast this
  have hrb := evanRot_rate_and_mode_bounds dir hL hk_nn hm1 hN_lo hN_k
  set γ₁ := wgEvanFreq L k (A_m ⟨0, Nat.succ_pos m⟩ - 1) (B_m ⟨0, Nat.succ_pos m⟩ - 1)
  have hraw := dfConvHelm_multilinear_evan_bound hL hk hMA hMq hδ_pos hδ_le1 hm hN1
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
    (n₁ := fun i => A_m i - 1) (n₂ := fun i => B_m i - 1) (m₁ := As - 1) (m₂ := Bs - 1)
    (γ₁ := γ₁) (fun i => (hrb.2.1 i).2.2.2.2.2) (fun i => (hrb.2.1 i).2.2.2.2.1)
    hrb.2.2.2.2.2.2.1 (fun i => (hrb.2.1 i).2.2.2.1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1
  have hinner_eq : ∀ x : R3, ∀ i : Fin (m + 1),
      ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ =
        (A m x 0 - B m x 0) * gradR3 (gs i) x 0 +
        (A m x 1 - B m x 1) * gradR3 (gs i) x 1 +
        (A m x 2 - B m x 2) * gradR3 (gs i) x 2 := fun x i => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, PiLp.sub_apply]
    ring
  have hint_eq : (∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            ((A m x 0 - B m x 0) * gradR3 (gs i) x 0 +
              (A m x 1 - B m x 1) * gradR3 (gs i) x 1 +
              (A m x 2 - B m x 2) * gradR3 (gs i) x 2)) +
          (((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x)) * ∏ j : Fin (m + 1), gs j x)) =
      ∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x) := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner_eq x i]
  rw [hint_eq]
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
  have hnn : 0 ≤ Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
      ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
          ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| := by positivity
  calc Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)|
      ≤ (2 : ℝ) ^ (m + 2) * (Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)|) :=
        le_mul_of_one_le_left hnn h2pow
    _ = (2 : ℝ) ^ (m + 2) * Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
        ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
            ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
          ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| := by ring
    _ ≤ _ := hraw

/-- Parameter-selection helper for Stage-1 evanescent convection stability. -/
private lemma dfc_evan_low_coeff_bound {L M_W η T B_exp c_K C_lap C_mom_pre C_low : ℝ}
    {K M_cut : ℕ} {c₁ c₂ : Bool} {W : R3 → ℝ}
    (hL : 0 < L) (hMW : 0 ≤ M_W) (hη_nn : 0 ≤ η) (hT_pos : 0 < T) (hT_ge1 : 1 ≤ T)
    (hcK : 0 < c_K)
    (hBe_def : B_exp = (3 * Real.exp L + 1) / (Real.exp L - 1))
    (hlogBe_pos : 0 < Real.log B_exp)
    (hK2 : 2 ≤ K) (hK_ge : T / (c_K * Real.log B_exp) ≤ (K : ℝ))
    (hM_le : (M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5))
    (hClap_def : C_lap = M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
      (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * (c_K * Real.log B_exp))
    (hη_BeK : (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) * (η * B_exp ^ K) ≤
      C_mom_pre / T ^ ((3 : ℝ) / 5))
    (hClow_def : C_low = C_lap + C_mom_pre)
    (hW_c : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    {n : Fin 3 → ℕ} (hn0 : n 0 < M_cut)
    (hmom : ∀ n_lap : ℕ, n_lap ≤ K →
      |evanRawMom L W c₁ c₂ (if c₁ then n 1 else n 1 + 1) (if c₂ then n 2 else n 2 + 1) n_lap| ≤
        η * Real.exp (((n_lap : ℝ) + 2) * L)) :
    |mixBasisCoeff L ![false, c₁, c₂] W n| ≤ C_low / T ^ ((3 : ℝ) / 5) := by
  have hn_eq : n = ![n 0, n 1, n 2] := by ext i; fin_cases i <;> rfl
  rw [hn_eq]
  have hmb := abs_mixBasisCoeff_le_of_evanRawMom hL hMW hη_nn c₁ c₂ hW_c hW_b hK2
    (m₀ := n 0) (p := n 1) (q := n 2) hmom
  have hT15_ge1 : (1 : ℝ) ≤ T ^ ((1 : ℝ) / 5) := Real.one_le_rpow hT_ge1 (by positivity)
  have hm0_le : ((n 0 : ℝ) + 1) ≤ T ^ ((1 : ℝ) / 5) :=
    (by exact_mod_cast (hn0 : n 0 + 1 ≤ M_cut) : ((n 0 : ℝ) + 1) ≤ (M_cut : ℝ)).trans hM_le
  have hquad : 2 + 3 * (Real.pi * ((n 0 : ℝ) + 1) / L) + (Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2 ≤
      (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * T ^ ((2 : ℝ) / 5) := by
    have hT25 : T ^ ((2 : ℝ) / 5) = (T ^ ((1 : ℝ) / 5)) ^ 2 := by
      rw [← Real.rpow_natCast (T ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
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
      M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) := by
      positivity
    calc _ ≤ M_W * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
            ((2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * T ^ ((2 : ℝ) / 5)) /
            (T / (c_K * Real.log B_exp)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hquad hfac_nn) (by positivity)
                            hK_ge
      _ = C_lap * (T ^ ((2 : ℝ) / 5) / T) := by
          rw [hClap_def]; field_simp [hT_pos.ne', hlogBe_pos.ne', hcK.ne']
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

private lemma dfc_stage1_params {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∃ T₀ C_dtn_s C_tail_s : ℝ,
      1 ≤ T₀ ∧ 0 < C_dtn_s ∧ 0 < C_tail_s ∧
      ∀ {k δ : ℝ}, 0 ≤ k → 0 < δ → δ ≤ 1 / 27 →
        let T := Real.log (Real.log (1 / δ))
        T₀ ≤ T → k ≤ T →
        let B_exp := (3 * Real.exp L + 1) / (Real.exp L - 1)
        let a_N := 4 * Real.pi * ((m : ℝ) + 1) + 1
        let K := Nat.floor (T / (4 * Real.log B_exp))
        let M_cut := Nat.floor (T ^ ((1 : ℝ) / 5))
        let N_idx := Nat.floor (Real.exp T / (2 * ((m : ℝ) + 2) * a_N))
        2 ≤ K ∧ 1 ≤ M_cut ∧
        ((M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5)) ∧
        (T ^ ((1 : ℝ) / 5) / 2 ≤ (M_cut : ℝ)) ∧
        (T / (8 * Real.log B_exp) ≤ (K : ℝ)) ∧
        (B_exp ^ K ≤ Real.exp (T / 4)) ∧
        (∀ P Q n_lap : ℕ, P ≤ M_cut → Q ≤ M_cut → n_lap ≤ K →
          16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N_idx : ℝ) ∧
          4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N_idx : ℝ) ∧
          (40 * Real.pi) * ((m : ℝ) + 1) *
            (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 ≤ Real.sqrt (N_idx : ℝ) ∧
          (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 * B_exp ^ K / Real.sqrt (N_idx : ℝ) ≤
            C_tail_s / T ^ ((3 : ℝ) / 5)) ∧
        (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_idx : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K ≤ C_dtn_s / T ^ ((3 : ℝ) / 5) := by
  set B_exp : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  set a_N : ℝ := 4 * Real.pi * ((m : ℝ) + 1) + 1
  have hBe_gt1 : 1 < B_exp := by
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    dsimp only [B_exp]; rw [one_lt_div (by linarith only [h1])]; linarith only [h1]
  have hBe_pos : 0 < B_exp := by linarith
  have hlogBe_pos : 0 < Real.log B_exp := Real.log_pos hBe_gt1
  have haN_pos : 0 < a_N := by positivity
  set α : ℝ := 2 * ((m : ℝ) + 2) * a_N
  have hα_pos : 0 < α := by positivity
  set C_U : ℝ := 5 * (L / Real.pi) + 12
  have hCU_pos : 0 < C_U := by positivity
  set R_lo : ℝ := max (16 * (2 * (L / Real.pi) + 5)) (4 * (L / Real.pi) + 12)
  have hRlo_pos : 0 < R_lo := by positivity
  set R_rate : ℝ := (40 * Real.pi) * ((m : ℝ) + 1) * C_U ^ 2
  have hRrate_pos : 0 < R_rate := by positivity
  set r : ℕ := 2 * (m + 1) + 1
  set T₀ : ℝ := max 32 (max (16 * Real.log B_exp)
    (max (4 * α) (max (8 * α * R_lo)
      (max (48 * Real.sqrt (4 * α) * R_rate) (8 * ((m : ℝ) + 2))))))
  have hT0_ge32 : 32 ≤ T₀ := le_max_left _ _
  have hT0_ge1 : 1 ≤ T₀ := by linarith
  set C_tail_s : ℝ := C_U ^ 2 * Real.sqrt (4 * α) * (6 * 64)
  set C_dtn_s : ℝ := (2 : ℝ) ^ (2 * (m + 1)) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r)
  refine ⟨T₀, C_dtn_s, C_tail_s, hT0_ge1, by positivity, by positivity, ?_⟩
  intro k δ hk_nn hδ_pos hδ_le T hT_ge hk_le B_exp' a_N' K M_cut N_idx
  have hT_ge32 : 32 ≤ T := le_trans hT0_ge32 hT_ge
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hS_pos : 0 < Real.log (1 / δ) := lt_trans (by norm_num) (dfc_log_gt_three hδ_pos hδ_le)
  have hexpT : Real.exp T = Real.log (1 / δ) := Real.exp_log hS_pos
  have hK_arg : 4 ≤ T / (4 * Real.log B_exp) := by
    rw [le_div_iff₀ (by positivity)]
    have : 16 * Real.log B_exp ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_ge
    linarith
  have hK2 : 2 ≤ K := by have : 4 ≤ K := Nat.le_floor hK_arg; omega
  have hK_le : (K : ℝ) ≤ T / (4 * Real.log B_exp) := Nat.floor_le (by positivity)
  have hK_ge : T / (8 * Real.log B_exp) ≤ (K : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (T / (4 * Real.log B_exp))
    have hdiv : T / (8 * Real.log B_exp) = (T / (4 * Real.log B_exp)) / 2 := by ring
    have h1 : (1 : ℝ) ≤ T / (8 * Real.log B_exp) := by linarith only [hK_arg, hdiv]
    have : T / (4 * Real.log B_exp) - 1 = T / (8 * Real.log B_exp) +
        (T / (8 * Real.log B_exp) - 1) := by ring
    linarith
  have hBeK : B_exp ^ K ≤ Real.exp (T / 4) := by
    have h1 : B_exp ^ K = Real.exp ((K : ℝ) * Real.log B_exp) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hBe_pos, mul_comm]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log B_exp)).mp hK_le
    linarith
  have hT15_ge2 : (2 : ℝ) ≤ T ^ ((1 : ℝ) / 5) := by
    have h1 : (2 : ℝ) ^ (5 : ℕ) ≤ T := by norm_num; linarith
    have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤ T ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have hM1 : 1 ≤ M_cut := by have : 2 ≤ M_cut := Nat.le_floor hT15_ge2; omega
  have hM_le : (M_cut : ℝ) ≤ T ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hM_ge : T ^ ((1 : ℝ) / 5) / 2 ≤ (M_cut : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (T ^ ((1 : ℝ) / 5))
    linarith
  have hM_le_T : (M_cut : ℝ) ≤ T := by
    have h1 : T ^ ((1 : ℝ) / 5) ≤ T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hM_le.trans h1
  have hK_le_T : (K : ℝ) ≤ T := by
    have hBe3 : (3 : ℝ) ≤ B_exp := by
      have h1 : (1 : ℝ) < Real.exp L := Real.one_lt_exp_iff.mpr hL
      dsimp only [B_exp]; rw [le_div_iff₀ (by linarith only [h1])]; linarith only [h1]
    have hlog3 : (1 : ℝ) ≤ Real.log B_exp := by
      have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have := Real.log_le_log (Real.exp_pos 1) (he1.trans hBe3)
      rwa [Real.log_exp] at this
    calc (K : ℝ) ≤ T / (4 * Real.log B_exp) := hK_le
      _ ≤ T / 4 := div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith)
      _ ≤ T := by linarith
  have hexpT_ge_sq : T ^ 2 / 2 ≤ Real.exp T := by
    have := dfc_pow_le_factorial_mul_exp 2 hT_pos.le
    norm_num [Nat.factorial] at this; linarith
  have hexpT_ge_4α : 4 * α ≤ Real.exp T := by
    have hT_4α : 4 * α ≤ T :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT_ge
    nlinarith [hexpT_ge_sq, hT_ge32]
  have hN_ge : Real.exp T / (4 * α) ≤ (N_idx : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Real.exp T / α)
    have h1 : (1 : ℝ) ≤ Real.exp T / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : Real.exp T / α - 1 = Real.exp T / (2 * α) + (Real.exp T / (2 * α) - 1) := by ring
    have h3 : Real.exp T / (4 * α) ≤ Real.exp T / (2 * α) :=
      div_le_div_of_nonneg_left (Real.exp_pos T).le (by positivity) (by linarith)
    linarith
  have hN_le : (N_idx : ℝ) ≤ Real.exp T / α := Nat.floor_le (by positivity)
  have hrtN_ge : Real.exp (T / 2) / Real.sqrt (4 * α) ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hN_ge
    rw [Real.sqrt_div (Real.exp_pos T).le] at h1
    have hrt_exp : Real.sqrt (Real.exp T) = Real.exp (T / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (T / 2)).le, sq, ← Real.exp_add, add_halves]
    rwa [hrt_exp] at h1
  have hT35_le : T ^ ((3 : ℝ) / 5) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : ((3 : ℝ) / 5) ≤ 1)
    rwa [Real.rpow_one] at this
  refine ⟨hK2, hM1, hM_le, hM_ge, hK_ge, hBeK, ?_, ?_⟩
  · intro P Q n_lap hP hQ hnlap
    have hPT : (P : ℝ) ≤ T := (by exact_mod_cast hP : (P : ℝ) ≤ (M_cut : ℝ)).trans hM_le_T
    have hQT : (Q : ℝ) ≤ T := (by exact_mod_cast hQ : (Q : ℝ) ≤ (M_cut : ℝ)).trans hM_le_T
    have hnlT : (n_lap : ℝ) ≤ T := (by exact_mod_cast hnlap : (n_lap : ℝ) ≤ (K : ℝ)).trans hK_le_T
    have hT_Rlo : 8 * α * R_lo ≤ T := by
      have h1 : 8 * α * R_lo ≤ T₀ :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact h1.trans hT_ge
    have hRloT_le_N : R_lo * T ≤ (N_idx : ℝ) := by
      have h1 : R_lo * T ≤ T ^ 2 / (8 * α) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [hT_pos]
      have h2 : T ^ 2 / (8 * α) ≤ Real.exp T / (4 * α) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hexpT_ge_sq, hα_pos, hT_Rlo, hT_pos]
      exact (h1.trans h2).trans hN_ge
    have h1_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
        (N_idx : ℝ) := by
      have hb : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
          (16 * (2 * (L / Real.pi) + 5)) * T := by
        have hLp : 0 < L / Real.pi := by positivity
        nlinarith only [hLp, hT_ge1, hPT, hQT, hnlT]
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hT_pos.le).trans hRloT_le_N)
    have h2_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N_idx : ℝ) := by
      have hb : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤
          (4 * (L / Real.pi) + 12) * T := by
        have hLp : 0 < L / Real.pi := by positivity
        have hkLp : k * L / Real.pi = k * (L / Real.pi) := by ring
        rw [hkLp]; nlinarith only [hLp, hT_ge1, hk_le, hPT, hQT]
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hT_pos.le).trans hRloT_le_N)
    have hU_le : 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
        k * L / Real.pi + 1 ≤ C_U * T := by
      have hLp : 0 < L / Real.pi := by positivity
      have hkLp : k * L / Real.pi = k * (L / Real.pi) := by ring
      rw [hkLp]; dsimp only [C_U]; nlinarith only [hLp, hT_ge1, hPT, hQT, hnlT, hk_le]
    have hU_nn : 0 ≤ 2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
        k * L / Real.pi + 1 := by positivity
    have hU2_le : (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
        k * L / Real.pi + 1) ^ 2 ≤ (C_U * T) ^ 2 := pow_le_pow_left₀ hU_nn hU_le 2
    have h3_rate : (40 * Real.pi) * ((m : ℝ) + 1) *
        (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
          k * L / Real.pi + 1) ^ 2 ≤ Real.sqrt (N_idx : ℝ) := by
      have hT_Rrate : 48 * Real.sqrt (4 * α) * R_rate ≤ T := by
        have h1 : 48 * Real.sqrt (4 * α) * R_rate ≤ T₀ :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        exact h1.trans hT_ge
      have hexp3 : (T / 2) ^ 3 / 6 ≤ Real.exp (T / 2) := by
        have := dfc_pow_le_factorial_mul_exp 3 (by positivity : 0 ≤ T / 2)
        norm_num [Nat.factorial] at this; linarith
      have h1 : R_rate * T ^ 2 ≤ Real.exp (T / 2) / Real.sqrt (4 * α) := by
        rw [le_div_iff₀ (by positivity)]
        have : (T / 2) ^ 3 / 6 = T ^ 3 / 48 := by ring
        have hmul := mul_le_mul_of_nonneg_right hT_Rrate (sq_nonneg T)
        linarith only [hexp3, this, hmul, show R_rate * T ^ 2 * Real.sqrt (4 * α) =
          (48 * Real.sqrt (4 * α) * R_rate) * T ^ 2 / 48 by ring, show T * T ^ 2 = T ^ 3 by ring]
      calc (40 * Real.pi) * ((m : ℝ) + 1) *
            (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2
          ≤ (40 * Real.pi) * ((m : ℝ) + 1) * (C_U * T) ^ 2 :=
            mul_le_mul_of_nonneg_left hU2_le (by positivity)
        _ = R_rate * T ^ 2 := by dsimp only [R_rate]; ring
        _ ≤ Real.exp (T / 2) / Real.sqrt (4 * α) := h1
        _ ≤ Real.sqrt (N_idx : ℝ) := hrtN_ge
    have h4_tail : (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
        k * L / Real.pi + 1) ^ 2 * B_exp ^ K / Real.sqrt (N_idx : ℝ) ≤
        C_tail_s / T ^ ((3 : ℝ) / 5) := by
      have hT3_div_exp : T ^ 3 / Real.exp (T / 4) ≤ 6 * 64 := by
        have h := dfc_pow_div_exp_le 3 (a := 1 / 4) (by norm_num) hT_pos.le
        rw [show (1 / 4 : ℝ) * T = T / 4 by ring] at h
        norm_num [Nat.factorial] at h ⊢; exact h
      have h_exp_ratio : Real.exp (T / 4) / Real.exp (T / 2) = 1 / Real.exp (T / 4) := by
        rw [div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne', one_mul, ← Real.exp_add]
        congr 1; ring
      calc (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 * B_exp ^ K / Real.sqrt (N_idx : ℝ)
          ≤ (C_U * T) ^ 2 * Real.exp (T / 4) / (Real.exp (T / 2) / Real.sqrt (4 * α)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hU2_le hBeK (by positivity) (by positivity)) (by positivity) hrtN_ge
        _ = C_U ^ 2 * Real.sqrt (4 * α) * T ^ 2 * (Real.exp (T / 4) / Real.exp (T / 2)) := by
            field_simp [(Real.exp_pos _).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 4 * α)).ne']
        _ = C_U ^ 2 * Real.sqrt (4 * α) * (T ^ 3 / Real.exp (T / 4)) / T := by
            rw [h_exp_ratio]; field_simp [(Real.exp_pos _).ne', hT_pos.ne']
        _ ≤ C_U ^ 2 * Real.sqrt (4 * α) * (6 * 64) / T :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT3_div_exp (by positivity)) hT_pos.le
        _ = C_tail_s / T := rfl
        _ ≤ C_tail_s / T ^ ((3 : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT35_le
    exact ⟨h1_lo, h2_k, h3_rate, h4_tail⟩
  · have hδ_eq : δ ^ (1 / ((m : ℝ) + 2)) = Real.exp (-Real.exp T / ((m : ℝ) + 2)) := by
      rw [Real.rpow_def_of_pos hδ_pos]
      congr 1
      have hlogδ : Real.log δ = -Real.exp T := by
        rw [hexpT, Real.log_div one_ne_zero hδ_pos.ne', Real.log_one, zero_sub, neg_neg]
      rw [hlogδ]; ring
    have haN_N : a_N * (N_idx : ℝ) ≤ Real.exp T / (2 * ((m : ℝ) + 2)) := by
      calc a_N * (N_idx : ℝ) ≤ a_N * (Real.exp T / α) := mul_le_mul_of_nonneg_left hN_le haN_pos.le
        _ = Real.exp T / (2 * ((m : ℝ) + 2)) := by dsimp only [α]; field_simp [haN_pos.ne']
    have h1k_le : (1 + k) ^ (2 * (m + 1)) ≤ (2 * T) ^ (2 * (m + 1)) :=
      pow_le_pow_left₀ (by linarith only [hk_nn]) (by linarith only [hk_le, hT_ge1]) _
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
      have hT_m : 8 * ((m : ℝ) + 2) ≤ T := by
        have h1 : 8 * ((m : ℝ) + 2) ≤ T₀ :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        exact h1.trans hT_ge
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
      have h := dfc_pow_div_exp_le r (a := 1 / (4 * ((m : ℝ) + 2))) (by positivity) hT_pos.le
      rw [show (1 / (4 * ((m : ℝ) + 2))) * T = T / (4 * ((m : ℝ) + 2)) by ring,
        one_div_pow, one_div, div_inv_eq_mul] at h
      exact h
    have hmul_eq : (2 * T) ^ (2 * (m + 1)) * Real.exp (-T / (4 * ((m : ℝ) + 2))) =
        (2 : ℝ) ^ (2 * (m + 1)) * (T ^ r / Real.exp (T / (4 * ((m : ℝ) + 2)))) / T := by
      rw [mul_pow, show -T / (4 * ((m : ℝ) + 2)) = -(T / (4 * ((m : ℝ) + 2))) by ring,
        Real.exp_neg, show T ^ r = T ^ (2 * (m + 1)) * T by dsimp only [r]; rw [pow_succ]]
      field_simp [hT_pos.ne', (Real.exp_pos _).ne']
    calc (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_idx : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K
        = (1 + k) ^ (2 * (m + 1)) *
            (Real.exp (a_N * (N_idx : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K) := by ring
      _ ≤ (2 * T) ^ (2 * (m + 1)) * Real.exp (-T / (4 * ((m : ℝ) + 2))) :=
          mul_le_mul h1k_le (hcomb_exp.trans hdecay) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * (m + 1)) * (T ^ r / Real.exp (T / (4 * ((m : ℝ) + 2)))) / T := hmul_eq
      _ ≤ (2 : ℝ) ^ (2 * (m + 1)) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r) / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) hT_pos.le
      _ = C_dtn_s / T := rfl
      _ ≤ C_dtn_s / T ^ ((3 : ℝ) / 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hT35_le

/-- Shared spectral cutoff combination helper for both Stage-1 and Stage-2 evanescent cores. -/
private lemma dfc_evan_core_box_combine {L M_W C_low T : ℝ} {M_cut : ℕ}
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

/-- Stage-1 evanescent core estimate: for `T = log(log(1/δ)) ≥ T₀` and `k ≤ T`, every
component `(A_m - B_m)_d` satisfies an unweighted `O(T^{-1/5})` `H⁻¹(Q_L)` stability bound
(zero `(1 + k)` prefactor in this regime!). -/
private lemma disjointFace_convection_evanescent_core_3D
    {L M_A M_d M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMd : 0 ≤ M_d) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ T₀ C_core : ℝ, 1 ≤ T₀ ∧ 0 < C_core ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27),
        let T := Real.log (Real.log (1 / δ))
        T₀ ≤ T → k ≤ T →
        ∀ {A B : ℕ → R3 → R3}
          (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
          (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
          (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
          (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
          (hAm_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => A m x d))
          (hBm_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => B m x d))
          (hdAm : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => A m y d) x| ≤ M_d)
          (hdBm : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => B m y d) x| ≤ M_d)
          {q p : ℕ → R3 → ℝ}
          (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
          (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
          (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
          (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
          (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
          (_heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
            (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
            (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
            |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
            δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          (d : Fin 3) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (A m x d - B m x d) * φ x| ≤
            (C_core / T ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  obtain ⟨T₀, C_dtn_s, C_tail_s, hT0_ge1, hCdtn_pos, hCtail_pos, hparams⟩ :=
    dfc_stage1_params hL hm1
  set B_exp : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  have hBe_gt1 : 1 < B_exp := by
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    dsimp only [B_exp]; rw [one_lt_div (by linarith only [h1])]; linarith only [h1]
  have hlogBe_pos : 0 < Real.log B_exp := Real.log_pos hBe_gt1
  set M_V : ℝ := 2 * M_A
  have hMV_nn : 0 ≤ M_V := by dsimp only [M_V]; positivity
  set M_dV : ℝ := 2 * M_d
  have hMdV_nn : 0 ≤ M_dV := by dsimp only [M_dV]; positivity
  set M_Q : ℝ := 2 * ((m : ℝ) + 1) * M_q
  have hMQ_nn : 0 ≤ M_Q := by dsimp only [M_Q]; positivity
  set C_lin : ℝ := dfConvEvanLinConst L M_A M_q N m
  have hClin_nn : 0 ≤ C_lin := dfConvEvanLinConst_nonneg hL hMA hMq N m
  set C_dtn_pre : ℝ := 25 * ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi)
  have hCdtnp_nn : 0 ≤ C_dtn_pre := by dsimp only [C_dtn_pre]; positivity
  set C_tail_pre : ℝ := 25 * ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
    (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2)
  have hCtailp_nn : 0 ≤ C_tail_pre := by
    have hsum_nn : 0 ≤ M_V + L * M_dV + L * M_Q := by positivity
    dsimp only [C_tail_pre]; positivity
  set C_lap : ℝ := M_V * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
    (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * (8 * Real.log B_exp)
  have hClap_nn : 0 ≤ C_lap := by dsimp only [C_lap]; positivity
  set C_mom_pre : ℝ := (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) *
    (C_dtn_pre * C_lin * C_dtn_s + C_tail_pre * C_tail_s)
  have hCmomp_nn : 0 ≤ C_mom_pre := by
    have hinner : 0 ≤ C_dtn_pre * C_lin * C_dtn_s + C_tail_pre * C_tail_s := by positivity
    dsimp only [C_mom_pre]; positivity
  set C_low : ℝ := C_lap + C_mom_pre
  have hClow_nn : 0 ≤ C_low := add_nonneg hClap_nn hCmomp_nn
  set C_core : ℝ := C_low + (2 * L / Real.pi) * M_V * Real.sqrt (L ^ 3) + 1
  have hCcore_pos : 0 < C_core := by
    have h1 : 0 ≤ (2 * L / Real.pi) * M_V * Real.sqrt (L ^ 3) := by positivity
    dsimp only [C_core]; linarith only [hClow_nn, h1]
  refine ⟨T₀, C_core, hT0_ge1, hCcore_pos, ?_⟩
  intro k δ hk hδ_pos hδ_le T hT_ge hk_le A B hA_c hA_b hB_c hB_b hAm_cd hBm_cd hdAm hdBm
    q p hq_c hq_b hp_c hp_b heqA heqq hDtN d φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hk_nn : 0 ≤ k := hk.1.le
  have hT_ge1 : 1 ≤ T := le_trans hT0_ge1 hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  set a_N : ℝ := 4 * Real.pi * ((m : ℝ) + 1) + 1
  set K : ℕ := Nat.floor (T / (4 * Real.log B_exp))
  set M_cut : ℕ := Nat.floor (T ^ ((1 : ℝ) / 5))
  set N_idx : ℕ := Nat.floor (Real.exp T / (2 * ((m : ℝ) + 2) * a_N))
  obtain ⟨hK2, hM1, hM_le, hM_ge, hK_ge, _hBeK, hPQ, hDtN_exp⟩ :=
    hparams hk_nn hδ_pos hδ_le hT_ge hk_le
  set V : Fin 3 → R3 → ℝ := fun j x => A m x j - B m x j
  set Q_r : R3 → ℝ := fun x => ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x)
  have hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (V j) := fun j => (hAm_cd j).sub (hBm_cd j)
  have hQ_c : Continuous Q_r := continuous_const.mul ((hq_c m hm).sub (hp_c m hm))
  have hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |V j x| ≤ M_V := fun j x hx => by
    have ha : |A m x j| ≤ M_A :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A m x) j) (hA_b m hm x hx)
    have hb : |B m x j| ≤ M_A :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B m x) j) (hB_b m hm x hx)
    dsimp only [V, M_V]
    exact (abs_sub_le (A m x j) 0 (B m x j)).trans (by simp; linarith only [ha, hb])
  have hdV_b : ∀ j l : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 l (V j) x| ≤ M_dV :=
    fun j l x hx => by
      have hsub : dirDerivR b3 l (V j) x =
          dirDerivR b3 l (fun y => A m y j) x - dirDerivR b3 l (fun y => B m y j) x := by
        unfold dirDerivR
        have hVeq : V j = (fun y => A m y j) - (fun y => B m y j) := rfl
        rw [hVeq, fderiv_sub ((hAm_cd j).differentiable (by norm_num) x)
          ((hBm_cd j).differentiable (by norm_num) x), sub_apply]
      rw [hsub]; dsimp only [M_dV]
      exact (abs_sub_le _ 0 _).trans (by simp; linarith only [hdAm j l x hx, hdBm j l x hx])
  have hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q := fun x hx => by
    dsimp only [Q_r, M_Q]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have hdiff : |q (m + 1) x - p (m + 1) x| ≤ 2 * M_q :=
      (abs_sub_le _ 0 _).trans (by simp; linarith only [hq_b m hm x hx, hp_b m hm x hx])
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
  set c_m : Bool := decide (m % 2 = 0)
  set c₁ : Bool := if d = 1 then !c_m else c_m
  set c₂ : Bool := if d = 2 then !c_m else c_m
  set E_dtn : ℝ := C_lin * (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_idx : ℝ)) *
    δ ^ (1 / ((m : ℝ) + 2))
  have hEdtn_nn : 0 ≤ E_dtn := by positivity
  have hBeK_pos : 0 < B_exp ^ K := pow_pos (by linarith only [hBe_gt1]) K
  set η : ℝ := C_dtn_pre * E_dtn + C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K))
  have hη_nn : 0 ≤ η := by positivity
  have hη_BeK : η * B_exp ^ K ≤
      (C_dtn_pre * C_lin * C_dtn_s + C_tail_pre * C_tail_s) / T ^ ((3 : ℝ) / 5) := by
    have ht1 : C_dtn_pre * E_dtn * B_exp ^ K ≤ C_dtn_pre * C_lin * C_dtn_s / T ^ ((3 : ℝ) / 5) := by
      dsimp only [E_dtn]
      rw [show C_dtn_pre * (C_lin * (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_idx : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2))) * B_exp ^ K =
        (C_dtn_pre * C_lin) * ((1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_idx : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K) by ring]
      exact (mul_le_mul_of_nonneg_left hDtN_exp (by positivity)).trans_eq (by ring)
    have ht2 : C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K)) * B_exp ^ K =
        C_tail_pre * C_tail_s / T ^ ((3 : ℝ) / 5) := by
      field_simp [hBeK_pos.ne', (Real.rpow_pos_of_pos hT_pos _).ne']
    dsimp only [η]
    linarith only [ht1, ht2,
      show (C_dtn_pre * E_dtn + C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K))) *
          B_exp ^ K =
        C_dtn_pre * E_dtn * B_exp ^ K +
        C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K)) * B_exp ^ K by ring,
      show (C_dtn_pre * C_lin * C_dtn_s + C_tail_pre * C_tail_s) / T ^ ((3 : ℝ) / 5) =
        C_dtn_pre * C_lin * C_dtn_s / T ^ ((3 : ℝ) / 5) +
        C_tail_pre * C_tail_s / T ^ ((3 : ℝ) / 5) by ring]
  have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_cut) →
      |mixBasisCoeff L ![false, c₁, c₂] (V d) n| ≤ C_low / T ^ ((3 : ℝ) / 5) := by
    intro n hn
    set P : ℕ := if c₁ then n 1 else n 1 + 1
    set Q : ℕ := if c₂ then n 2 else n 2 + 1
    have hP_le : P ≤ M_cut := by have := hn 1; dsimp only [P]; split_ifs <;> omega
    have hQ_le : Q ≤ M_cut := by have := hn 2; dsimp only [Q]; split_ifs <;> omega
    have hmom : ∀ n_lap : ℕ, n_lap ≤ K →
        |evanRawMom L (V d) c₁ c₂ P Q n_lap| ≤ η * Real.exp (((n_lap : ℝ) + 2) * L) := by
      intro n_lap hnlap
      obtain ⟨hN_lo, hN_k, hN_rate, hU_tail⟩ := hPQ P Q n_lap hP_le hQ_le hnlap
      have hIb : ∀ dir : Fin 3,
          let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N_idx : ℝ)))
          let A_m := evanRotA dir m N_idx D
          let B_m := evanRotB dir m N_idx D
          let As := evanRotAs dir m N_idx D P
          let Bs := evanRotBs dir m N_idx D Q
          let γs := wgEvanFreq L k (As - 1) (Bs - 1)
          let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A_m i - 1) (B_m i - 1)
          let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
          Real.exp (-γs * L) * |∫ x in boxSetND b3 L, h x *
            ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
                (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
                  V 2 x * gradR3 (gs i) x 2)) +
              Q_r x * ∏ j : Fin (m + 1), gs j x)| ≤ E_dtn := fun dir =>
        evanRot_DtN_eval_bound hL hk hMA hMq hδ_pos hδ_le1 hm hN_lo hN_k
          hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN dir
      have hall := evanRot_conv_all_moments_C1 (M_V := M_V) (M_dV := M_dV) (M_Q := M_Q)
        (E_dtn := E_dtn) hL hk_nn hMV_nn hMdV_nn hMQ_nn hEdtn_nn
        hm1 hN_lo hN_k hN_rate hV_cd hQ_c hV_b hdV_b hQ_b hIb
      have hcomp_b : |evanRawMom L (V d) c₁ c₂ P Q n_lap| ≤
          25 * (((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
            Real.exp (((n_lap : ℝ) + 2) * L) *
              ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
                (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 *
                (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
                  k * L / Real.pi + 1) ^ 2 / Real.sqrt (N_idx : ℝ))) := by
        fin_cases d
        · change |evanRawMom L (V 0) c_m c_m P Q n_lap| ≤ _; exact hall.1
        · change |evanRawMom L (V 1) (!c_m) c_m P Q n_lap| ≤ _; exact hall.2.1
        · change |evanRawMom L (V 2) c_m (!c_m) P Q n_lap| ≤ _; exact hall.2.2
      refine hcomp_b.trans ?_
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((n_lap : ℝ) + 2) * L) :=
        Real.one_le_exp (by positivity)
      have hU_div : (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
            k * L / Real.pi + 1) ^ 2 / Real.sqrt (N_idx : ℝ) ≤
          C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _)).mp hU_tail
        have h2 : (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 / Real.sqrt (N_idx : ℝ) *
              (T ^ ((3 : ℝ) / 5) * B_exp ^ K) =
            (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 * B_exp ^ K / Real.sqrt (N_idx : ℝ) *
              T ^ ((3 : ℝ) / 5) := by ring
        rw [h2]; exact h1
      have ht1 : C_dtn_pre * E_dtn ≤ C_dtn_pre * E_dtn * Real.exp (((n_lap : ℝ) + 2) * L) :=
        le_mul_of_one_le_right (by positivity) hexp_ge1
      have ht2 : Real.exp (((n_lap : ℝ) + 2) * L) *
            (C_tail_pre * ((2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 / Real.sqrt (N_idx : ℝ))) ≤
          Real.exp (((n_lap : ℝ) + 2) * L) *
            (C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_div (by positivity))
          (Real.exp_pos _).le
      have hrew1 : 25 * (((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 3) / Real.pi) * E_dtn +
            Real.exp (((n_lap : ℝ) + 2) * L) *
              ((2 : ℝ) ^ (2 * m + 16) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
                (M_V + L * M_dV + L * M_Q) * ((m : ℝ) + 1) ^ 2 *
                (2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
                  k * L / Real.pi + 1) ^ 2 / Real.sqrt (N_idx : ℝ))) =
          C_dtn_pre * E_dtn + Real.exp (((n_lap : ℝ) + 2) * L) *
            (C_tail_pre * ((2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 5 * ((P : ℝ) + (Q : ℝ)) +
              k * L / Real.pi + 1) ^ 2 / Real.sqrt (N_idx : ℝ))) := by
        dsimp only [C_dtn_pre, C_tail_pre]; ring
      have hrew2 : η * Real.exp (((n_lap : ℝ) + 2) * L) =
          C_dtn_pre * E_dtn * Real.exp (((n_lap : ℝ) + 2) * L) +
          Real.exp (((n_lap : ℝ) + 2) * L) *
            (C_tail_pre * (C_tail_s / (T ^ ((3 : ℝ) / 5) * B_exp ^ K))) := by
        dsimp only [η]; ring
      linarith only [hrew1, hrew2, ht1, ht2]
    have hmom_pre : (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) * (η * B_exp ^ K) ≤
        C_mom_pre / T ^ ((3 : ℝ) / 5) := by
      refine (mul_le_mul_of_nonneg_left hη_BeK (by positivity)).trans_eq ?_
      dsimp only [C_mom_pre]; ring
    exact dfc_evan_low_coeff_bound (c₁ := c₁) (c₂ := c₂) (c_K := 8) hL hMV_nn hη_nn
      hT_pos hT_ge1 (by norm_num) rfl hlogBe_pos hK2 hK_ge hM_le rfl hmom_pre rfl
      (hV_cd d).continuous (hV_b d) (hn 0) hmom
  have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound (M_W := M_V)
    (E_low := C_low / T ^ ((3 : ℝ) / 5)) hL hMV_nn
    (div_nonneg hClow_nn (Real.rpow_pos_of_pos hT_pos _).le) ![false, c₁, c₂]
    (hV_cd d).continuous (hV_b d) M_cut hM1 hlow hφ hφ_bdry
  refine hbox.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  dsimp only [C_core]
  exact dfc_evan_core_box_combine hL hMV_nn hClow_nn hT_pos hT_ge1 hM_ge hM_le

/-- **Headline Theorem 2A:** 100% unweighted, 100% gauge-free uniform-in-`k`
`O((1 + k)^{1/5} / (log log(1/δ))^{1/5})` evanescent stability for every convection
component `(A_m - B_m)_d` (`d : Fin 3`) and every `m ∈ Finset.Icc 1 N`, across ALL
spectral-gap wavenumbers `k > 0` and ALL `0 < δ ≤ 1/27` from disjoint opposite-face
(`F_+ × F_-`) weak-`H¹` DtN data. -/
theorem disjointFace_nonlinear_convection_helmholtz_evanescent_convection_stability_3D
    {L M_A M_d M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMd : 0 ≤ M_d) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27)
        {A B : ℕ → R3 → R3}
        (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
        (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
        (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
        (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
        (hAm_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => A m x d))
        (hBm_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => B m x d))
        (hdAm : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => A m y d) x| ≤ M_d)
        (hdBm : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => B m y d) x| ≤ M_d)
        {q p : ℕ → R3 → ℝ}
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
        (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
        (_heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
          |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        (d : Fin 3) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (A m x d - B m x d) * φ x| ≤
          (C * (1 + k) ^ ((1 : ℝ) / 5) / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) *
            ‖embH1 L hL φ hφ‖ := by
  obtain ⟨T₀, C_core, hT0_ge1, hCcore_pos, hcore⟩ :=
    disjointFace_convection_evanescent_core_3D hL hMA hMd hMq hm
  set C_triv : ℝ := (2 * M_A) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5)
  set C : ℝ := max C_core C_triv + 1
  refine ⟨C, by positivity, ?_⟩
  intro k δ hk hδ_pos hδ_le A B hA_c hA_b hB_c hB_b hAm_cd hBm_cd hdAm hdBm
    q p hq_c hq_b hp_c hp_b heqA heqq hDtN d φ hφ hφ_bdry
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_gt1 : 1 < T := dfc_log_log_gt_one hδ_pos hδ_le
  have hT_pos : 0 < T := by linarith
  have h1k_ge1 : (1 : ℝ) ≤ (1 + k) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow (by linarith [hk.1]) (by positivity)
  have hT0_15_ge1 : (1 : ℝ) ≤ T₀ ^ ((1 : ℝ) / 5) := Real.one_le_rpow hT0_ge1 (by positivity)
  by_cases hreg : T₀ ≤ T ∧ k ≤ T
  · have hb := hcore hk hδ_pos hδ_le hreg.1 hreg.2 hA_c hA_b hB_c hB_b hAm_cd hBm_cd hdAm hdBm
      hq_c hq_b hp_c hp_b heqA heqq hDtN d hφ hφ_bdry
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hT_pos _).le
    have hC_ge : C_core ≤ C := le_trans (le_max_left _ _) (by linarith)
    calc C_core ≤ C := hC_ge
      _ ≤ C * (1 + k) ^ ((1 : ℝ) / 5) := le_mul_of_one_le_right (by positivity) h1k_ge1
  · have hV_b : ∀ x ∈ closedBox3 L, |A m x d - B m x d| ≤ 2 * M_A := fun x hx => by
      have ha : |A m x d| ≤ M_A :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A m x) d) (hA_b m hm x hx)
      have hb : |B m x d| ≤ M_A :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B m x) d) (hB_b m hm x hx)
      exact (abs_sub_le _ 0 _).trans (by simp; linarith)
    have htr := dfc_trivial_h1_dual_bound hL (by positivity)
      ((hAm_cd d).continuous.sub (hBm_cd d).continuous) hV_b hφ
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hratio : (1 : ℝ) ≤ T₀ ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) /
        T ^ ((1 : ℝ) / 5) := by
      rw [one_le_div (Real.rpow_pos_of_pos hT_pos _)]
      by_cases hT_lt : T < T₀
      · calc T ^ ((1 : ℝ) / 5) ≤ T₀ ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow hT_pos.le hT_lt.le (by positivity)
          _ ≤ T₀ ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) :=
              le_mul_of_one_le_right (by positivity) h1k_ge1
      · push Not at hT_lt
        have hk_gt : T < k := by
          by_contra hk_le; push Not at hk_le; exact hreg ⟨hT_lt, hk_le⟩
        calc T ^ ((1 : ℝ) / 5) ≤ (1 + k) ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow hT_pos.le (by linarith) (by positivity)
          _ ≤ T₀ ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) :=
              le_mul_of_one_le_left (by positivity) hT0_15_ge1
    have hC_ge : C_triv ≤ C := le_trans (le_max_right _ _) (by dsimp only [C]; linarith only)
    calc 2 * M_A * Real.sqrt (L ^ 3)
        ≤ 2 * M_A * Real.sqrt (L ^ 3) *
            (T₀ ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5)) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = C_triv * (1 + k) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5) := by dsimp only [C_triv]; ring
      _ ≤ C * (1 + k) ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (by positivity)

/-- Parameter-selection helper for Stage-2 evanescent reaction stability (`log log log(1/δ)`). -/
private lemma dfc_stage2_dtn_exp_helper {k δ T T_q a_N B_exp : ℝ} {m K_q N_q : ℕ}
    (hk_nn : 0 ≤ k) (hδ_pos : 0 < δ) (hT_gt1 : 1 < T) (hT_pos : 0 < T)
    (hTq_ge80 : 80 ≤ T_q) (hTq_pos : 0 < T_q) (hTq_ge1 : 1 ≤ T_q)
    (hk_le : k ≤ T_q) (hT_ge_Tq : T_q ≤ T)
    (hexpT : Real.exp T = Real.log (1 / δ))
    (haN_def : a_N = 4 * Real.pi * ((m : ℝ) + 1) + 1)
    (haN_pos : 0 < a_N)
    (hT_ge_8maN : 8 * ((m : ℝ) + 2) * a_N ≤ T)
    (hNq_le_T : (N_q : ℝ) ≤ T)
    (hBe_pos : 0 < B_exp) (hBeKq : B_exp ^ K_q ≤ T ^ ((1 : ℝ) / 200))
    (hTq_35 : T_q ^ ((3 : ℝ) / 5) ≤ T_q ^ 2) :
    let r : ℕ := 2 * (m + 1) + 2
    (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_q : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_q ≤
      ((2 : ℝ) ^ (2 * (m + 1)) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r)) /
        T_q ^ ((3 : ℝ) / 5) := by
  intro r
  have hδ_eq : δ ^ (1 / ((m : ℝ) + 2)) = Real.exp (-Real.exp T / ((m : ℝ) + 2)) := by
    rw [Real.rpow_def_of_pos hδ_pos]; congr 1
    have hlogδ : Real.log δ = -Real.exp T := by
      rw [hexpT, Real.log_div one_ne_zero hδ_pos.ne', Real.log_one, zero_sub, neg_neg]
    rw [hlogδ]; ring
  have hexpT_ge_sq : T ^ 2 ≤ 2 * Real.exp T := by
    have := dfc_pow_le_factorial_mul_exp 2 hT_pos.le
    norm_num [Nat.factorial] at this; linarith only [this]
  have haN_Nq : a_N * (N_q : ℝ) ≤ Real.exp T / (2 * ((m : ℝ) + 2)) := by
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    calc a_N * (N_q : ℝ) ≤ a_N * T := mul_le_mul_of_nonneg_left hNq_le_T haN_pos.le
      _ ≤ T ^ 2 / (4 * ((m : ℝ) + 2)) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hT_ge_8maN, hT_pos, haN_pos]
      _ ≤ Real.exp T / (2 * ((m : ℝ) + 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hexpT_ge_sq, hm2_pos]
  have hBeKq_le : B_exp ^ K_q ≤ Real.exp (T / 4) := by
    have h1 : T ^ ((1 : ℝ) / 200) ≤ T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
    rw [Real.rpow_one] at h1
    have h2 : T ≤ Real.exp (T / 4) := by
      have := dfc_pow_le_factorial_mul_exp 2 (by positivity : 0 ≤ T / 4)
      norm_num [Nat.factorial] at this
      have hT_ge80 : 80 ≤ T := hTq_ge80.trans hT_ge_Tq
      nlinarith only [this, hT_ge80]
    exact hBeKq.trans (h1.trans h2)
  have hexp_ge_T : T / 4 ≤ Real.exp T / (4 * ((m : ℝ) + 2)) := by
    have haN_ge1 : 1 ≤ a_N := by
      rw [haN_def]; nlinarith only [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]
    have hT_m : 8 * ((m : ℝ) + 2) ≤ T := by
      nlinarith only [hT_ge_8maN, haN_ge1, Nat.cast_nonneg (α := ℝ) m]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hexpT_ge_sq, hT_m, hT_pos]
  have hcomb_exp : Real.exp (a_N * (N_q : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_q ≤
      Real.exp (-T_q / (4 * ((m : ℝ) + 2))) := by
    rw [hδ_eq]
    calc Real.exp (a_N * (N_q : ℝ)) * Real.exp (-Real.exp T / ((m : ℝ) + 2)) * B_exp ^ K_q
        ≤ Real.exp (Real.exp T / (2 * ((m : ℝ) + 2))) *
            Real.exp (-Real.exp T / ((m : ℝ) + 2)) * Real.exp (T / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr haN_Nq) (Real.exp_pos _).le)
            hBeKq_le (by positivity) (by positivity)
      _ = Real.exp (-Real.exp T / (2 * ((m : ℝ) + 2)) + T / 4) := by
          have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hm2_ne]; ring
      _ ≤ Real.exp (-T_q / (4 * ((m : ℝ) + 2))) := by
          apply Real.exp_le_exp.mpr
          have hT_le_exp : T_q ≤ Real.exp T :=
            hT_ge_Tq.trans (by linarith only [Real.add_one_le_exp T])
          have h2 : T_q / (4 * ((m : ℝ) + 2)) ≤ Real.exp T / (4 * ((m : ℝ) + 2)) :=
            div_le_div_of_nonneg_right hT_le_exp (by positivity)
          have hsplit2 : -Real.exp T / (2 * ((m : ℝ) + 2)) =
              -(Real.exp T / (4 * ((m : ℝ) + 2))) - Real.exp T / (4 * ((m : ℝ) + 2)) := by
            have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hm2_ne]; ring
          have hneg_tq : -T_q / (4 * ((m : ℝ) + 2)) = -(T_q / (4 * ((m : ℝ) + 2))) := neg_div _ _
          rw [hsplit2, hneg_tq]
          linarith only [hexp_ge_T, h2]
  have h1k_le : (1 + k) ^ (2 * (m + 1)) ≤ (2 * T_q) ^ (2 * (m + 1)) :=
    pow_le_pow_left₀ (by linarith only [hk_nn]) (by linarith only [hk_le, hTq_ge1]) _
  have hpow_exp : T_q ^ r / Real.exp (T_q / (4 * ((m : ℝ) + 2))) ≤
      (r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r := by
    have h := dfc_pow_div_exp_le r (a := 1 / (4 * ((m : ℝ) + 2))) (by positivity) hTq_pos.le
    rw [show (1 / (4 * ((m : ℝ) + 2))) * T_q = T_q / (4 * ((m : ℝ) + 2)) by ring,
      one_div_pow, one_div, div_inv_eq_mul] at h
    exact h
  have hmul_eq : (2 * T_q) ^ (2 * (m + 1)) * Real.exp (-T_q / (4 * ((m : ℝ) + 2))) =
      (2 : ℝ) ^ (2 * (m + 1)) * (T_q ^ r / Real.exp (T_q / (4 * ((m : ℝ) + 2)))) / T_q ^ 2 := by
    rw [mul_pow, show -T_q / (4 * ((m : ℝ) + 2)) = -(T_q / (4 * ((m : ℝ) + 2))) by ring,
      Real.exp_neg, show T_q ^ r = T_q ^ (2 * (m + 1)) * T_q ^ 2 by dsimp only [r]; rw [pow_add]]
    field_simp [hTq_pos.ne', (Real.exp_pos _).ne']
  calc (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_q : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_q
      = (1 + k) ^ (2 * (m + 1)) *
          (Real.exp (a_N * (N_q : ℝ)) * δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_q) := by ring
    _ ≤ (2 * T_q) ^ (2 * (m + 1)) * Real.exp (-T_q / (4 * ((m : ℝ) + 2))) :=
        mul_le_mul h1k_le hcomb_exp (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (2 * (m + 1)) * (T_q ^ r / Real.exp (T_q / (4 * ((m : ℝ) + 2)))) / T_q ^ 2 :=
      hmul_eq
    _ ≤ ((2 : ℝ) ^ (2 * (m + 1)) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r)) / T_q ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) (by
          positivity)
    _ ≤ ((2 : ℝ) ^ (2 * (m + 1)) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r)) /
          T_q ^ ((3 : ℝ) / 5) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hTq_35

private lemma dfc_stage2_params {L T₀_s1 C_core : ℝ} (hL : 0 < L)
    (hT0s1 : 1 ≤ T₀_s1) (hCcore : 0 < C_core) {m : ℕ} (hm : 1 ≤ m) :
    ∃ T₀_q C_dtn_q C_tail_q : ℝ,
      1 ≤ T₀_q ∧ 0 < C_dtn_q ∧ 0 < C_tail_q ∧
      ∀ {k δ : ℝ}, 0 ≤ k → 0 < δ → δ ≤ 1 / 27 →
        let T := Real.log (Real.log (1 / δ))
        let T_q := Real.log T
        T₀_q ≤ T_q → k ≤ T_q →
        let B_exp := (3 * Real.exp L + 1) / (Real.exp L - 1)
        let a_N := 4 * Real.pi * ((m : ℝ) + 1) + 1
        let K_q := Nat.floor (T_q / (200 * Real.log B_exp))
        let M_q := Nat.floor (T_q ^ ((1 : ℝ) / 5))
        let N_q := Nat.floor (T ^ ((1 : ℝ) / 40))
        T₀_s1 ≤ T ∧ k ≤ T ∧ C_core / T ^ ((1 : ℝ) / 5) ≤ 1 ∧
        2 ≤ K_q ∧ 1 ≤ M_q ∧
        ((M_q : ℝ) ≤ T_q ^ ((1 : ℝ) / 5)) ∧
        (T_q ^ ((1 : ℝ) / 5) / 2 ≤ (M_q : ℝ)) ∧
        (T_q / (400 * Real.log B_exp) ≤ (K_q : ℝ)) ∧
        (B_exp ^ K_q ≤ T ^ ((1 : ℝ) / 200)) ∧
        ((N_q : ℝ) * (T ^ (-(1 : ℝ) / 20)) * B_exp ^ K_q ≤ 50 / T_q ^ ((3 : ℝ) / 5)) ∧
        (∀ P Q n_lap : ℕ, P ≤ M_q → Q ≤ M_q → n_lap ≤ K_q →
          16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤ (N_q : ℝ) ∧
          4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N_q : ℝ) ∧
          (40 * Real.pi) * ((m : ℝ) + 1) *
            (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
            Real.sqrt (N_q : ℝ) ∧
          (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 *
            B_exp ^ K_q / Real.sqrt (N_q : ℝ) ≤ C_tail_q / T_q ^ ((3 : ℝ) / 5)) ∧
        (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_q : ℝ)) *
          δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_q ≤ C_dtn_q / T_q ^ ((3 : ℝ) / 5) := by
  set B_exp : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  set a_N : ℝ := 4 * Real.pi * ((m : ℝ) + 1) + 1
  have hBe_gt1 : 1 < B_exp := by
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    dsimp only [B_exp]; rw [one_lt_div (by linarith only [h1])]; linarith only [h1]
  have hBe_pos : 0 < B_exp := by linarith
  have hlogBe_pos : 0 < Real.log B_exp := Real.log_pos hBe_gt1
  have haN_pos : 0 < a_N := by positivity
  set C_Uq : ℝ := 5 * (L / Real.pi) + 12
  have hCUq_pos : 0 < C_Uq := by positivity
  set R_lo : ℝ := max (16 * (2 * (L / Real.pi) + 5)) (4 * (L / Real.pi) + 12)
  have hRlo_pos : 0 < R_lo := by positivity
  set R_rate : ℝ := (40 * Real.pi) * ((m : ℝ) + 1) * C_Uq ^ 2
  have hRrate_pos : 0 < R_rate := by positivity
  set r : ℕ := 2 * (m + 1) + 2
  set T₀_q : ℝ := max 80 (max (800 * Real.log B_exp)
    (max (Real.log T₀_s1 + 1)
      (max (5 * Real.log (C_core + 1) + 1)
        (max (6400 * R_lo)
          (max (6 * 80 ^ 3 * Real.sqrt 2 * R_rate)
            (8 * ((m : ℝ) + 2) * a_N))))))
  have hT0q_ge80 : 80 ≤ T₀_q := le_max_left _ _
  have hT0q_ge1 : 1 ≤ T₀_q := by linarith
  set C_tail_q : ℝ := C_Uq ^ 2 * Real.sqrt 2 * (6 * (400 / 3 : ℝ) ^ 3)
  set C_dtn_q : ℝ := (2 : ℝ) ^ (2 * (m + 1)) * ((r.factorial : ℝ) * (4 * ((m : ℝ) + 2)) ^ r)
  refine ⟨T₀_q, C_dtn_q, C_tail_q, hT0q_ge1, by positivity, by positivity, ?_⟩
  intro k δ hk_nn hδ_pos hδ_le T T_q hTq_ge hk_le B_exp' a_N' K_q M_q N_q
  have hTq_ge80 : 80 ≤ T_q := le_trans hT0q_ge80 hTq_ge
  have hTq_pos : 0 < T_q := by linarith only [hTq_ge80]
  have hTq_ge1 : 1 ≤ T_q := by linarith only [hTq_ge80]
  have hS_pos : 0 < Real.log (1 / δ) := lt_trans (by norm_num) (dfc_log_gt_three hδ_pos hδ_le)
  have hT_gt1 : 1 < T := dfc_log_log_gt_one hδ_pos hδ_le
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hexpTq : Real.exp T_q = T := Real.exp_log hT_pos
  have hexpT : Real.exp T = Real.log (1 / δ) := Real.exp_log hS_pos
  have hT_ge_Tq : T_q ≤ T := by rw [← hexpTq]; linarith [Real.add_one_le_exp T_q]
  have hT_ge_s1 : T₀_s1 ≤ T := by
    have h1 : Real.log T₀_s1 + 1 ≤ T_q :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hTq_ge
    rw [← hexpTq]
    calc T₀_s1 = Real.exp (Real.log T₀_s1) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp T_q := Real.exp_le_exp.mpr (by linarith)
  have hk_le_T : k ≤ T := hk_le.trans hT_ge_Tq
  have hCcore_le1 : C_core / T ^ ((1 : ℝ) / 5) ≤ 1 := by
    rw [div_le_one (Real.rpow_pos_of_pos hT_pos _)]
    have h1 : 5 * Real.log (C_core + 1) + 1 ≤ T_q :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hTq_ge
    have h2 : Real.log (C_core + 1) ≤ T_q / 5 := by linarith
    have h3 : T ^ ((1 : ℝ) / 5) = Real.exp (T_q / 5) := by
      rw [← hexpTq, ← Real.exp_mul]; congr 1; ring
    rw [h3]
    calc C_core ≤ C_core + 1 := by linarith
      _ = Real.exp (Real.log (C_core + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (T_q / 5) := Real.exp_le_exp.mpr h2
  -- Bounds on `K_q`, `M_q`, `N_q`
  have hKq_arg : 4 ≤ T_q / (200 * Real.log B_exp) := by
    rw [le_div_iff₀ (by positivity)]
    have : 800 * Real.log B_exp ≤ T_q :=
      le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hTq_ge
    linarith
  have hKq2 : 2 ≤ K_q := by have : 4 ≤ K_q := Nat.le_floor hKq_arg; omega
  have hKq_le : (K_q : ℝ) ≤ T_q / (200 * Real.log B_exp) := Nat.floor_le (by positivity)
  have hKq_ge : T_q / (400 * Real.log B_exp) ≤ (K_q : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (T_q / (200 * Real.log B_exp))
    have hdiv : T_q / (400 * Real.log B_exp) = (T_q / (200 * Real.log B_exp)) / 2 := by ring
    have h1 : (1 : ℝ) ≤ T_q / (400 * Real.log B_exp) := by linarith only [hKq_arg, hdiv]
    have : T_q / (200 * Real.log B_exp) - 1 = T_q / (400 * Real.log B_exp) +
        (T_q / (400 * Real.log B_exp) - 1) := by ring
    linarith
  have hBeKq : B_exp ^ K_q ≤ T ^ ((1 : ℝ) / 200) := by
    have h1 : B_exp ^ K_q = Real.exp ((K_q : ℝ) * Real.log B_exp) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hBe_pos, mul_comm]
    have h2 : T ^ ((1 : ℝ) / 200) = Real.exp (T_q / 200) := by
      rw [← hexpTq, ← Real.exp_mul]; congr 1; ring
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * Real.log B_exp)).mp hKq_le
    linarith
  have hTq15_ge2 : (2 : ℝ) ≤ T_q ^ ((1 : ℝ) / 5) := by
    have h1 : (2 : ℝ) ^ (5 : ℕ) ≤ T_q := by norm_num; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have hMq1 : 1 ≤ M_q := by have : 2 ≤ M_q := Nat.le_floor hTq15_ge2; omega
  have hMq_le : (M_q : ℝ) ≤ T_q ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hMq_ge : T_q ^ ((1 : ℝ) / 5) / 2 ≤ (M_q : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (T_q ^ ((1 : ℝ) / 5)); linarith
  have hMq_le_Tq : (M_q : ℝ) ≤ T_q := by
    have := Real.rpow_le_rpow_of_exponent_le hTq_ge1 (by norm_num : ((1 : ℝ) / 5) ≤ 1)
    rw [Real.rpow_one] at this; exact hMq_le.trans this
  have hKq_le_Tq : (K_q : ℝ) ≤ T_q := by
    have hBe3 : (3 : ℝ) ≤ B_exp := by
      have h1 : (1 : ℝ) < Real.exp L := Real.one_lt_exp_iff.mpr hL
      dsimp only [B_exp]; rw [le_div_iff₀ (by linarith only [h1])]; linarith only [h1]
    have hlog3 : (1 : ℝ) ≤ Real.log B_exp := by
      have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have := Real.log_le_log (Real.exp_pos 1) (he1.trans hBe3)
      rwa [Real.log_exp] at this
    calc (K_q : ℝ) ≤ T_q / (200 * Real.log B_exp) := hKq_le
      _ ≤ T_q / 200 := div_le_div_of_nonneg_left hTq_pos.le (by norm_num) (by linarith)
      _ ≤ T_q := by linarith
  have hT140_eq : T ^ ((1 : ℝ) / 40) = Real.exp (T_q / 40) := by
    rw [← hexpTq, ← Real.exp_mul]; congr 1; ring
  have hT140_ge2 : (2 : ℝ) ≤ T ^ ((1 : ℝ) / 40) := by
    rw [hT140_eq]
    have h1 : (2 : ℝ) ≤ T_q / 40 := by linarith
    linarith [Real.add_one_le_exp (T_q / 40)]
  have hNq_le : (N_q : ℝ) ≤ T ^ ((1 : ℝ) / 40) := Nat.floor_le (by positivity)
  have hNq_ge : T ^ ((1 : ℝ) / 40) / 2 ≤ (N_q : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (T ^ ((1 : ℝ) / 40)); linarith
  have hrtNq_ge : T ^ ((1 : ℝ) / 80) / Real.sqrt 2 ≤ Real.sqrt (N_q : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hNq_ge
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le] at h1
    norm_num at h1; exact h1
  have hTq35_le : T_q ^ ((3 : ℝ) / 5) ≤ T_q := by
    have := Real.rpow_le_rpow_of_exponent_le hTq_ge1 (by norm_num : ((3 : ℝ) / 5) ≤ 1)
    rwa [Real.rpow_one] at this
  have hL2_sub : (N_q : ℝ) * (T ^ (-(1 : ℝ) / 20)) * B_exp ^ K_q ≤
      50 / T_q ^ ((3 : ℝ) / 5) := by
    have hcomb : T ^ ((1 : ℝ) / 40) * T ^ (-(1 : ℝ) / 20) * T ^ ((1 : ℝ) / 200) =
        1 / Real.exp (T_q / 50) := by
      rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos,
        show (1 : ℝ) / 40 + -(1 : ℝ) / 20 + (1 : ℝ) / 200 = -(1 / 50 : ℝ) by norm_num,
        ← hexpTq, ← Real.exp_mul, show T_q * -(1 / 50 : ℝ) = -(T_q / 50) by ring,
        Real.exp_neg, one_div]
    have hexp50 : T_q / 50 ≤ Real.exp (T_q / 50) := by linarith [Real.add_one_le_exp (T_q / 50)]
    calc (N_q : ℝ) * T ^ (-(1 : ℝ) / 20) * B_exp ^ K_q
        ≤ T ^ ((1 : ℝ) / 40) * T ^ (-(1 : ℝ) / 20) * T ^ ((1 : ℝ) / 200) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNq_le (by positivity)) hBeKq
            (by positivity) (by positivity)
      _ = 1 / Real.exp (T_q / 50) := hcomb
      _ ≤ 1 / (T_q / 50) := div_le_div_of_nonneg_left zero_le_one (by positivity) hexp50
      _ = 50 / T_q := by field_simp [hTq_pos.ne']
      _ ≤ 50 / T_q ^ ((3 : ℝ) / 5) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hTq35_le
  refine ⟨hT_ge_s1, hk_le_T, hCcore_le1, hKq2, hMq1, hMq_le, hMq_ge, hKq_ge, hBeKq, hL2_sub, ?_, ?_⟩
  · intro P Q n_lap hP hQ hnlap
    have hPT : (P : ℝ) ≤ T_q := (by exact_mod_cast hP : (P : ℝ) ≤ (M_q : ℝ)).trans hMq_le_Tq
    have hQT : (Q : ℝ) ≤ T_q := (by exact_mod_cast hQ : (Q : ℝ) ≤ (M_q : ℝ)).trans hMq_le_Tq
    have hnlT : (n_lap : ℝ) ≤ T_q := (by exact_mod_cast hnlap : (n_lap : ℝ) ≤
                                           (K_q : ℝ)).trans hKq_le_Tq
    have hT_Rlo : 6400 * R_lo ≤ T_q := by
      have h1 : 6400 * R_lo ≤ T₀_q :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact h1.trans hTq_ge
    have hRloT_le_Nq : R_lo * T_q ≤ (N_q : ℝ) := by
      have hexp2 : (T_q / 40) ^ 2 / 2 ≤ Real.exp (T_q / 40) := by
        have := dfc_pow_le_factorial_mul_exp 2 (by positivity : 0 ≤ T_q / 40)
        norm_num [Nat.factorial] at this; linarith
      have h1 : R_lo * T_q ≤ Real.exp (T_q / 40) / 2 := by
        have : (T_q / 40) ^ 2 / 4 = T_q ^ 2 / 6400 := by ring
        nlinarith only [hexp2, this, hT_Rlo, hTq_pos]
      exact h1.trans (by rw [← hT140_eq]; exact hNq_ge)
    have h1_lo : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
        (N_q : ℝ) := by
      have hb : 16 * ((L / Real.pi) * (1 + (n_lap : ℝ)) + 2 * ((P : ℝ) + (Q : ℝ)) + 1) ≤
          (16 * (2 * (L / Real.pi) + 5)) * T_q := by
        have hLp : 0 < L / Real.pi := by positivity
        nlinarith only [hLp, hTq_ge1, hPT, hQT, hnlT]
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hTq_pos.le).trans hRloT_le_Nq)
    have h2_k : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤ (N_q : ℝ) := by
      have hb : 4 * (k * L / Real.pi) + 4 * ((P : ℝ) + (Q : ℝ)) + 4 ≤
          (4 * (L / Real.pi) + 12) * T_q := by
        have hLp : 0 < L / Real.pi := by positivity
        have hkLp : k * L / Real.pi = k * (L / Real.pi) := by ring
        rw [hkLp]; nlinarith only [hLp, hTq_ge1, hk_le, hPT, hQT]
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hTq_pos.le).trans hRloT_le_Nq)
    have hct_le : evanRotTargetC 0 m L P Q n_lap ≤
        2 * (L / Real.pi) * (1 + (n_lap : ℝ)) + 4 * ((P : ℝ) + (Q : ℝ)) :=
      (evanRotTargetC_le 0 hm hL P Q n_lap).trans_eq (by ring)
    have hU_le : evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 ≤
        C_Uq * T_q := by
      have hLp : 0 < L / Real.pi := by positivity
      have hkLp : k * L / Real.pi = k * (L / Real.pi) := by ring
      rw [hkLp]; dsimp only [C_Uq]; nlinarith only [hLp, hct_le, hTq_ge1, hPT, hQT, hnlT, hk_le]
    have hU_nn : 0 ≤ evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1 := by
      have := evanRotTargetC_pos 0 hm hL P Q n_lap
      positivity
    have hU2_le : (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
        (C_Uq * T_q) ^ 2 := pow_le_pow_left₀ hU_nn hU_le 2
    have hT180_eq : T ^ ((1 : ℝ) / 80) = Real.exp (T_q / 80) := by
      rw [← hexpTq, ← Real.exp_mul]; congr 1; ring
    have h3_rate : (40 * Real.pi) * ((m : ℝ) + 1) *
        (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
        Real.sqrt (N_q : ℝ) := by
      have hT_Rrate : 6 * 80 ^ 3 * Real.sqrt 2 * R_rate ≤ T_q := by
        have h1 : 6 * 80 ^ 3 * Real.sqrt 2 * R_rate ≤ T₀_q :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))))
        exact h1.trans hTq_ge
      have hexp3 : (T_q / 80) ^ 3 / 6 ≤ Real.exp (T_q / 80) := by
        have := dfc_pow_le_factorial_mul_exp 3 (by positivity : 0 ≤ T_q / 80)
        norm_num [Nat.factorial] at this; linarith
      have h1 : R_rate * T_q ^ 2 ≤ Real.exp (T_q / 80) / Real.sqrt 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : (T_q / 80) ^ 3 / 6 = T_q ^ 3 / (6 * 80 ^ 3) := by ring
        have hmul := mul_le_mul_of_nonneg_right hT_Rrate (sq_nonneg T_q)
        linarith only [hexp3, this, hmul, show R_rate * T_q ^ 2 * Real.sqrt 2 =
          (6 * 80 ^ 3 * Real.sqrt 2 * R_rate) * T_q ^ 2 / (6 * 80 ^ 3) by ring, show T_q *
            T_q ^ 2 = T_q ^ 3 by ring]
      calc (40 * Real.pi) * ((m : ℝ) + 1) *
            (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2
          ≤ (40 * Real.pi) * ((m : ℝ) + 1) * (C_Uq * T_q) ^ 2 :=
            mul_le_mul_of_nonneg_left hU2_le (by positivity)
        _ = R_rate * T_q ^ 2 := by dsimp only [R_rate]; ring
        _ ≤ T ^ ((1 : ℝ) / 80) / Real.sqrt 2 := by rw [hT180_eq]; exact h1
        _ ≤ Real.sqrt (N_q : ℝ) := hrtNq_ge
    have h4_tail : (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 *
        B_exp ^ K_q / Real.sqrt (N_q : ℝ) ≤ C_tail_q / T_q ^ ((3 : ℝ) / 5) := by
      have h_ratio : T ^ ((1 : ℝ) / 200) / T ^ ((1 : ℝ) / 80) =
          1 / Real.exp ((3 / 400 : ℝ) * T_q) := by
        rw [← Real.rpow_sub hT_pos,
          show (1 : ℝ) / 200 - (1 : ℝ) / 80 = -((3 / 400 : ℝ)) by norm_num,
          ← hexpTq, ← Real.exp_mul, show T_q * -(3 / 400 : ℝ) = -((3 / 400 : ℝ) * T_q) by ring,
          Real.exp_neg, one_div]
      have h3div : T_q ^ 3 / Real.exp ((3 / 400 : ℝ) * T_q) ≤ 6 * (400 / 3 : ℝ) ^ 3 := by
        have h := dfc_pow_div_exp_le 3 (a := 3 / 400) (by norm_num) hTq_pos.le
        norm_num [Nat.factorial] at h ⊢; linarith
      calc (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 *
            B_exp ^ K_q / Real.sqrt (N_q : ℝ)
          ≤ (C_Uq * T_q) ^ 2 * T ^ ((1 : ℝ) / 200) / (T ^ ((1 : ℝ) / 80) / Real.sqrt 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hU2_le hBeKq (by positivity) (by positivity)) (by positivity) hrtNq_ge
        _ = C_Uq ^ 2 * Real.sqrt 2 * T_q ^ 2 * (T ^ ((1 : ℝ) / 200) / T ^ ((1 : ℝ) / 80)) := by
            field_simp [(Real.rpow_pos_of_pos hT_pos _).ne',
              (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        _ = C_Uq ^ 2 * Real.sqrt 2 * (T_q ^ 3 / Real.exp ((3 / 400 : ℝ) * T_q)) / T_q := by
            rw [h_ratio]; field_simp [(Real.exp_pos _).ne', hTq_pos.ne']
        _ ≤ C_Uq ^ 2 * Real.sqrt 2 * (6 * (400 / 3 : ℝ) ^ 3) / T_q :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3div (by positivity)) hTq_pos.le
        _ = C_tail_q / T_q := rfl
        _ ≤ C_tail_q / T_q ^ ((3 : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hTq35_le
    exact ⟨h1_lo, h2_k, h3_rate, h4_tail⟩
  · -- Super-exponential DtN error bound for Stage 2
    have hNq_le_T : (N_q : ℝ) ≤ T := by
      have := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num : ((1 : ℝ) / 40) ≤ 1)
      rw [Real.rpow_one] at this; exact hNq_le.trans this
    have hT_ge_8maN : 8 * ((m : ℝ) + 2) * a_N ≤ T := by
      have h1 : 8 * ((m : ℝ) + 2) * a_N ≤ T₀_q :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
      exact (h1.trans hTq_ge).trans hT_ge_Tq
    have hTq_35 : T_q ^ ((3 : ℝ) / 5) ≤ T_q ^ 2 := by
      have h1 : T_q ^ ((3 : ℝ) / 5) ≤ T_q ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hTq_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      exact h1.trans (by nlinarith only [hTq_ge1])
    exact dfc_stage2_dtn_exp_helper hk_nn hδ_pos hT_gt1 hT_pos hTq_ge80 hTq_pos hTq_ge1
      hk_le hT_ge_Tq hexpT rfl haN_pos hT_ge_8maN hNq_le_T hBe_pos hBeKq hTq_35

/-- Shared fallback-regime bound when `T_q < T₀_q ∨ k > T_q`: upgrades trivial `L²` bound
to `C * (1 + k)^{1/5} / T_q^{1/5}`. -/
private lemma dfc_evan_fallback_ratio {L M_q T_q T₀_q k C : ℝ}
    (hL : 0 < L) (hMq : 0 ≤ M_q) (hTq_pos : 0 < T_q) (hT0q_ge1 : 1 ≤ T₀_q) (hk_pos : 0 < k)
    (hreg : ¬ (T₀_q ≤ T_q ∧ k ≤ T_q))
    (hC_ge : (2 * M_q) * Real.sqrt (L ^ 3) * T₀_q ^ ((1 : ℝ) / 5) ≤ C) :
    2 * M_q * Real.sqrt (L ^ 3) ≤ C * (1 + k) ^ ((1 : ℝ) / 5) / T_q ^ ((1 : ℝ) / 5) := by
  have h1k_ge1 : (1 : ℝ) ≤ (1 + k) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow (by linarith only [hk_pos]) (by positivity)
  have hT0q_15_ge1 : (1 : ℝ) ≤ T₀_q ^ ((1 : ℝ) / 5) := Real.one_le_rpow hT0q_ge1 (by positivity)
  have hratio : (1 : ℝ) ≤ T₀_q ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) /
      T_q ^ ((1 : ℝ) / 5) := by
    rw [one_le_div (Real.rpow_pos_of_pos hTq_pos _)]
    by_cases hT_lt : T_q < T₀_q
    · calc T_q ^ ((1 : ℝ) / 5) ≤ T₀_q ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow hTq_pos.le hT_lt.le (by positivity)
        _ ≤ T₀_q ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) :=
            le_mul_of_one_le_right (by positivity) h1k_ge1
    · push Not at hT_lt
      have hk_gt : T_q < k := by
        by_contra hk_le; push Not at hk_le; exact hreg ⟨hT_lt, hk_le⟩
      calc T_q ^ ((1 : ℝ) / 5) ≤ (1 + k) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow hTq_pos.le (by linarith only [hk_gt]) (by positivity)
        _ ≤ T₀_q ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) :=
            le_mul_of_one_le_left (by positivity) hT0q_15_ge1
  calc 2 * M_q * Real.sqrt (L ^ 3)
      ≤ 2 * M_q * Real.sqrt (L ^ 3) *
          (T₀_q ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) / T_q ^ ((1 : ℝ) / 5)) :=
        le_mul_of_one_le_right (by positivity) hratio
    _ = ((2 * M_q) * Real.sqrt (L ^ 3) * T₀_q ^ ((1 : ℝ) / 5)) *
          (1 + k) ^ ((1 : ℝ) / 5) / T_q ^ ((1 : ℝ) / 5) := by ring
    _ ≤ C * (1 + k) ^ ((1 : ℝ) / 5) / T_q ^ ((1 : ℝ) / 5) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (by positivity)

/-- **Headline Theorem 2B:** 100% unweighted uniform-in-`k`
`O((1 + k)^{1/5} / (log log log(1/δ))^{1/5})` evanescent stability for every reaction
coefficient `q_{m+1} - p_{m+1}` (`m ∈ Finset.Icc 1 N`) across ALL spectral-gap wavenumbers
`k > 0` and ALL `0 < δ ≤ 1/27` from disjoint opposite-face (`F_+ × F_-`) weak-`H¹` DtN data,
via smooth polynomial-cutoff `H⁻¹ → L²` interpolation + Stage-2 zero-blowup subtraction. -/
theorem disjointFace_nonlinear_convection_helmholtz_evanescent_reaction_stability_3D
    {L M_A M_d M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMd : 0 ≤ M_d) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27)
        {A B : ℕ → R3 → R3}
        (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
        (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
        (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
        (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
        (hAm_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => A m x d))
        (hBm_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => B m x d))
        (hdAm : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => A m y d) x| ≤ M_d)
        (hdBm : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => B m y d) x| ≤ M_d)
        {q p : ℕ → R3 → ℝ}
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
        (hqm_cd : ContDiff ℝ 1 (q (m + 1)))
        (hpm_cd : ContDiff ℝ 1 (p (m + 1)))
        (hdqm : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (q (m + 1)) x| ≤ M_dq)
        (hdpm : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (p (m + 1)) x| ≤ M_dq)
        (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
        (_heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
          |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q (m + 1) x - p (m + 1) x) * φ x| ≤
          (C * (1 + k) ^ ((1 : ℝ) / 5) /
            (Real.log (Real.log (Real.log (1 / δ)))) ^ ((1 : ℝ) / 5)) *
            ‖embH1 L hL φ hφ‖ := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  obtain ⟨T₀_s1, C_core, hT0s1_ge1, hCcore_pos, hcore⟩ :=
    disjointFace_convection_evanescent_core_3D hL hMA hMd hMq hm
  obtain ⟨T₀_q, C_dtn_q, C_tail_q, hT0q_ge1, hCdtnq_pos, hCtailq_pos, hparams⟩ :=
    dfc_stage2_params hL hT0s1_ge1 hCcore_pos hm1
  set B_exp : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  have hBe_gt1 : 1 < B_exp := by
    have h1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
    dsimp only [B_exp]; rw [one_lt_div (by linarith only [h1])]; linarith only [h1]
  have hlogBe_pos : 0 < Real.log B_exp := Real.log_pos hBe_gt1
  set M_V : ℝ := 2 * M_A
  have hMV_nn : 0 ≤ M_V := by dsimp only [M_V]; positivity
  set M_dV : ℝ := 2 * M_d
  have hMdV_nn : 0 ≤ M_dV := by dsimp only [M_dV]; positivity
  set M_Q : ℝ := 2 * ((m : ℝ) + 1) * M_q
  have hMQ_nn : 0 ≤ M_Q := by dsimp only [M_Q]; positivity
  set M_dQ : ℝ := 2 * ((m : ℝ) + 1) * M_dq
  have hMdQ_nn : 0 ≤ M_dQ := by dsimp only [M_dQ]; positivity
  set C_lin : ℝ := dfConvEvanLinConst L M_A M_q N m
  have hClin_nn : 0 ≤ C_lin := dfConvEvanLinConst_nonneg hL hMA hMq N m
  set C_l2_one : ℝ := Real.sqrt (3 * L ^ 3 * M_V ^ 2 +
    Real.sqrt (L ^ 3) * (M_V + 3 * M_dV + 12 * M_V / L) * 2) * C_core ^ ((1 : ℝ) / 4)
  have hCl2o_nn : 0 ≤ C_l2_one := by dsimp only [C_l2_one]; positivity
  set C_l2_tot : ℝ := 3 * C_l2_one
  have hCl2t_nn : 0 ≤ C_l2_tot := by dsimp only [C_l2_tot]; positivity
  set C_lap : ℝ := M_Q * Real.sqrt (2 / L) * (L ^ 2 * Real.exp L * (Real.exp L - 1) ^ 2 / 4) *
    (2 + 3 * (Real.pi / L) + (Real.pi / L) ^ 2) * (400 * Real.log B_exp)
  have hClap_nn : 0 ≤ C_lap := by dsimp only [C_lap]; positivity
  set C_dtn_pre : ℝ := (2 : ℝ) ^ (2 * m + 2) * L ^ (m + 2)
  have hCdtnp_nn : 0 ≤ C_dtn_pre := by dsimp only [C_dtn_pre]; positivity
  set C_sub_pre : ℝ := 24 * (2 : ℝ) ^ (2 * m + 2) * (Real.pi / L) * Real.sqrt (L ^ 3) *
    ((m : ℝ) + 1)
  have hCsubp_nn : 0 ≤ C_sub_pre := by dsimp only [C_sub_pre]; positivity
  set C_tail_pre : ℝ := (2 : ℝ) ^ (2 * m + 12) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
    (M_Q + L * M_dQ) * ((m : ℝ) + 1)
  have hCtailp_nn : 0 ≤ C_tail_pre := by
    have hsum_nn : 0 ≤ M_Q + L * M_dQ := by positivity
    dsimp only [C_tail_pre]; positivity
  set C_mom_pre : ℝ := (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) *
    (C_dtn_pre * C_lin * C_dtn_q + C_sub_pre * C_l2_tot * 50 + C_tail_pre * C_tail_q)
  have hCmomp_nn : 0 ≤ C_mom_pre := by
    have hinner : 0 ≤ C_dtn_pre * C_lin * C_dtn_q + C_sub_pre * C_l2_tot * 50 +
        C_tail_pre * C_tail_q := by positivity
    dsimp only [C_mom_pre]; positivity
  set C_low : ℝ := C_lap + C_mom_pre
  have hClow_nn : 0 ≤ C_low := add_nonneg hClap_nn hCmomp_nn
  set C_qcore : ℝ := C_low + (2 * L / Real.pi) * M_Q * Real.sqrt (L ^ 3) + 1
  have hCqcore_pos : 0 < C_qcore := by
    have h1 : 0 ≤ (2 * L / Real.pi) * M_Q * Real.sqrt (L ^ 3) := by positivity
    dsimp only [C_qcore]; linarith only [hClow_nn, h1]
  set C_triv : ℝ := (2 * M_q) * Real.sqrt (L ^ 3) * T₀_q ^ ((1 : ℝ) / 5)
  set C : ℝ := max C_qcore C_triv + 1
  have hC_pos : 0 < C := by
    have h1 : C_qcore ≤ max C_qcore C_triv := le_max_left _ _
    dsimp only [C]; linarith only [hCqcore_pos, h1]
  refine ⟨C, hC_pos, ?_⟩
  intro k δ hk hδ_pos hδ_le A B hA_c hA_b hB_c hB_b hAm_cd hBm_cd hdAm hdBm
    q p hq_c hq_b hp_c hp_b hqm_cd hpm_cd hdqm hdpm heqA heqq hDtN φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hk_nn : 0 ≤ k := hk.1.le
  set T : ℝ := Real.log (Real.log (1 / δ))
  set T_q : ℝ := Real.log T
  have hT_gt1 : 1 < T := dfc_log_log_gt_one hδ_pos hδ_le
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hTq_pos : 0 < T_q := dfc_log_log_log_pos hδ_pos hδ_le
  have h1k_ge1 : (1 : ℝ) ≤ (1 + k) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow (by linarith only [hk.1]) (by positivity)
  by_cases hreg : T₀_q ≤ T_q ∧ k ≤ T_q
  · have hTq_ge1 : 1 ≤ T_q := le_trans hT0q_ge1 hreg.1
    have hTq15_ge1 : (1 : ℝ) ≤ T_q ^ ((1 : ℝ) / 5) := Real.one_le_rpow hTq_ge1 (by positivity)
    set a_N : ℝ := 4 * Real.pi * ((m : ℝ) + 1) + 1
    set K_q : ℕ := Nat.floor (T_q / (200 * Real.log B_exp))
    set M_qcut : ℕ := Nat.floor (T_q ^ ((1 : ℝ) / 5))
    set N_q : ℕ := Nat.floor (T ^ ((1 : ℝ) / 40))
    obtain ⟨hT_s1, hk_T, hCcore_le1, hKq2, hMq1, hMq_le, hMq_ge, hKq_ge, hBeKq, hL2_sub,
      hPQ, hDtN_exp⟩ := hparams hk_nn hδ_pos hδ_le hreg.1 hreg.2
    set V : Fin 3 → R3 → ℝ := fun j x => A m x j - B m x j
    set Q_r : R3 → ℝ := fun x => ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x)
    have hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (V j) := fun j => (hAm_cd j).sub (hBm_cd j)
    have hQ_cd : ContDiff ℝ 1 Q_r := contDiff_const.mul (hqm_cd.sub hpm_cd)
    have hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |V j x| ≤ M_V := fun j x hx => by
      have ha : |A m x j| ≤ M_A :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A m x) j) (hA_b m hm x hx)
      have hb : |B m x j| ≤ M_A :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B m x) j) (hB_b m hm x hx)
      dsimp only [V, M_V]; exact (abs_sub_le _ 0 _).trans (by simp; linarith only [ha, hb])
    have hdV_b : ∀ j l : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 l (V j) x| ≤ M_dV :=
      fun j l x hx => by
        have hsub : dirDerivR b3 l (V j) x =
            dirDerivR b3 l (fun y => A m y j) x - dirDerivR b3 l (fun y => B m y j) x := by
          unfold dirDerivR
          have hVeq : V j = (fun y => A m y j) - (fun y => B m y j) := rfl
          rw [hVeq, fderiv_sub ((hAm_cd j).differentiable (by norm_num) x)
            ((hBm_cd j).differentiable (by norm_num) x), sub_apply]
        rw [hsub]; dsimp only [M_dV]
        exact (abs_sub_le _ 0 _).trans (by simp; linarith only [hdAm j l x hx, hdBm j l x hx])
    have hQ_b : ∀ x ∈ closedBox3 L, |Q_r x| ≤ M_Q := fun x hx => by
      dsimp only [Q_r, M_Q]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hdiff : |q (m + 1) x - p (m + 1) x| ≤ 2 * M_q :=
        (abs_sub_le _ 0 _).trans (by simp; linarith only [hq_b m hm x hx, hp_b m hm x hx])
      exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
    have hdQ_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j Q_r x| ≤ M_dQ := fun j x hx => by
      have hdd : dirDerivR b3 j Q_r x =
          ((m : ℝ) + 1) * (dirDerivR b3 j (q (m + 1)) x - dirDerivR b3 j (p (m + 1)) x) := by
        unfold dirDerivR
        have h1 : fderiv ℝ Q_r x =
          ((m : ℝ) + 1) • fderiv ℝ (fun y => q (m + 1) y - p (m + 1) y) x :=
          fderiv_const_mul ((hqm_cd.sub hpm_cd).differentiable (by norm_num) x) _
        have hqeq : (fun y => q (m + 1) y - p (m + 1) y) = q (m + 1) - p (m + 1) := rfl
        rw [h1, hqeq, smul_apply, smul_eq_mul,
          fderiv_sub (hqm_cd.differentiable (by norm_num) x)
            (hpm_cd.differentiable (by norm_num) x), sub_apply]
      rw [hdd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hdiff : |dirDerivR b3 j (q (m + 1)) x - dirDerivR b3 j (p (m + 1)) x| ≤ 2 * M_dq :=
        (abs_sub_le _ 0 _).trans (by simp; linarith only [hdqm j x hx, hdpm j x hx])
      dsimp only [M_dQ]
      exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
    -- Stage-1 H⁻¹ → L² bound on `V`
    have hL2_V : (∑ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2)) ≤
        C_l2_tot * T ^ (-(1 : ℝ) / 20) := by
      have hcomp : ∀ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2) ≤
          C_l2_one * T ^ (-(1 : ℝ) / 20) := fun d => by
        have hdual : ∀ {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ), VanishesBoxBdryR L ψ →
            |∫ x in boxSetND b3 L, V d x * ψ x| ≤
              (C_core / T ^ ((1 : ℝ) / 5)) * ‖embH1 L hL ψ hψ‖ := fun hψ hψ_b =>
          hcore hk hδ_pos hδ_le hT_s1 hk_T hA_c hA_b hB_c hB_b hAm_cd hBm_cd hdAm hdBm
            hq_c hq_b hp_c hp_b heqA heqq hDtN d hψ hψ_b
        have hl2 := l2_norm_le_of_h1_dual_bound hL hMV_nn hMdV_nn
          (by positivity : 0 < C_core / T ^ ((1 : ℝ) / 5)) hCcore_le1
          (hV_cd d) (hV_b d) (hdV_b d) hdual
        refine hl2.trans_eq ?_
        rw [Real.div_rpow hCcore_pos.le (Real.rpow_pos_of_pos hT_pos _).le,
          ← Real.rpow_mul hT_pos.le, show ((1 : ℝ) / 5) * ((1 : ℝ) / 4) = (1 : ℝ) / 20 by norm_num,
          show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring, Real.rpow_neg hT_pos.le, ← div_eq_mul_inv]
        dsimp only [C_l2_one]; ring
      calc (∑ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2))
          ≤ ∑ _d : Fin 3, C_l2_one * T ^ (-(1 : ℝ) / 20) :=
            Finset.sum_le_sum fun d _ => hcomp d
        _ = C_l2_tot * T ^ (-(1 : ℝ) / 20) := by dsimp only [C_l2_tot]; simp [mul_assoc]
    set c_m : Bool := decide (m % 2 = 0)
    set E_dtn : ℝ := C_lin * (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_q : ℝ)) *
      δ ^ (1 / ((m : ℝ) + 2))
    have hEdtn_nn : 0 ≤ E_dtn := by positivity
    have hBeKq_pos : 0 < B_exp ^ K_q := pow_pos (by linarith only [hBe_gt1]) K_q
    set η : ℝ := C_dtn_pre * E_dtn +
      C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) +
      C_tail_pre * (C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q))
    have hη_nn : 0 ≤ η := by positivity
    have hη_BeK : η * B_exp ^ K_q ≤
        (C_dtn_pre * C_lin * C_dtn_q + C_sub_pre * C_l2_tot * 50 + C_tail_pre * C_tail_q) /
          T_q ^ ((3 : ℝ) / 5) := by
      have ht1 : C_dtn_pre * E_dtn * B_exp ^ K_q ≤
          C_dtn_pre * C_lin * C_dtn_q / T_q ^ ((3 : ℝ) / 5) := by
        dsimp only [E_dtn]
        rw [show C_dtn_pre * (C_lin * (1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_q : ℝ)) *
            δ ^ (1 / ((m : ℝ) + 2))) * B_exp ^ K_q =
          (C_dtn_pre * C_lin) * ((1 + k) ^ (2 * (m + 1)) * Real.exp (a_N * (N_q : ℝ)) *
            δ ^ (1 / ((m : ℝ) + 2)) * B_exp ^ K_q) by ring]
        exact (mul_le_mul_of_nonneg_left hDtN_exp (by positivity)).trans_eq (by ring)
      have ht2 : C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) * B_exp ^ K_q ≤
          C_sub_pre * C_l2_tot * 50 / T_q ^ ((3 : ℝ) / 5) := by
        rw [show C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) * B_exp ^ K_q =
          (C_sub_pre * C_l2_tot) * ((N_q : ℝ) * T ^ (-(1 : ℝ) / 20) * B_exp ^ K_q) by ring]
        exact (mul_le_mul_of_nonneg_left hL2_sub (by positivity)).trans_eq (by ring)
      have ht3 : C_tail_pre * (C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q)) * B_exp ^ K_q =
          C_tail_pre * C_tail_q / T_q ^ ((3 : ℝ) / 5) := by
        field_simp [hBeKq_pos.ne', (Real.rpow_pos_of_pos hTq_pos _).ne']
      dsimp only [η]
      linarith only [ht1, ht2, ht3,
        show (C_dtn_pre * E_dtn +
            C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) +
            C_tail_pre * (C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q))) * B_exp ^ K_q =
          C_dtn_pre * E_dtn * B_exp ^ K_q +
          C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) * B_exp ^ K_q +
          C_tail_pre * (C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q)) * B_exp ^ K_q by ring,
        show (C_dtn_pre * C_lin * C_dtn_q + C_sub_pre * C_l2_tot * 50 + C_tail_pre * C_tail_q) /
            T_q ^ ((3 : ℝ) / 5) =
          C_dtn_pre * C_lin * C_dtn_q / T_q ^ ((3 : ℝ) / 5) +
          C_sub_pre * C_l2_tot * 50 / T_q ^ ((3 : ℝ) / 5) +
          C_tail_pre * C_tail_q / T_q ^ ((3 : ℝ) / 5) by ring]
    have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_qcut) →
        |mixBasisCoeff L ![false, c_m, c_m] Q_r n| ≤ C_low / T_q ^ ((3 : ℝ) / 5) := by
      intro n hn
      set P : ℕ := if c_m then n 1 else n 1 + 1
      set Q : ℕ := if c_m then n 2 else n 2 + 1
      have hP_le : P ≤ M_qcut := by have := hn 1; dsimp only [P]; split_ifs <;> omega
      have hQ_le : Q ≤ M_qcut := by have := hn 2; dsimp only [Q]; split_ifs <;> omega
      have hmom : ∀ n_lap : ℕ, n_lap ≤ K_q →
          |evanRawMom L Q_r c_m c_m P Q n_lap| ≤ η * Real.exp (((n_lap : ℝ) + 2) * L) := by
        intro n_lap hnlap
        obtain ⟨hN_lo, hN_k, hN_rate, hU_tail⟩ := hPQ P Q n_lap hP_le hQ_le hnlap
        have hIb := evanRot_DtN_eval_bound hL hk hMA hMq hδ_pos hδ_le1 hm hN_lo hN_k
          hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN 0
        have hrm := evanRot_reaction_moment_C1 (M_Q := M_Q) (M_dQ := M_dQ) (E_dtn := E_dtn)
          hL hk_nn hMQ_nn hMdQ_nn hEdtn_nn hm1 hN_lo hN_k hN_rate
          (fun j => (hV_cd j).continuous) hQ_cd hQ_b hdQ_b hIb
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((n_lap : ℝ) + 2) * L) :=
          Real.one_le_exp (by positivity)
        have hU_div : (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) +
          1) ^ 2 /
            Real.sqrt (N_q : ℝ) ≤ C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hTq_pos _)).mp hU_tail
          have h2 : (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 /
              Real.sqrt (N_q : ℝ) * (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q) =
            (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 *
              B_exp ^ K_q / Real.sqrt (N_q : ℝ) * T_q ^ ((3 : ℝ) / 5) := by ring
          rw [h2]; exact h1
        refine hrm.trans ?_
        have ha : C_dtn_pre * E_dtn ≤ C_dtn_pre * E_dtn * Real.exp (((n_lap : ℝ) + 2) * L) :=
          le_mul_of_one_le_right (by positivity) hexp_ge1
        have hb : C_sub_pre * (N_q : ℝ) *
              (∑ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2)) ≤
            C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left hL2_V (by positivity)
        have hc : C_tail_pre *
              ((evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 /
                Real.sqrt (N_q : ℝ)) ≤
            C_tail_pre * (C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q)) :=
          mul_le_mul_of_nonneg_left hU_div (by positivity)
        have hrew : ((2 : ℝ) ^ (2 * m + 2) * L ^ (m + 2)) * E_dtn +
            Real.exp (((n_lap : ℝ) + 2) * L) *
              (24 * (2 : ℝ) ^ (2 * m + 2) * (Real.pi / L) * Real.sqrt (L ^ 3) *
                ((m : ℝ) + 1) * (N_q : ℝ) *
                (∑ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2)) +
               (2 : ℝ) ^ (2 * m + 12) * L ^ 2 * (1 + L) * (1 + 1 / Real.pi) *
                (M_Q + L * M_dQ) * ((m : ℝ) + 1) *
                (evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 /
                Real.sqrt (N_q : ℝ)) =
            C_dtn_pre * E_dtn + Real.exp (((n_lap : ℝ) + 2) * L) *
              (C_sub_pre * (N_q : ℝ) *
                (∑ d : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V d x ^ 2)) +
               C_tail_pre *
                ((evanRotTargetC 0 m L P Q n_lap + k * L / Real.pi + (P : ℝ) + (Q : ℝ) + 1) ^ 2 /
                  Real.sqrt (N_q : ℝ))) := by
          dsimp only [C_dtn_pre, C_sub_pre, C_tail_pre]; ring
        rw [hrew]
        have hbc := mul_le_mul_of_nonneg_left (add_le_add hb hc) (Real.exp_pos (((n_lap : ℝ) +
          2) * L)).le
        have hrew2 : η * Real.exp (((n_lap : ℝ) + 2) * L) =
            C_dtn_pre * E_dtn * Real.exp (((n_lap : ℝ) + 2) * L) +
            Real.exp (((n_lap : ℝ) + 2) * L) *
              (C_sub_pre * (N_q : ℝ) * (C_l2_tot * T ^ (-(1 : ℝ) / 20)) +
               C_tail_pre * (C_tail_q / (T_q ^ ((3 : ℝ) / 5) * B_exp ^ K_q))) := by
          dsimp only [η]; ring
        linarith only [ha, hbc, hrew2]
      have hmom_pre : (2 / L) * Real.sqrt (2 / L) * Real.exp (2 * L) * (η * B_exp ^ K_q) ≤
          C_mom_pre / T_q ^ ((3 : ℝ) / 5) := by
        refine (mul_le_mul_of_nonneg_left hη_BeK (by positivity)).trans_eq ?_
        dsimp only [C_mom_pre]; ring
      exact dfc_evan_low_coeff_bound (c₁ := c_m) (c₂ := c_m) (c_K := 400) hL hMQ_nn hη_nn
        hTq_pos hTq_ge1 (by norm_num) rfl hlogBe_pos hKq2 hKq_ge hMq_le rfl hmom_pre rfl
        hQ_cd.continuous hQ_b (hn 0) hmom
    have hbox := abs_boxIntegral_le_of_mixBasisCoeff_bound (M_W := M_Q)
      (E_low := C_low / T_q ^ ((3 : ℝ) / 5)) hL hMQ_nn
      (div_nonneg hClow_nn (Real.rpow_pos_of_pos hTq_pos _).le) ![false, c_m, c_m]
      hQ_cd.continuous hQ_b M_qcut hMq1 hlow hφ hφ_bdry
    -- Drop the `(m + 1) ≥ 1` factor from `Q_r = (m + 1) * (q (m + 1) - p (m + 1))`
    have hQr_pull : |∫ x in boxSetND b3 L, (q (m + 1) x - p (m + 1) x) * φ x| ≤
        |∫ x in boxSetND b3 L, Q_r x * φ x| := by
      have heq : (∫ x in boxSetND b3 L, Q_r x * φ x) =
          ((m : ℝ) + 1) * ∫ x in boxSetND b3 L, (q (m + 1) x - p (m + 1) x) * φ x := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        dsimp only [Q_r]; ring
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) m])
    refine (hQr_pull.trans hbox).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hcomb : C_low / T_q ^ ((3 : ℝ) / 5) * Real.sqrt ((M_qcut : ℝ) ^ 3) +
        L / (Real.pi * (M_qcut : ℝ)) * M_Q * Real.sqrt (L ^ 3) ≤
        C_qcore / T_q ^ ((1 : ℝ) / 5) :=
      dfc_evan_core_box_combine hL hMQ_nn hClow_nn hTq_pos hTq_ge1 hMq_ge hMq_le
    have hC_ge : C_qcore ≤ C * (1 + k) ^ ((1 : ℝ) / 5) := by
      have h1 : C_qcore ≤ C := le_trans (le_max_left _ _) (by dsimp only [C]; linarith only)
      exact h1.trans (le_mul_of_one_le_right hC_pos.le h1k_ge1)
    exact hcomb.trans (div_le_div_of_nonneg_right hC_ge (Real.rpow_pos_of_pos hTq_pos _).le)
  · -- Fallback regime: `T_q < T₀_q ∨ T_q < k`
    have hq_b_diff : ∀ x ∈ closedBox3 L, |q (m + 1) x - p (m + 1) x| ≤ 2 * M_q := fun x hx =>
      (abs_sub_le _ 0 _).trans (by simp; linarith only [hq_b m hm x hx, hp_b m hm x hx])
    have htr := dfc_trivial_h1_dual_bound hL (by positivity)
      ((hq_c m hm).sub (hp_c m hm)) hq_b_diff hφ
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hC_ge : C_triv ≤ C := le_trans (le_max_right _ _) (by dsimp only [C]; linarith only)
    exact dfc_evan_fallback_ratio hL hMq hTq_pos hT0q_ge1 hk.1 hreg hC_ge

/-- **Headline Theorem 3:** 100% unweighted, 100% gauge-free uniform low-to-high frequency
hybrid increasing stability
`C₁ (1 + k)⁷ δ^{1/3} + C₃ / (k^{1/5} + (log log(1/δ))^{1/5})`
for ALL 3 components `(A₁ - B₁)_d` (`d : Fin 3`), ALL spectral-gap `k ≥ π / L`, and ALL
`0 < δ ≤ 1/27` from disjoint opposite-face (`F_+ × F_-`) weak-`H¹` DtN data. -/
theorem disjointFace_nonlinear_convection_helmholtz_hybrid_increasing_stability_3D
    {L M_A M_d M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMd : 0 ≤ M_d) (hMq : 0 ≤ M_q)
    {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k) (hk_lo : Real.pi / L ≤ k)
        (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27)
        {A B : ℕ → R3 → R3}
        (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
        (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
        (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
        (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
        (hA1_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => A 1 x d))
        (hB1_cd : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => B 1 x d))
        (hdA1 : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => A 1 y d) x| ≤ M_d)
        (hdB1 : ∀ d j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => B 1 y d) x| ≤ M_d)
        {q p : ℕ → R3 → ℝ}
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
        (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
          |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
        (d : Fin 3) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (A 1 x d - B 1 x d) * φ x| ≤
          (C₁ * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) +
            C₃ / (k ^ ((1 : ℝ) / 5) + (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5))) *
            ‖embH1 L hL φ hφ‖ := by
  have hm1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  obtain ⟨C₁, C₂, hC1_pos, hC2_pos, hprop⟩ :=
    disjointFace_nonlinear_convection_helmholtz_propagating_increasing_stability_3D
      hL hMA hMd hMq hN1
  obtain ⟨T₀, C_core, hT0_ge1, hCcore_pos, hcore⟩ :=
    disjointFace_convection_evanescent_core_3D hL hMA hMd hMq hm1
  set C_triv : ℝ := (2 * M_A) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5)
  set C₃ : ℝ := max (2 * C₂) (max (2 * C_core) (2 * C_triv)) + 1
  refine ⟨C₁, C₃, hC1_pos, by positivity, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le A B hA_c hA_b hB_c hB_b hA1_cd hB1_cd hdA1 hdB1
    q p hq_c hq_b hp_c hp_b hDtN d φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk_lo
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_pos : 0 < T := lt_trans zero_lt_one (dfc_log_log_gt_one hδ_pos hδ_le)
  have hden_pos : 0 < k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5) := by positivity
  have h1st_nn : 0 ≤ C₁ * (1 + k) ^ 7 * δ ^ ((1 : ℝ) / 3) := by positivity
  by_cases hTk : T ≤ k
  · -- Propagating regime (`T ≤ k`): `k^{1/5} + T^{1/5} ≤ 2 k^{1/5}`
    have hb := hprop hk hk_lo hδ_pos hδ_le1 hA_c hA_b hB_c hB_b hA1_cd hB1_cd hdA1 hdB1
      hq_c hq_b hp_c hp_b hDtN d hφ hφ_bdry
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hT15_le : T ^ ((1 : ℝ) / 5) ≤ k ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hT_pos.le hTk (by positivity)
    have hinv : k ^ (-(1 : ℝ) / 5) ≤ 2 / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
      rw [show -(1 : ℝ) / 5 = -((1 : ℝ) / 5) by ring, Real.rpow_neg hk_pos.le,
        inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _) hden_pos]
      linarith
    have hC3_ge : 2 * C₂ ≤ C₃ := le_trans (le_max_left _ _) (by linarith)
    have hterm2 : C₂ * k ^ (-(1 : ℝ) / 5) ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
      refine (mul_le_mul_of_nonneg_left hinv hC2_pos.le).trans ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith only [hC3_ge]) hden_pos.le
    linarith
  · -- Evanescent regime (`k < T`): `k^{1/5} + T^{1/5} ≤ 2 T^{1/5}`
    push Not at hTk
    have hk15_le : k ^ ((1 : ℝ) / 5) ≤ T ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hk_pos.le hTk.le (by positivity)
    have hinvT : 1 / T ^ ((1 : ℝ) / 5) ≤ 2 / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) hden_pos]; linarith
    by_cases hT0 : T₀ ≤ T
    · have heqA_vac : ∀ j, 1 ≤ j → j < 1 → ∀ x ∈ closedBox3 L, A j x = B j x :=
        fun _ h1 h2 => by omega
      have heqq_vac : ∀ j, 1 ≤ j → j < 1 → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x :=
        fun _ h1 h2 => by omega
      have hb := hcore hk hδ_pos hδ_le hT0 hTk.le hA_c hA_b hB_c hB_b hA1_cd hB1_cd hdA1 hdB1
        hq_c hq_b hp_c hp_b heqA_vac heqq_vac hDtN d hφ hφ_bdry
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hC3_ge : 2 * C_core ≤ C₃ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
      have h2 : C_core / T ^ ((1 : ℝ) / 5) ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        calc C_core / T ^ ((1 : ℝ) / 5) = C_core * (1 / T ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C_core * (2 / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))) :=
              mul_le_mul_of_nonneg_left hinvT hCcore_pos.le
          _ = (2 * C_core) / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) :=
              div_le_div_of_nonneg_right hC3_ge hden_pos.le
      linarith
    · push Not at hT0
      have hV_b : ∀ x ∈ closedBox3 L, |A 1 x d - B 1 x d| ≤ 2 * M_A := fun x hx => by
        have ha : |A 1 x d| ≤ M_A :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A 1 x) d) (hA_b 1 hm1 x
                         hx)
        have hb : |B 1 x d| ≤ M_A :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B 1 x) d) (hB_b 1 hm1 x
                         hx)
        exact (abs_sub_le _ 0 _).trans (by simp; linarith)
      have htr := dfc_trivial_h1_dual_bound hL (by positivity)
        ((hA1_cd d).continuous.sub (hB1_cd d).continuous) hV_b hφ
      refine htr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hT15_le_T0 : T ^ ((1 : ℝ) / 5) ≤ T₀ ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow hT_pos.le hT0.le (by positivity)
      have hC3_ge : 2 * C_triv ≤ C₃ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
      have h2 : 2 * M_A * Real.sqrt (L ^ 3) ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        calc 2 * M_A * Real.sqrt (L ^ 3)
            ≤ 2 * M_A * Real.sqrt (L ^ 3) * (T₀ ^ ((1 : ℝ) / 5) / T ^ ((1 : ℝ) / 5)) :=
              le_mul_of_one_le_right (by positivity)
                ((one_le_div (Real.rpow_pos_of_pos hT_pos _)).mpr hT15_le_T0)
          _ = C_triv * (1 / T ^ ((1 : ℝ) / 5)) := by dsimp only [C_triv]; ring
          _ ≤ C_triv * (2 / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))) :=
              mul_le_mul_of_nonneg_left hinvT (by positivity)
          _ = (2 * C_triv) / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) :=
              div_le_div_of_nonneg_right hC3_ge hden_pos.le
      linarith

/-- **Headline Theorem 4:** **Zero-`C¹`** (`Continuous` coefficients only!) simultaneous
inductive gauge-free uniqueness of EVERY convection vector field `A_j` and EVERY reaction
potential `q_{j+1}` (`j ∈ Finset.Icc 1 N`) on `closedBox3 L` from identical disjoint
opposite-face (`F_+ × F_-`) weak-`H¹` DtN maps at any single spectral-gap wavenumber `k > 0`. -/
theorem disjointFace_nonlinear_convection_helmholtz_simultaneous_uniqueness_3D
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) {N : ℕ}
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L,
      A j x = B j x ∧ q (j + 1) x = p (j + 1) x := by
  have hk_nn : 0 ≤ k := hk.1.le
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x := fun j hj1 hjm x hx =>
      (ih j hjm (Finset.mem_Icc.mpr ⟨hj1, le_trans hjm.le hmN⟩) x hx).1
    have heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x :=
      fun j hj1 hjm x hx =>
        (ih j hjm (Finset.mem_Icc.mpr ⟨hj1, le_trans hjm.le hmN⟩) x hx).2
    set V : Fin 3 → R3 → ℝ := fun d x => A m x d - B m x d
    set Q_r : R3 → ℝ := fun x => ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x)
    have hV_c : ∀ d : Fin 3, Continuous (V d) := fun d =>
      ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (hA_c m hm)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp (hB_c m hm))
    have hQ_c : Continuous Q_r := continuous_const.mul ((hq_c m hm).sub (hp_c m hm))
    -- Step 1: Every rotated-pair evanescent multilinear integral vanishes identically
    have hI_zero : ∀ (P Q n_lap : ℕ) (dir : Fin 3) (N_idx : ℕ),
        let D := Nat.floor (Real.sqrt (evanRotTargetC dir m L P Q n_lap * (N_idx : ℝ)))
        let A_m := evanRotA dir m N_idx D
        let B_m := evanRotB dir m N_idx D
        let As := evanRotAs dir m N_idx D P
        let Bs := evanRotBs dir m N_idx D Q
        let gs : Fin (m + 1) → R3 → ℝ := fun i => topFaceHelmEvan L k (A_m i - 1) (B_m i - 1)
        let h : R3 → ℝ := botFaceHelmEvan L k (As - 1) (Bs - 1)
        (∀ i : Fin (m + 1), k ^ 2 ≤ wgTransFreq L (A_m i - 1) (B_m i - 1) ^ 2) →
        k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 →
        ∫ x in boxSetND b3 L, h x *
          ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
              (V 0 x * gradR3 (gs i) x 0 + V 1 x * gradR3 (gs i) x 1 +
                V 2 x * gradR3 (gs i) x 2)) +
            Q_r x * ∏ j : Fin (m + 1), gs j x) = 0 := by
      intro P Q n_lap dir N_idx D A_m B_m As Bs gs h hev_g hev_h
      have hz := dfConvHelm_multilinear_zero_of_equal_DtN hL hk hMA hMq hm
        hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
        gs (fun i => contDiff_topFaceHelmEvan L k (A_m i - 1) (B_m i - 1))
        (fun i => topFaceHelmEvan_vanishesOffTopFace hL (A_m i - 1) (B_m i - 1))
        (fun i x _ => helmOpR_topFaceHelmEvan_eq_zero (hev_g i) x)
        h (contDiff_botFaceHelmEvan L k (As - 1) (Bs - 1))
        (botFaceHelmEvan_vanishesOffBotFace hL (As - 1) (Bs - 1))
        (fun x _ => helmOpR_botFaceHelmEvan_eq_zero hev_h x)
      rw [← hz]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, PiLp.sub_apply, V]; ring
    -- Step 2: Zero-C¹ convection moment vanishing → `V d = 0` on `closedBox3 L` → `A m = B m`
    set c_m : Bool := decide (m % 2 = 0)
    have hV_mom_zero : ∀ P Q n_lap : ℕ,
        evanRawMom L (V 0) c_m c_m P Q n_lap = 0 ∧
        evanRawMom L (V 1) (!c_m) c_m P Q n_lap = 0 ∧
        evanRawMom L (V 2) c_m (!c_m) P Q n_lap = 0 := fun P Q n_lap =>
      evanRot_conv_moments_zero_C0 hL hk_nn hm1 hV_c hQ_c (hI_zero P Q n_lap)
    have hV0_zero := dfc_eq_zero_on_closedBox3_of_evanRawMom_zero hL c_m c_m (hV_c 0)
      fun P Q n => (hV_mom_zero P Q n).1
    have hV1_zero := dfc_eq_zero_on_closedBox3_of_evanRawMom_zero hL (!c_m) c_m (hV_c 1)
      fun P Q n => (hV_mom_zero P Q n).2.1
    have hV2_zero := dfc_eq_zero_on_closedBox3_of_evanRawMom_zero hL c_m (!c_m) (hV_c 2)
      fun P Q n => (hV_mom_zero P Q n).2.2
    have hAm_eq : ∀ x ∈ closedBox3 L, A m x = B m x := fun x hx => by
      ext d
      fin_cases d
      · exact sub_eq_zero.mp (hV0_zero x hx)
      · exact sub_eq_zero.mp (hV1_zero x hx)
      · exact sub_eq_zero.mp (hV2_zero x hx)
    -- Step 3: With `V = 0` on `closedBox3 L`, Stage-2 zero-C¹ reaction moment vanishing → `q = p`
    have hQ_mom_zero : ∀ P Q n_lap : ℕ, evanRawMom L Q_r c_m c_m P Q n_lap = 0 :=
      fun P Q n_lap => by
      refine evanRot_reaction_moment_zero_C0 hL hk_nn hm1 hQ_c fun N_idx hev_g hev_h => ?_
      have h0 := hI_zero P Q n_lap 0 N_idx hev_g hev_h
      rw [← h0]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
      have hx_cl := dfh_boxSetND_subset_closedBox3 hx
      have hv0 := hV0_zero x hx_cl
      have hv1 := hV1_zero x hx_cl
      have hv2 := hV2_zero x hx_cl
      simp [hv0, hv1, hv2]
    have hQr_zero := dfc_eq_zero_on_closedBox3_of_evanRawMom_zero hL c_m c_m hQ_c hQ_mom_zero
    have hqm_eq : ∀ x ∈ closedBox3 L, q (m + 1) x = p (m + 1) x := fun x hx => by
      have h0 : ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) = 0 := hQr_zero x hx
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hm_ne)
    exact fun x hx => ⟨hAm_eq x hx, hqm_eq x hx⟩

/-- **Headline Theorem 5:** Concrete non-vacuous gauge-breaking witness on `Q_1` for EVERY
`M ≥ 1` (`k_M = halfIntWavenumber 1 M ≥ π √M`): `A₁ = gaugeWitnessVec = ∇(gaugeWitnessPot)`
(compactly supported pure gradient field in `(-1/4, 1/4)³`) vs `B₁ = 0`, `q₂ = p₂ = 0`,
having a realizable weak-`H¹` solution + full weak-`H¹` uniqueness AND strictly distinct
disjoint opposite-face (`F_+ × F_-`) weak-`H¹` DtN maps (`VanishesOffTopFace 1 g` and
`VanishesOffBotFace 1 h`). -/
theorem concrete_disjointFace_nonlinear_convection_helmholtz_witness_3D {M : ℕ} (hM : 1 ≤ M) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let A : ℕ → R3 → R3 := fun j => if j = 1 then gaugeWitnessVec else 0
    let B_f : ℕ → R3 → R3 := fun _ _ => 0
    let q : ℕ → R3 → ℝ := fun _ _ => 0
    let hA_c : ∀ j ∈ Finset.Icc 1 1, Continuous (A j) := fun j hj => by
      have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
      subst hj1; simpa [A] using continuous_gaugeWitnessVec
    let hB_c : ∀ j ∈ Finset.Icc 1 1, Continuous (B_f j) := fun _ _ => continuous_const
    let hq_c : ∀ j ∈ Finset.Icc 1 1, Continuous (q (j + 1)) := fun _ _ => continuous_const
    let hq_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, |q (j + 1) x| ≤ 0 := fun _ _ _ _ => by
      simp [q]
    let hcg : ContDiff ℝ 2 (cornerSqTrace 1) := (contDiff_cornerSqTrace 1).of_le (by simp)
    Real.pi / 1 ≤ k ∧
    (∀ x, (∃ d : Fin 3, 1 / 4 ≤ |x d|) → gaugeWitnessPot x = 0) ∧
    A 1 0 ≠ B_f 1 0 ∧
    ∃ (M_A : ℝ) (hMA : 0 ≤ M_A)
      (hA_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, ‖A j x‖ ≤ M_A)
      (hB_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, ‖B_f j x‖ ≤ M_A),
      (∃ (c : ℝ) (_hc : 0 < c)
          (hsm : helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x)
            (contDiff_const.mul hcg) ≤ convHelmRadius 1 M_A 0 1 k),
        let uH := weakConvHelmSolH1 hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b
          (contDiff_const.mul hcg) hsm
        let fS := weakConvHelmSolF hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b
          (contDiff_const.mul hcg) hsm
        (uH - embH1 1 hL (fun x => c * cornerSqTrace 1 x)
          ((contDiff_const.mul hcg).of_le (by norm_num)) ∈ H10Box3 1 hL) ∧
        (∀ φ : H10Box3 1 hL,
          ⟪h1GradLp 1 uH, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 uH, h1ValLp 1 φ.1⟫_ℝ -
            ⟪fS, h1ValLp 1 φ.1⟫_ℝ = 0) ∧
        (∀ w : H1Box3 1, ∀ wC : R3 → ℝ, ∀ hwC : Continuous wC,
          h1ValLp 1 w = (memLp_two_μBox3_of_continuous 1 hwC).toLp wC →
          w - embH1 1 hL (fun x => c * cornerSqTrace 1 x)
            ((contDiff_const.mul hcg).of_le (by norm_num)) ∈ H10Box3 1 hL →
          (∀ x ∈ closedBox3 1,
            |wC x| ≤ 2 * helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x)
              (contDiff_const.mul hcg)) →
          ‖h1GradLp 1 w‖ ≤ 2 * helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x)
              (contDiff_const.mul hcg) →
          (∀ φ : H10Box3 1 hL,
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪chDotLp 1 (chNonlinVec 1 A wC) (continuous_chNonlinVec hA_c hwC) (h1GradLp 1 w) +
                (memLp_two_μBox3_of_continuous 1 (continuous_chNonlinReact hq_c hwC)).toLp
                  (chNonlinReact 1 q wC), h1ValLp 1 φ.1⟫_ℝ = 0) →
          w = uH)) ∧
      (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace 1 g) (_hh_bot : VanishesOffBotFace 1 h)
          (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius 1 M_A 0 1 k),
        weakConvHelmDtN hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num))) ≠
          weakConvHelmDtN hL hk hMA le_rfl 1 hB_c hB_b hq_c hq_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk A B_f q hA_c hB_c hq_c hq_b hcg
  obtain ⟨hk_ge, hvan, hne0, M_A, hMA, hA_b, hB_b, hsol, _⟩ :=
    concrete_nonlinear_convection_helmholtz_witness_3D hM
  refine ⟨hk_ge, hvan, hne0, M_A, hMA, hA_b, hB_b, hsol, ?_⟩
  by_contra hall
  push Not at hall
  have huniq := disjointFace_nonlinear_convection_helmholtz_simultaneous_uniqueness_3D
    hL hk hMA le_rfl (N := 1) hA_c hA_b hB_c hB_b hq_c hq_b hq_c hq_b hall
  have h0_mem : (0 : R3) ∈ closedBox3 1 :=
    boxSetND_subset_closedBox3 1 (fun j => by simp [b3]; norm_num)
  exact hne0 (huniq 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) 0 h0_mem).1

end DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D
end MathlibExt.Analysis.Scattering
