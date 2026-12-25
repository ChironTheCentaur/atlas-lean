/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SemilinearCalderon3D

/-!
# Simultaneous Polynomial Semilinear Calderón Problem in 3D via Higher-Order Linearization
(Feizmohammadi–Oksanen 2020 / Lassas–Liimatainen–Lin–Salo 2021)

We prove simultaneous recovery of **all** continuous signed polynomial coefficients
`a₂, a₃, …, a_N ∈ C(closedBox3 L, ℝ)` in the 3D semilinear elliptic PDE
`-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` on the cube `Q_L = (-L/2, L/2)³` from the single
realizable weak `H¹(Q_L)` nonlinear Dirichlet-to-Neumann (DtN) map `Λ_a` restricted to
arbitrarily small `C²` boundary traces, together with optimal `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)`
stability at the first differing Taylor order `k` (unconditionally for `k = 2`).

## Main Results
1. `exists_unique_polySemilinear_fixedPoint_CB`: uniform strict Banach contraction solver
   (`K = 1/2`) in `C(closedBox3 L, ℝ)` for `-Δ u + ∑_{k=2}^N a_k u^k = 0` on small traces
   `‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N`, with `H¹(Q_L)` realization
   `weakPolySemilinearSolH1` and weak DtN map `weakPolySemilinearDtN`.
2. `weakPolySemilinearSolC_sub_bound_of_agree_lt`: inductive difference cancellation — if
   `a_j = b_j` on `closedBox3 L` for all `2 ≤ j < k`, then `‖u_a - u_b‖_∞ = O(‖u₀‖_∞^k)`,
   forcing all lower (`j < k`) and higher (`j > k`) terms in `Λ_a - Λ_b` to be `O(ε^{k+1})`.
3. `poly_semilinear_calderon_simultaneous_uniqueness_3D`: strong induction on `k = 2, …, N`
   via `k`-th inclusion-exclusion higher-order linearization and harmonic-exponential Fourier
   completeness recovers **`a_k(x) = b_k(x)` for EVERY `k ∈ [2, N]` and EVERY `x ∈ closedBox3 L`**.
4. `poly_semilinear_calderon_log_stability_3D`: optimal `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability
   at the first differing Taylor order `k` (unconditional for `k = 2`).
5. `concrete_poly_semilinear_calderon_witness_3D`: non-vacuous degree-3 (`a₂ u² + a₃ u³`)
   witness proving genuine DtN separation at BOTH quadratic and cubic orders (including
   evaluating on the corner-squared trace `r • cornerSqTrace 1`).
-/

@[expose] public section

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

namespace MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D

/-! ### Section 1: Polynomial Nonlinearity & Strict Banach Fixed-Point Solver -/

/-- Polynomial semilinear reaction term `F_a(v)(x) = ∑_{k=2}^N a_k(x) v(x)^k`. -/
def polyNonlin (N : ℕ) (a : ℕ → R3 → ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  ∑ k ∈ Finset.Icc 2 N, a k x * (v x) ^ k

lemma continuous_polyNonlin {N : ℕ} {a : ℕ → R3 → ℝ} (ha : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    {v : R3 → ℝ} (hv : Continuous v) :
    Continuous (polyNonlin N a v) := by
  unfold polyNonlin
  exact sl_cont_finset_sum _ fun k hk => (ha k hk).mul (hv.pow k)

/-- Explicit uniform small-data radius `R(L, M_a, N) = 1 / (4 (N + 1)² (G_L M_a + 1))`
guaranteeing `2 R ≤ 1/2` and contraction factor `≤ 1/2` for all polynomial degrees `N`. -/
noncomputable def polySemilinearRadius (L M_a : ℝ) (N : ℕ) : ℝ :=
  1 / (4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1))

lemma polySemilinearRadius_pos {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) :
    0 < polySemilinearRadius L M_a N := by
  unfold polySemilinearRadius
  have hG : 0 ≤ dirGreenSupConst L := dirGreenSupConst_nonneg L
  positivity

lemma polySemilinearRadius_two_mul_le_half {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) :
    2 * polySemilinearRadius L M_a N ≤ 1 / 2 := by
  unfold polySemilinearRadius
  have hG : 0 ≤ dirGreenSupConst L := dirGreenSupConst_nonneg L
  have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hden : (4 : ℝ) ≤ 4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1) := by
    nlinarith [mul_nonneg hG hMa]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma polySemilinearRadius_two_mul_le_one {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) :
    2 * polySemilinearRadius L M_a N ≤ 1 :=
  (polySemilinearRadius_two_mul_le_half hMa N).trans (by norm_num)

lemma polySemilinear_selfmap_const_le {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) :
    dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * polySemilinearRadius L M_a N) ≤ 1 / 2 := by
  unfold polySemilinearRadius
  have hG : 0 ≤ dirGreenSupConst L := dirGreenSupConst_nonneg L
  have hden_pos : 0 < 4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1) := by positivity
  have heq : dirGreenSupConst L * ((N : ℝ) + 1) * M_a *
        (2 * (1 / (4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1)))) =
      (2 * dirGreenSupConst L * ((N : ℝ) + 1) * M_a) /
        (4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1)) := by ring
  rw [heq, div_le_div_iff₀ hden_pos (by norm_num)]
  have h1 : (0 : ℝ) ≤ ((N : ℝ) + 1) := by positivity
  have h2 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hGM : 0 ≤ dirGreenSupConst L * M_a := mul_nonneg hG hMa
  nlinarith [mul_le_mul_of_nonneg_right h2 hGM]

lemma polySemilinear_contraction_const_le {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) :
    dirGreenSupConst L * ((N : ℝ) + 1) * (N : ℝ) * M_a *
      (2 * polySemilinearRadius L M_a N) ≤ 1 / 2 := by
  unfold polySemilinearRadius
  have hG : 0 ≤ dirGreenSupConst L := dirGreenSupConst_nonneg L
  have hden_pos : 0 < 4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1) := by positivity
  have heq : dirGreenSupConst L * ((N : ℝ) + 1) * (N : ℝ) * M_a *
        (2 * (1 / (4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1)))) =
      (2 * dirGreenSupConst L * ((N : ℝ) + 1) * (N : ℝ) * M_a) /
        (4 * ((N : ℝ) + 1) ^ 2 * (dirGreenSupConst L * M_a + 1)) := by ring
  rw [heq, div_le_div_iff₀ hden_pos (by norm_num)]
  have hN_le : ((N : ℝ) + 1) * (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hGM : 0 ≤ dirGreenSupConst L * M_a := mul_nonneg hG hMa
  nlinarith [mul_le_mul_of_nonneg_right hN_le hGM]

lemma card_Icc_two_le (N : ℕ) : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) + 1 := by
  have h : (Finset.Icc 2 N).card ≤ N + 1 := by rw [Nat.card_Icc]; omega
  exact_mod_cast h

lemma abs_polyNonlin_le {N : ℕ} {M_a r : ℝ} (hMa : 0 ≤ M_a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {a : ℕ → R3 → ℝ} {v : R3 → ℝ} {x : R3}
    (ha_b : ∀ k ∈ Finset.Icc 2 N, |a k x| ≤ M_a) (hv_b : |v x| ≤ r) :
    |polyNonlin N a v x| ≤ ((N : ℝ) + 1) * M_a * r ^ 2 := by
  unfold polyNonlin
  calc |∑ k ∈ Finset.Icc 2 N, a k x * (v x) ^ k|
      ≤ ∑ k ∈ Finset.Icc 2 N, |a k x * (v x) ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 2 N, M_a * r ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [abs_mul, abs_pow]
        have hpow : |v x| ^ k ≤ r ^ 2 :=
          (pow_le_pow_left₀ (abs_nonneg _) hv_b k).trans (pow_le_pow_of_le_one hr0 hr1 hk2)
        exact mul_le_mul (ha_b k hk) hpow (pow_nonneg (abs_nonneg _) k) hMa
    _ = ((Finset.Icc 2 N).card : ℝ) * (M_a * r ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * (M_a * r ^ 2) :=
        mul_le_mul_of_nonneg_right (card_Icc_two_le N) (by positivity)
    _ = ((N : ℝ) + 1) * M_a * r ^ 2 := by ring

lemma abs_polyNonlin_sub_le {N : ℕ} {M_a r : ℝ} (hMa : 0 ≤ M_a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {a : ℕ → R3 → ℝ} {v₁ v₂ : R3 → ℝ} {x : R3}
    (ha_b : ∀ k ∈ Finset.Icc 2 N, |a k x| ≤ M_a) (hv₁ : |v₁ x| ≤ r) (hv₂ : |v₂ x| ≤ r) :
    |polyNonlin N a v₁ x - polyNonlin N a v₂ x| ≤
      ((N : ℝ) + 1) * (N : ℝ) * M_a * r * |v₁ x - v₂ x| := by
  unfold polyNonlin
  rw [← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.Icc 2 N, (a k x * (v₁ x) ^ k - a k x * (v₂ x) ^ k)|
      ≤ ∑ k ∈ Finset.Icc 2 N, |a k x * (v₁ x) ^ k - a k x * (v₂ x) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 2 N, (N : ℝ) * M_a * r * |v₁ x - v₂ x| := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        rw [← mul_sub, abs_mul]
        have hdiff := abs_pow_sub_pow_le hr0 hv₁ hv₂ k
        have hpow : r ^ (k - 1) ≤ r := by
          have hk1 : 1 ≤ k - 1 := by omega
          simpa using pow_le_pow_of_le_one hr0 hr1 hk1
        have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        have hstep : |(v₁ x) ^ k - (v₂ x) ^ k| ≤ (N : ℝ) * r * |v₁ x - v₂ x| := by
          calc |(v₁ x) ^ k - (v₂ x) ^ k|
              ≤ (k : ℝ) * r ^ (k - 1) * |v₁ x - v₂ x| := hdiff
            _ ≤ (N : ℝ) * r * |v₁ x - v₂ x| := by
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact mul_le_mul hk_le hpow (pow_nonneg hr0 _) (Nat.cast_nonneg N)
        calc |a k x| * |(v₁ x) ^ k - (v₂ x) ^ k|
            ≤ M_a * ((N : ℝ) * r * |v₁ x - v₂ x|) :=
              mul_le_mul (ha_b k hk) hstep (abs_nonneg _) hMa
          _ = (N : ℝ) * M_a * r * |v₁ x - v₂ x| := by ring
    _ = ((Finset.Icc 2 N).card : ℝ) * ((N : ℝ) * M_a * r * |v₁ x - v₂ x|) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * ((N : ℝ) * M_a * r * |v₁ x - v₂ x|) :=
        mul_le_mul_of_nonneg_right (card_Icc_two_le N) (by positivity)
    _ = ((N : ℝ) + 1) * (N : ℝ) * M_a * r * |v₁ x - v₂ x| := by ring

/-- **Strict Banach Fixed-Point Existence & Uniqueness for `-Δ u + ∑_{k=2}^N a_k u^k = 0` on
`C(closedBox3 L, ℝ)`:**
For ANY `u₀ ∈ C(closedBox3 L, ℝ)` with `‖u₀‖ ≤ R = polySemilinearRadius L M_a N`, there exists a
**UNIQUE** `u ∈ C(closedBox3 L, ℝ)` with `‖u‖ ≤ 2 R` solving
`u(x) = u₀(x) - G₀(∑_{k=2}^N a_k u^k)(x)` on `closedBox3 L`! -/
theorem exists_unique_polySemilinear_fixedPoint_CB
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    (u₀ : C(closedBox3 L, ℝ)) (hu₀ : ‖u₀‖ ≤ polySemilinearRadius L M_a N) :
    ∃! u : C(closedBox3 L, ℝ),
      ‖u‖ ≤ 2 * polySemilinearRadius L M_a N ∧
      ∀ x : closedBox3 L,
        u x = u₀ x - dirichletGreenC L (polyNonlin N a (extBox3 hL u)) x.1 := by
  set R := polySemilinearRadius L M_a N
  have hR_pos : 0 < R := polySemilinearRadius_pos hMa N
  have h2R_le1 : 2 * R ≤ 1 := polySemilinearRadius_two_mul_le_one hMa N
  let B : Set C(closedBox3 L, ℝ) := Metric.closedBall 0 (2 * R)
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let Traw : C(closedBox3 L, ℝ) → C(closedBox3 L, ℝ) := fun v =>
    u₀ - dirichletGreenCB hL (polyNonlin N a (extBox3 hL v))
      (continuous_polyNonlin ha_c (continuous_extBox3 hL v))
  have hT_mem : ∀ v : B, Traw v.1 ∈ B := fun v => by
    have hv_bd : ‖v.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v.2
    have hf_bd : ∀ x ∈ closedBox3 L,
        |polyNonlin N a (extBox3 hL v.1) x| ≤ ((N : ℝ) + 1) * M_a * (2 * R) ^ 2 := fun x hx =>
      abs_polyNonlin_le hMa (by positivity) h2R_le1 (fun k hk => ha_b k hk x hx)
        ((abs_extBox3_le_norm hL v.1 x).trans hv_bd)
    have hG_bd : ‖dirichletGreenCB hL (polyNonlin N a (extBox3 hL v.1))
          (continuous_polyNonlin ha_c (continuous_extBox3 hL v.1))‖ ≤
        dirGreenSupConst L * (((N : ℝ) + 1) * M_a * (2 * R) ^ 2) :=
      norm_dirichletGreenCB_le hL (by positivity) _ hf_bd
    have hself := polySemilinear_selfmap_const_le (L := L) hMa N
    have hG_le : ‖dirichletGreenCB hL (polyNonlin N a (extBox3 hL v.1))
          (continuous_polyNonlin ha_c (continuous_extBox3 hL v.1))‖ ≤ R := by
      calc _ ≤ dirGreenSupConst L * (((N : ℝ) + 1) * M_a * (2 * R) ^ 2) := hG_bd
        _ = (dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * R)) * (2 * R) := by ring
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
        dirichletGreenCB hL
          (fun x => polyNonlin N a (extBox3 hL v₂.1) x - polyNonlin N a (extBox3 hL v₁.1) x)
          ((continuous_polyNonlin ha_c (continuous_extBox3 hL v₂.1)).sub
            (continuous_polyNonlin ha_c (continuous_extBox3 hL v₁.1))) := by
      ext x
      simp only [Traw, ContinuousMap.sub_apply, dirichletGreenCB, ContinuousMap.coe_mk]
      rw [sub_sub_sub_cancel_left, ← dirichletGreenC_sub hL
        (continuous_polyNonlin ha_c (continuous_extBox3 hL v₂.1))
        (continuous_polyNonlin ha_c (continuous_extBox3 hL v₁.1))]
    rw [hdiff_eq]
    have hf_bd : ∀ x ∈ closedBox3 L,
        |polyNonlin N a (extBox3 hL v₂.1) x - polyNonlin N a (extBox3 hL v₁.1) x| ≤
          ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖v₁.1 - v₂.1‖ := fun x hx => by
      have h1 := abs_polyNonlin_sub_le hMa (by positivity) h2R_le1 (fun k hk => ha_b k hk x hx)
        ((abs_extBox3_le_norm hL v₂.1 x).trans hv2) ((abs_extBox3_le_norm hL v₁.1 x).trans hv1)
      have hsub : |extBox3 hL v₂.1 x - extBox3 hL v₁.1 x| ≤ ‖v₁.1 - v₂.1‖ := by
        rw [extBox3_eq_on hL v₂.1 hx, extBox3_eq_on hL v₁.1 hx, abs_sub_comm]
        exact ContinuousMap.norm_coe_le_norm (v₁.1 - v₂.1) ⟨x, hx⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have hG := norm_dirichletGreenCB_le hL (by positivity)
      (f := fun x => polyNonlin N a (extBox3 hL v₂.1) x - polyNonlin N a (extBox3 hL v₁.1) x)
      ((continuous_polyNonlin ha_c (continuous_extBox3 hL v₂.1)).sub
        (continuous_polyNonlin ha_c (continuous_extBox3 hL v₁.1))) hf_bd
    have hfac := polySemilinear_contraction_const_le (L := L) hMa N
    calc ‖dirichletGreenCB hL _ _‖
        ≤ dirGreenSupConst L * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖v₁.1 - v₂.1‖) := hG
      _ = (dirGreenSupConst L * ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R)) * ‖v₁.1 - v₂.1‖ := by ring
      _ ≤ (1 / 2) * ‖v₁.1 - v₂.1‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have h0_mem : (0 : C(closedBox3 L, ℝ)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let uB : B := hcontr.fixedPoint T
  have hfp : T uB = uB := hcontr.fixedPoint_isFixedPt
  refine ⟨uB.1, ⟨mem_closedBall_zero_iff.mp uB.2, fun x => ?_⟩, ?_⟩
  · have hx := congrArg (fun (w : B) => w.1 x) hfp.symm
    simpa [T, Traw, dirichletGreenCB] using hx
  · intro w ⟨hw_bd, hw_eq⟩
    have hw_mem : w ∈ B := mem_closedBall_zero_iff.mpr hw_bd
    have hTw : T ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ := by
      apply Subtype.ext; ext x
      simpa [T, Traw, dirichletGreenCB] using (hw_eq x).symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hTw)

/-- Unique small continuous solution `u ∈ C(closedBox3 L, ℝ)` to `-Δ u + ∑_{k=2}^N a_k u^k = 0`
with boundary trace `g`. -/
noncomputable def weakPolySemilinearSolC
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N) :
    C(closedBox3 L, ℝ) :=
  (exists_unique_polySemilinear_fixedPoint_CB hL hMa N ha_c ha_b
    (weakHarmLiftCB hL g hg) hsm).choose

lemma weakPolySemilinearSolC_norm_le
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N) :
    ‖weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm‖ ≤ 2 * polySemilinearRadius L M_a N :=
  (exists_unique_polySemilinear_fixedPoint_CB hL hMa N ha_c ha_b
    (weakHarmLiftCB hL g hg) hsm).choose_spec.1.1

lemma weakPolySemilinearSolC_eq
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N) (x : closedBox3 L) :
    weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm x =
      weakHarmLiftCB hL g hg x -
        dirichletGreenC L (polyNonlin N a
          (extBox3 hL (weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm))) x.1 :=
  (exists_unique_polySemilinear_fixedPoint_CB hL hMa N ha_c ha_b
    (weakHarmLiftCB hL g hg) hsm).choose_spec.1.2 x

/-- Realizable `H¹(Q_L)` weak solution `u = u₀ - G₀^{H¹₀}(∑_{k=2}^N a_k u^k)` to the
polynomial semilinear PDE `-Δ u + ∑_{k=2}^N a_k u^k = 0` with boundary trace `g`. -/
noncomputable def weakPolySemilinearSolH1
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N) : H1Box3 L :=
  weakHarmLiftH1 hL g hg -
    (dirichletGreenH10 hL (polyNonlin N a
      (extBox3 hL (weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm)))).1

theorem weakPolySemilinearSolH1_sub_mem
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N) :
    weakPolySemilinearSolH1 hL hMa N ha_c ha_b hg hsm -
      embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakPolySemilinearSolH1
  have h1 := weakHarmLiftH1_sub_mem hL hg
  have h2 := (dirichletGreenH10 hL (polyNonlin N a
    (extBox3 hL (weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm)))).2
  have heq : (weakHarmLiftH1 hL g hg -
      (dirichletGreenH10 hL (polyNonlin N a
        (extBox3 hL (weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm)))).1) -
      embH1 L hL g (hg.of_le (by norm_num)) =
      (weakHarmLiftH1 hL g hg - embH1 L hL g (hg.of_le (by norm_num))) -
      (dirichletGreenH10 hL (polyNonlin N a
        (extBox3 hL (weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm)))).1 := by abel
  rw [heq]; exact (H10Box3 L hL).sub_mem h1 h2

theorem weakPolySemilinearSolH1_weak_pde
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N)
    (φ : H10Box3 L hL) :
    let u := weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
    let f := polyNonlin N a (extBox3 hL u)
    ⟪h1GradLp L (weakPolySemilinearSolH1 hL hMa N ha_c ha_b hg hsm), h1GradLp L φ.1⟫_ℝ +
      ⟪(memLp_two_μBox3_of_continuous L
        (continuous_polyNonlin ha_c (continuous_extBox3 hL u))).toLp f,
        h1ValLp L φ.1⟫_ℝ = 0 := by
  intro u f
  unfold weakPolySemilinearSolH1
  rw [map_sub, inner_sub_left, weakHarmLiftH1_harmonic hL hg φ,
    dirichletGreenH10_weak_poisson hL (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) φ]
  ring

/-- **Realizable Weak `H¹(Q_L)` Nonlinear Dirichlet-to-Neumann (DtN) Pairing** for
`-Δ u + ∑_{k=2}^N a_k u^k = 0`:
`Λ_a(g; h) = ⟪∇ u_g, ∇ h⟫_{L²(Q_L)} + ∫_{Q_L} (∑_{k=2}^N a_k u_g^k) h`. -/
noncomputable def weakPolySemilinearDtN
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N)
    (h : H1Box3 L) : ℝ :=
  let u := weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
  let f := polyNonlin N a (extBox3 hL u)
  ⟪h1GradLp L (weakPolySemilinearSolH1 hL hMa N ha_c ha_b hg hsm), h1GradLp L h⟫_ℝ +
    ⟪(memLp_two_μBox3_of_continuous L
      (continuous_polyNonlin ha_c (continuous_extBox3 hL u))).toLp f, h1ValLp L h⟫_ℝ

theorem weakPolySemilinearDtN_congr_test
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N)
    {h₁ h₂ : H1Box3 L} (hh : h₁ - h₂ ∈ H10Box3 L hL) :
    weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm h₁ =
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm h₂ := by
  have hpde := weakPolySemilinearSolH1_weak_pde hL hMa N ha_c ha_b hg hsm ⟨h₁ - h₂, hh⟩
  unfold weakPolySemilinearDtN
  dsimp only at hpde ⊢
  rw [map_sub, map_sub, inner_sub_right, inner_sub_right] at hpde
  linarith

/-- **Harmonic-Test Identity for `weakPolySemilinearDtN`:**
For ANY `C²` harmonic test function `h` on `closedBox3 L` (`laplacianR h = 0`):
`Λ_a(g; h) = ⟪∇ u₀, ∇ h⟫_{L²} + ∫_{Q_L} (∑_{k=2}^N a_k u_g^k) h`,
so the linear harmonic part cancels identically in `Λ_a(g; h) - Λ_b(g; h)`! -/
theorem weakPolySemilinearDtN_harmonic_test_eq
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hh_harm : ∀ x ∈ closedBox3 L, laplacianR h x = 0)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N) :
    let u := weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
    weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      ⟪h1GradLp L (weakHarmLiftH1 hL g hg), h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ +
      ∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL u) x * h x := by
  intro u
  unfold weakPolySemilinearDtN weakPolySemilinearSolH1
  dsimp only
  rw [map_sub, inner_sub_left]
  have horth : ⟪h1GradLp L (dirichletGreenH10 hL (polyNonlin N a (extBox3 hL u))).1,
      h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ = 0 := by
    rw [real_inner_comm, ← weakHarmLiftH1_eq_of_harmonic hL hh hh_harm]
    exact weakHarmLiftH1_harmonic hL hh (dirichletGreenH10 hL _)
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
  rw [horth, sub_zero, hint]


/-! ### Section 2: Inductive Perturbation, Difference Cancellation & `k`-th Linearization -/

/-- Uniform linear-approximation bounds for `weakPolySemilinearSolC`:
if `‖u₀‖ ≤ r ≤ polySemilinearRadius L M_a N`, then
1. `‖u‖ ≤ 2 * r`, AND
2. `‖u - u₀‖ ≤ dirGreenSupConst L * (N + 1) * M_a * (2 * r) ^ 2`! -/
theorem weakPolySemilinearSolC_approx_bounds
    {L M_a r : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hr : 0 ≤ r) (N : ℕ)
    {a : ℕ → R3 → ℝ} (ha_c : ∀ k ∈ Finset.Icc 2 N, Continuous (a k))
    (ha_b : ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a k x| ≤ M_a)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N)
    (hgr : ‖weakHarmLiftCB hL g hg‖ ≤ r) (hrR : r ≤ polySemilinearRadius L M_a N) :
    let u := weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
    ‖u‖ ≤ 2 * r ∧
    ‖u - weakHarmLiftCB hL g hg‖ ≤ dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := by
  intro u
  set R := polySemilinearRadius L M_a N
  have hR_pos : 0 < R := polySemilinearRadius_pos hMa N
  have h2R_le1 : 2 * R ≤ 1 := polySemilinearRadius_two_mul_le_one hMa N
  have h2r_le1 : 2 * r ≤ 1 := by linarith
  have hu_le2R : ‖u‖ ≤ 2 * R := weakPolySemilinearSolC_norm_le hL hMa N ha_c ha_b hg hsm
  have hdiff_eq : u - weakHarmLiftCB hL g hg =
      -dirichletGreenCB hL (polyNonlin N a (extBox3 hL u))
        (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) := by
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, dirichletGreenCB,
      ContinuousMap.coe_mk]
    linarith [weakPolySemilinearSolC_eq hL hMa N ha_c ha_b hg hsm x]
  -- First show `‖u‖ ≤ 2 * r` via contraction on `u = u₀ - G₀(F_a(u))` (`‖u‖ ≤ r + (1/2) ‖u‖`):
  have hu_le2r : ‖u‖ ≤ 2 * r := by
    have hF_bd : ∀ x ∈ closedBox3 L,
        |polyNonlin N a (extBox3 hL u) x| ≤ ((N : ℝ) + 1) * M_a * (2 * R) * ‖u‖ := fun x hx => by
      unfold polyNonlin
      calc |∑ k ∈ Finset.Icc 2 N, a k x * (extBox3 hL u x) ^ k|
          ≤ ∑ k ∈ Finset.Icc 2 N, |a k x * (extBox3 hL u x) ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 2 N, M_a * ((2 * R) * ‖u‖) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [abs_mul, abs_pow]
            have hux : |extBox3 hL u x| ≤ ‖u‖ := abs_extBox3_le_norm hL u x
            have hu2R : |extBox3 hL u x| ≤ 2 * R := hux.trans hu_le2R
            have hk1 : |extBox3 hL u x| ^ (k - 1) ≤ 2 * R := by
              have hle1 : |extBox3 hL u x| ^ (k - 1) ≤ (2 * R) ^ (k - 1) :=
                pow_le_pow_left₀ (abs_nonneg _) hu2R (k - 1)
              have hle2 : (2 * R) ^ (k - 1) ≤ (2 * R) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) h2R_le1 (by omega)
              simpa using hle1.trans hle2
            have hpow_eq : |extBox3 hL u x| ^ k =
                |extBox3 hL u x| ^ (k - 1) * |extBox3 hL u x| := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_eq]
            exact mul_le_mul (ha_b k hk x hx)
              (mul_le_mul hk1 hux (abs_nonneg _) (by positivity))
              (by positivity) hMa
        _ = ((Finset.Icc 2 N).card : ℝ) * (M_a * ((2 * R) * ‖u‖)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N : ℝ) + 1) * (M_a * ((2 * R) * ‖u‖)) :=
            mul_le_mul_of_nonneg_right (card_Icc_two_le N) (by positivity)
        _ = ((N : ℝ) + 1) * M_a * (2 * R) * ‖u‖ := by ring
    have hG := norm_dirichletGreenCB_le hL (by positivity)
      (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) hF_bd
    have hself := polySemilinear_selfmap_const_le (L := L) hMa N
    have hG_half : ‖u - weakHarmLiftCB hL g hg‖ ≤ (1 / 2) * ‖u‖ := by
      rw [hdiff_eq, norm_neg]
      calc ‖dirichletGreenCB hL _ _‖
          ≤ dirGreenSupConst L * (((N : ℝ) + 1) * M_a * (2 * R) * ‖u‖) := hG
        _ = (dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * R)) * ‖u‖ := by ring
        _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hself (norm_nonneg _)
    have htri : ‖u‖ ≤ ‖weakHarmLiftCB hL g hg‖ + ‖u - weakHarmLiftCB hL g hg‖ := by
      have := norm_add_le (weakHarmLiftCB hL g hg) (u - weakHarmLiftCB hL g hg)
      simpa using this
    linarith
  refine ⟨hu_le2r, ?_⟩
  rw [hdiff_eq, norm_neg]
  have hF2 : ∀ x ∈ closedBox3 L,
      |polyNonlin N a (extBox3 hL u) x| ≤ ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := fun x hx =>
    abs_polyNonlin_le hMa (by positivity) h2r_le1 (fun k hk => ha_b k hk x hx)
      ((abs_extBox3_le_norm hL u x).trans hu_le2r)
  have hG2 := norm_dirichletGreenCB_le hL (by positivity)
    (continuous_polyNonlin ha_c (continuous_extBox3 hL u)) hF2
  linarith

/-- **Key Inductive Difference-Cancellation Theorem:**
Suppose two polynomial nonlinearities `a, b` of degree `N` AGREE on all lower orders `2 ≤ j < k`
(`2 ≤ k ≤ N`) throughout `closedBox3 L`. Then for ANY `C²` trace `g` with
`‖weakHarmLiftCB hL g hg‖ ≤ r ≤ polySemilinearRadius L M_a N`, the difference between their
nonlinear solutions satisfies the **`k`-th order cancellation bound**:
`‖u_a - u_b‖_∞ ≤ 4 * dirGreenSupConst L * (N + 1) * M_a * (2 * r) ^ k`! -/
theorem weakPolySemilinearSolC_sub_bound_of_agree_lt
    {L M_a r : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hr : 0 ≤ r) {N k : ℕ}
    (_hk2 : 2 ≤ k) (_hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N)
    (hgr : ‖weakHarmLiftCB hL g hg‖ ≤ r) (hrR : r ≤ polySemilinearRadius L M_a N) :
    ‖weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm -
      weakPolySemilinearSolC hL hMa N hb_c hb_b hg hsm‖ ≤
      4 * dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ k := by
  set R := polySemilinearRadius L M_a N
  have hR_pos : 0 < R := polySemilinearRadius_pos hMa N
  have h2R_le1 : 2 * R ≤ 1 := polySemilinearRadius_two_mul_le_one hMa N
  have h2r_le1 : 2 * r ≤ 1 := by linarith
  set ua := weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
  set ub := weakPolySemilinearSolC hL hMa N hb_c hb_b hg hsm
  have hua_bd : ‖ua‖ ≤ 2 * r :=
    (weakPolySemilinearSolC_approx_bounds hL hMa hr N ha_c ha_b hg hsm hgr hrR).1
  have hub_bd : ‖ub‖ ≤ 2 * r :=
    (weakPolySemilinearSolC_approx_bounds hL hMa hr N hb_c hb_b hg hsm hgr hrR).1
  have hdiff_eq : ua - ub =
      dirichletGreenCB hL
        (fun x => polyNonlin N b (extBox3 hL ub) x - polyNonlin N a (extBox3 hL ua) x)
        ((continuous_polyNonlin hb_c (continuous_extBox3 hL ub)).sub
          (continuous_polyNonlin ha_c (continuous_extBox3 hL ua))) := by
    ext x
    simp only [ContinuousMap.sub_apply, dirichletGreenCB, ContinuousMap.coe_mk]
    rw [weakPolySemilinearSolC_eq hL hMa N ha_c ha_b hg hsm x,
      weakPolySemilinearSolC_eq hL hMa N hb_c hb_b hg hsm x,
      sub_sub_sub_cancel_left, ← dirichletGreenC_sub hL
        (continuous_polyNonlin hb_c (continuous_extBox3 hL ub))
        (continuous_polyNonlin ha_c (continuous_extBox3 hL ua))]
  have hF_diff : ∀ x ∈ closedBox3 L,
      |polyNonlin N b (extBox3 hL ub) x - polyNonlin N a (extBox3 hL ua) x| ≤
        ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ +
          2 * ((N : ℝ) + 1) * M_a * (2 * r) ^ k := fun x hx => by
    unfold polyNonlin
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.Icc 2 N,
        |b j x * (extBox3 hL ub x) ^ j - a j x * (extBox3 hL ua x) ^ j| ≤
          (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ k := fun j hj => by
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
      by_cases hjk : j < k
      · rw [← hagree j hj2 hjk x hx, ← mul_sub, abs_mul]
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
        have h2 : 0 ≤ 2 * M_a * (2 * r) ^ k := by positivity
        linarith
      · have hkj : k ≤ j := by omega
        have hb_term : |b j x * (extBox3 hL ub x) ^ j| ≤ M_a * (2 * r) ^ k := by
          rw [abs_mul, abs_pow]
          have hpow : |extBox3 hL ub x| ^ j ≤ (2 * r) ^ k :=
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_extBox3_le_norm hL ub x).trans hub_bd) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r_le1 hkj)
          exact mul_le_mul (hb_b j hj x hx) hpow (by positivity) hMa
        have ha_term : |a j x * (extBox3 hL ua x) ^ j| ≤ M_a * (2 * r) ^ k := by
          rw [abs_mul, abs_pow]
          have hpow : |extBox3 hL ua x| ^ j ≤ (2 * r) ^ k :=
            (pow_le_pow_left₀ (abs_nonneg _) ((abs_extBox3_le_norm hL ua x).trans hua_bd) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r_le1 hkj)
          exact mul_le_mul (ha_b j hj x hx) hpow (by positivity) hMa
        have htri := abs_sub (b j x * (extBox3 hL ub x) ^ j) (a j x * (extBox3 hL ua x) ^ j)
        have hnn : 0 ≤ (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ := by positivity
        linarith
    calc |∑ j ∈ Finset.Icc 2 N, (b j x * (extBox3 hL ub x) ^ j - a j x * (extBox3 hL ua x) ^ j)|
        ≤ ∑ j ∈ Finset.Icc 2 N,
            |b j x * (extBox3 hL ub x) ^ j - a j x * (extBox3 hL ua x) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 2 N,
            ((N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ k) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 N).card : ℝ) *
            ((N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ k) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) *
            ((N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ + 2 * M_a * (2 * r) ^ k) :=
          mul_le_mul_of_nonneg_right (card_Icc_two_le N) (by positivity)
      _ = ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ +
            2 * ((N : ℝ) + 1) * M_a * (2 * r) ^ k := by ring
  have hG := norm_dirichletGreenCB_le hL (by positivity)
    (f := fun x => polyNonlin N b (extBox3 hL ub) x - polyNonlin N a (extBox3 hL ua) x)
    ((continuous_polyNonlin hb_c (continuous_extBox3 hL ub)).sub
      (continuous_polyNonlin ha_c (continuous_extBox3 hL ua))) hF_diff
  rw [← hdiff_eq] at hG
  have hfac := polySemilinear_contraction_const_le (L := L) hMa N
  have hhalf : dirGreenSupConst L * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖) ≤
      (1 / 2) * ‖ua - ub‖ := by
    calc dirGreenSupConst L * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖)
        = (dirGreenSupConst L * ((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R)) * ‖ua - ub‖ := by ring
      _ ≤ (1 / 2) * ‖ua - ub‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have hsplit : dirGreenSupConst L * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖ +
        2 * ((N : ℝ) + 1) * M_a * (2 * r) ^ k) =
      dirGreenSupConst L * (((N : ℝ) + 1) * (N : ℝ) * M_a * (2 * R) * ‖ua - ub‖) +
        2 * dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ k := by ring
  linarith

/-- Pointwise `O(r^{k+1})` residual bound for `F_a(u_a) - F_b(u_b) - (a_k - b_k) u₀^k` when
`a_j = b_j` for all `2 ≤ j < k` (`2 ≤ k ≤ N`):
every lower-order (`j < k`), same-order (`j = k`, nonlinear perturbation), and higher-order
(`j > k`) error term is `O(r^{k+1})`! -/
theorem polyNonlin_diff_linearization_err_le
    {L M_a r : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hr : 0 ≤ r) {N k : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N)
    (hgr : ‖weakHarmLiftCB hL g hg‖ ≤ r) (hrR : r ≤ polySemilinearRadius L M_a N)
    {x : R3} (hx : x ∈ closedBox3 L) :
    let ua := weakPolySemilinearSolC hL hMa N ha_c ha_b hg hsm
    let ub := weakPolySemilinearSolC hL hMa N hb_c hb_b hg hsm
    |(polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a k x - b k x) * (weakHarmLiftC L g x) ^ k| ≤
      (4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 +
        2 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 +
        2 * ((N : ℝ) + 1) * M_a) * (2 * r) ^ (k + 1) := by
  intro ua ub
  set R := polySemilinearRadius L M_a N
  have h2R_le1 : 2 * R ≤ 1 := polySemilinearRadius_two_mul_le_one hMa N
  have h2r_le1 : 2 * r ≤ 1 := by linarith
  have hG_nn : 0 ≤ dirGreenSupConst L := dirGreenSupConst_nonneg L
  have ⟨hua_bd, hua_apx⟩ :=
    weakPolySemilinearSolC_approx_bounds hL hMa hr N ha_c ha_b hg hsm hgr hrR
  have ⟨hub_bd, hub_apx⟩ :=
    weakPolySemilinearSolC_approx_bounds hL hMa hr N hb_c hb_b hg hsm hgr hrR
  have hsub_bd := weakPolySemilinearSolC_sub_bound_of_agree_lt hL hMa hr hk2 hkN
    ha_c hb_c ha_b hb_b hagree hg hsm hgr hrR
  have hu0_x : |weakHarmLiftC L g x| ≤ 2 * r := by
    have h1 : |weakHarmLiftCB hL g hg ⟨x, hx⟩| ≤ ‖weakHarmLiftCB hL g hg‖ :=
      ContinuousMap.norm_coe_le_norm (weakHarmLiftCB hL g hg) ⟨x, hx⟩
    have h2 : |weakHarmLiftC L g x| ≤ r := by simpa [weakHarmLiftCB] using h1.trans hgr
    linarith
  have hua_x : |extBox3 hL ua x| ≤ 2 * r := (abs_extBox3_le_norm hL ua x).trans hua_bd
  have hub_x : |extBox3 hL ub x| ≤ 2 * r := (abs_extBox3_le_norm hL ub x).trans hub_bd
  have hdiff_x : |extBox3 hL ua x - extBox3 hL ub x| ≤
      4 * dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ k := by
    rw [extBox3_eq_on hL ua hx, extBox3_eq_on hL ub hx]
    exact (ContinuousMap.norm_coe_le_norm (ua - ub) ⟨x, hx⟩).trans hsub_bd
  have hua0_x : |extBox3 hL ua x - weakHarmLiftC L g x| ≤
      dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := by
    rw [extBox3_eq_on hL ua hx]
    have := ContinuousMap.norm_coe_le_norm (ua - weakHarmLiftCB hL g hg) ⟨x, hx⟩
    simpa [weakHarmLiftCB] using this.trans hua_apx
  have hub0_x : |extBox3 hL ub x - weakHarmLiftC L g x| ≤
      dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2 := by
    rw [extBox3_eq_on hL ub hx]
    have := ContinuousMap.norm_coe_le_norm (ub - weakHarmLiftCB hL g hg) ⟨x, hx⟩
    simpa [weakHarmLiftCB] using this.trans hub_apx
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hsplit : (polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a k x - b k x) * (weakHarmLiftC L g x) ^ k =
      (a k x * ((extBox3 hL ua x) ^ k - (weakHarmLiftC L g x) ^ k) -
        b k x * ((extBox3 hL ub x) ^ k - (weakHarmLiftC L g x) ^ k)) +
      ∑ j ∈ (Finset.Icc 2 N).erase k,
        (a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j) := by
    unfold polyNonlin
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hk_mem]
    ring
  rw [hsplit]
  -- Bound the `j = k` perturbation term:
  have hk_term : |a k x * ((extBox3 hL ua x) ^ k - (weakHarmLiftC L g x) ^ k) -
        b k x * ((extBox3 hL ub x) ^ k - (weakHarmLiftC L g x) ^ k)| ≤
      2 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 * (2 * r) ^ (k + 1) := by
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hpow_k : (2 * r) ^ (k - 1) * (2 * r) ^ 2 = (2 * r) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    have ha_k : |a k x * ((extBox3 hL ua x) ^ k - (weakHarmLiftC L g x) ^ k)| ≤
        ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 * (2 * r) ^ (k + 1) := by
      rw [abs_mul]
      have hd := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * r) hua_x hu0_x k
      calc |a k x| * |(extBox3 hL ua x) ^ k - (weakHarmLiftC L g x) ^ k|
          ≤ M_a * ((k : ℝ) * (2 * r) ^ (k - 1) * |extBox3 hL ua x - weakHarmLiftC L g x|) :=
            mul_le_mul (ha_b k hk_mem x hx) hd (abs_nonneg _) hMa
        _ ≤ M_a * ((N : ℝ) * (2 * r) ^ (k - 1) *
              (dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hMa
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hk_le (by positivity))
              hua0_x (abs_nonneg _) (by positivity)
        _ = ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 *
              ((2 * r) ^ (k - 1) * (2 * r) ^ 2) := by ring
        _ = _ := by rw [hpow_k]
    have hb_k : |b k x * ((extBox3 hL ub x) ^ k - (weakHarmLiftC L g x) ^ k)| ≤
        ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 * (2 * r) ^ (k + 1) := by
      rw [abs_mul]
      have hd := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * r) hub_x hu0_x k
      calc |b k x| * |(extBox3 hL ub x) ^ k - (weakHarmLiftC L g x) ^ k|
          ≤ M_a * ((k : ℝ) * (2 * r) ^ (k - 1) * |extBox3 hL ub x - weakHarmLiftC L g x|) :=
            mul_le_mul (hb_b k hk_mem x hx) hd (abs_nonneg _) hMa
        _ ≤ M_a * ((N : ℝ) * (2 * r) ^ (k - 1) *
              (dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hMa
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hk_le (by positivity))
              hub0_x (abs_nonneg _) (by positivity)
        _ = ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 *
              ((2 * r) ^ (k - 1) * (2 * r) ^ 2) := by ring
        _ = _ := by rw [hpow_k]
    exact (abs_sub _ _).trans (by linarith)
  -- Bound every `j ≠ k` term (`j < k` uses `hdiff_x = O(r^k)`, `j > k` uses `r^j ≤ r^{k+1}`):
  have hother_term : ∀ j ∈ (Finset.Icc 2 N).erase k,
      |a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j| ≤
        (4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 + 2 * M_a) *
          (2 * r) ^ (k + 1) := fun j hj => by
    have hjk_ne : j ≠ k := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ Finset.Icc 2 N := (Finset.mem_erase.mp hj).2
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj_mem).2
    by_cases hlt : j < k
    · rw [hagree j hj2 hlt x hx, ← mul_sub, abs_mul]
      have hd := abs_pow_sub_pow_le (by positivity : 0 ≤ 2 * r) hua_x hub_x j
      have hpow : (2 * r) ^ (j - 1) ≤ 2 * r := by
        simpa using pow_le_pow_of_le_one (by positivity) h2r_le1 (by omega : 1 ≤ j - 1)
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
      have h1 : |b j x| * |(extBox3 hL ua x) ^ j - (extBox3 hL ub x) ^ j| ≤
          4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 * (2 * r) ^ (k + 1) := by
        calc |b j x| * |(extBox3 hL ua x) ^ j - (extBox3 hL ub x) ^ j|
            ≤ M_a * ((j : ℝ) * (2 * r) ^ (j - 1) * |extBox3 hL ua x - extBox3 hL ub x|) :=
              mul_le_mul (hb_b j hj_mem x hx) hd (abs_nonneg _) hMa
          _ ≤ M_a * ((N : ℝ) * (2 * r) *
                (4 * dirGreenSupConst L * ((N : ℝ) + 1) * M_a * (2 * r) ^ k)) := by
              refine mul_le_mul_of_nonneg_left ?_ hMa
              exact mul_le_mul
                (mul_le_mul hj_le hpow (by positivity) (Nat.cast_nonneg N))
                hdiff_x (abs_nonneg _) (by positivity)
          _ = 4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 *
                ((2 * r) * (2 * r) ^ k) := by ring
          _ = _ := by rw [← pow_succ']
      have h2 : 0 ≤ 2 * M_a * (2 * r) ^ (k + 1) := by positivity
      linarith
    · have hk1j : k + 1 ≤ j := by omega
      have ha_j : |a j x * (extBox3 hL ua x) ^ j| ≤ M_a * (2 * r) ^ (k + 1) := by
        rw [abs_mul, abs_pow]
        have hpow : |extBox3 hL ua x| ^ j ≤ (2 * r) ^ (k + 1) :=
          (pow_le_pow_left₀ (abs_nonneg _) hua_x j).trans
            (pow_le_pow_of_le_one (by positivity) h2r_le1 hk1j)
        exact mul_le_mul (ha_b j hj_mem x hx) hpow (by positivity) hMa
      have hb_j : |b j x * (extBox3 hL ub x) ^ j| ≤ M_a * (2 * r) ^ (k + 1) := by
        rw [abs_mul, abs_pow]
        have hpow : |extBox3 hL ub x| ^ j ≤ (2 * r) ^ (k + 1) :=
          (pow_le_pow_left₀ (abs_nonneg _) hub_x j).trans
            (pow_le_pow_of_le_one (by positivity) h2r_le1 hk1j)
        exact mul_le_mul (hb_b j hj_mem x hx) hpow (by positivity) hMa
      have htri := abs_sub (a j x * (extBox3 hL ua x) ^ j) (b j x * (extBox3 hL ub x) ^ j)
      have hnn : 0 ≤ 4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 *
          (2 * r) ^ (k + 1) := by positivity
      linarith
  have hsum_other : |∑ j ∈ (Finset.Icc 2 N).erase k,
        (a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j)| ≤
      (4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 +
        2 * ((N : ℝ) + 1) * M_a) * (2 * r) ^ (k + 1) := by
    have hcard : (((Finset.Icc 2 N).erase k).card : ℝ) ≤ (N : ℝ) + 1 :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset k _))).trans (card_Icc_two_le N)
    calc |∑ j ∈ (Finset.Icc 2 N).erase k, _|
        ≤ ∑ j ∈ (Finset.Icc 2 N).erase k,
            |a j x * (extBox3 hL ua x) ^ j - b j x * (extBox3 hL ub x) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ (Finset.Icc 2 N).erase k,
            (4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 + 2 * M_a) *
              (2 * r) ^ (k + 1) :=
          Finset.sum_le_sum hother_term
      _ = (((Finset.Icc 2 N).erase k).card : ℝ) *
            ((4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 + 2 * M_a) *
              (2 * r) ^ (k + 1)) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) *
            ((4 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 + 2 * M_a) *
              (2 * r) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniform error coefficient `C_poly(L, M_a, N)` controlling the `O(r^{k+1})` residual in
`polyNonlin_diff_linearization_err_le`. -/
noncomputable def polyErrConst (L M_a : ℝ) (N : ℕ) : ℝ :=
  4 * ((N : ℝ) + 1) ^ 2 * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 +
    2 * ((N : ℝ) + 1) * (N : ℝ) * dirGreenSupConst L * M_a ^ 2 +
    2 * ((N : ℝ) + 1) * M_a

lemma polyErrConst_nonneg {L M_a : ℝ} (hMa : 0 ≤ M_a) (N : ℕ) : 0 ≤ polyErrConst L M_a N := by
  unfold polyErrConst
  have hG := dirGreenSupConst_nonneg L
  positivity

/-- **`k`-th Higher-Order Linearization Bound for Polynomial Semilinear Calderón in 3D:**
If `a_j = b_j` on `closedBox3 L` for all `2 ≤ j < k` (`2 ≤ k ≤ N`), and the nonlinear weak `H¹`
DtN maps differ by at most `δ` on the `2^k` subset sums `g_S = ε ∑_{i ∈ S} f_i` against a
harmonic test `f₀`, then:
`|∫_{Q_L} (a_k - b_k) f₀ ∏_{i : Fin k} f_i| ≤ (2^k / (k! ε^k)) δ +
  (2^k / k!) (L³ B C_poly (2 k B)^{k+1}) ε`! -/
theorem poly_semilinear_higher_order_linearization_bound
    {L M_a B ε δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hB : 0 ≤ B) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    {f₀ : R3 → ℝ} (hf₀_cd : ContDiff ℝ 2 f₀) (hf₀_harm : ∀ x ∈ closedBox3 L, laplacianR f₀ x = 0)
    (hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B)
    {f : Fin k → R3 → ℝ} (hf_cd : ∀ i : Fin k, ContDiff ℝ 2 (f i))
    (hf_harm : ∀ i : Fin k, ∀ x ∈ closedBox3 L, laplacianR (f i) x = 0)
    (hf_b : ∀ i : Fin k, ∀ x ∈ closedBox3 L, |f i x| ≤ B)
    (hsmall_eps : ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N)
    (hDtN : ∀ (S : Finset (Fin k)),
      let gS : R3 → ℝ := fun x => ε * ∑ i ∈ S, f i x
      have hgS : ContDiff ℝ 2 gS := contDiff_const.mul (ContDiff.sum fun i _ => hf_cd i)
      have hS_sm : ‖weakHarmLiftCB hL gS hgS‖ ≤ polySemilinearRadius L M_a N := by
        rw [ContinuousMap.norm_le _ (polySemilinearRadius_pos hMa N).le]
        intro x
        have hharmS : ∀ y ∈ closedBox3 L, laplacianR gS y = 0 := fun y hy => by
          have hdir : ∀ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d gS) y =
              ε * ∑ i ∈ S, dirDerivR b3 d (dirDerivR b3 d (f i)) y := fun d => by
            have hd1 : dirDerivR b3 d gS = fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z := by
              ext z; unfold dirDerivR
              have hfd : HasFDerivAt gS (ε • ∑ i ∈ S, fderiv ℝ (f i) z) z := by
                have hsum : HasFDerivAt (fun w => ∑ i ∈ S, f i w)
                    (∑ i ∈ S, fderiv ℝ (f i) z) z :=
                  HasFDerivAt.fun_sum fun i _ =>
                    ((hf_cd i).differentiable (by norm_num) z).hasFDerivAt
                exact hsum.const_mul ε
              rw [hfd.fderiv]; simp [sum_apply]
            rw [hd1]
            have hfd2 : HasFDerivAt (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z)
                (ε • ∑ i ∈ S, fderiv ℝ (dirDerivR b3 d (f i)) y) y := by
              have hcd1 : ∀ i, ContDiff ℝ 1 (dirDerivR b3 d (f i)) := fun i => by
                unfold dirDerivR
                exact (ContinuousLinearMap.apply ℝ ℝ (b3 d)).contDiff.comp
                  ((hf_cd i).fderiv_right (by norm_num))
              have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ S) =>
                ((hcd1 i).differentiable (by norm_num) y).hasFDerivAt
              exact hsum.const_mul ε
            change (fderiv ℝ (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z) y) (b3 d) = _
            rw [hfd2.fderiv]; simp [sum_apply, dirDerivR]
          unfold laplacianR
          simp_rw [hdir, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := S)]
          have h0 : ∀ i ∈ S, ∑ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (f i)) y = 0 :=
            fun i _ => hf_harm i y hy
          rw [Finset.sum_eq_zero h0, mul_zero]
        change |weakHarmLiftC L gS x.1| ≤ _
        rw [weakHarmLiftC_eq_of_harmonic hL hharmS x.1]
        dsimp only [gS]
        rw [abs_mul, abs_of_pos hε]
        have hsum_le : |∑ i ∈ S, f i x.1| ≤ (k : ℝ) * B := by
          calc |∑ i ∈ S, f i x.1|
              ≤ ∑ i ∈ S, |f i x.1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hf_b i x.1 x.2
            _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (k : ℝ) * B := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ k)) hB
        calc ε * |∑ i ∈ S, f i x.1| ≤ ε * ((k : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
          _ = ε * (k : ℝ) * B := by ring
          _ ≤ polySemilinearRadius L M_a N := hsmall_eps
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))| ≤ δ) :
    |∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x| ≤
      ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * δ +
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε := by
  have hharmS : ∀ (S : Finset (Fin k)), ∀ y ∈ closedBox3 L,
      laplacianR (fun x => ε * ∑ i ∈ S, f i x) y = 0 := fun S y hy => by
    have hdir : ∀ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (fun x => ε * ∑ i ∈ S, f i x)) y =
        ε * ∑ i ∈ S, dirDerivR b3 d (dirDerivR b3 d (f i)) y := fun d => by
      have hd1 : dirDerivR b3 d (fun x => ε * ∑ i ∈ S, f i x) =
          fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z := by
        ext z; unfold dirDerivR
        have hfd : HasFDerivAt (fun x => ε * ∑ i ∈ S, f i x)
            (ε • ∑ i ∈ S, fderiv ℝ (f i) z) z := by
          have hsum : HasFDerivAt (fun w => ∑ i ∈ S, f i w) (∑ i ∈ S, fderiv ℝ (f i) z) z :=
            HasFDerivAt.fun_sum fun i _ => ((hf_cd i).differentiable (by norm_num) z).hasFDerivAt
          exact hsum.const_mul ε
        rw [hfd.fderiv]; simp [sum_apply]
      rw [hd1]
      have hfd2 : HasFDerivAt (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z)
          (ε • ∑ i ∈ S, fderiv ℝ (dirDerivR b3 d (f i)) y) y := by
        have hcd1 : ∀ i, ContDiff ℝ 1 (dirDerivR b3 d (f i)) := fun i => by
          unfold dirDerivR
          exact (ContinuousLinearMap.apply ℝ ℝ (b3 d)).contDiff.comp
            ((hf_cd i).fderiv_right (by norm_num))
        have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ S) =>
          ((hcd1 i).differentiable (by norm_num) y).hasFDerivAt
        exact hsum.const_mul ε
      change (fderiv ℝ (fun z => ε * ∑ i ∈ S, dirDerivR b3 d (f i) z) y) (b3 d) = _
      rw [hfd2.fderiv]; simp [sum_apply, dirDerivR]
    unfold laplacianR
    simp_rw [hdir, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := S)]
    have h0 : ∀ i ∈ S, ∑ d : Fin 3, dirDerivR b3 d (dirDerivR b3 d (f i)) y = 0 :=
      fun i _ => hf_harm i y hy
    rw [Finset.sum_eq_zero h0, mul_zero]
  have hgS_cd : ∀ S : Finset (Fin k), ContDiff ℝ 2 (fun x => ε * ∑ i ∈ S, f i x) :=
    fun S => contDiff_const.mul (ContDiff.sum fun i _ => hf_cd i)
  have hS_norm : ∀ S : Finset (Fin k),
      ‖weakHarmLiftCB hL (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)‖ ≤ ε * (k : ℝ) * B := fun S => by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change |weakHarmLiftC L (fun w => ε * ∑ i ∈ S, f i w) x.1| ≤ _
    rw [weakHarmLiftC_eq_of_harmonic hL (hharmS S) x.1, abs_mul, abs_of_pos hε]
    have hsum_le : |∑ i ∈ S, f i x.1| ≤ (k : ℝ) * B := by
      calc |∑ i ∈ S, f i x.1|
          ≤ ∑ i ∈ S, |f i x.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hf_b i x.1 x.2
        _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * B := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ k)) hB
    calc ε * |∑ i ∈ S, f i x.1| ≤ ε * ((k : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = ε * (k : ℝ) * B := by ring
  have hS_sm : ∀ S : Finset (Fin k),
      ‖weakHarmLiftCB hL (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)‖ ≤
        polySemilinearRadius L M_a N := fun S => (hS_norm S).trans hsmall_eps
  set errS : Finset (Fin k) → ℝ := fun S =>
    let ua := weakPolySemilinearSolC hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
    let ub := weakPolySemilinearSolC hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
    ∫ x in boxSetND b3 L,
      ((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
        (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k) * f₀ x
  set mainS : Finset (Fin k) → ℝ := fun S =>
    ∫ x in boxSetND b3 L, (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k * f₀ x
  have hvol_box : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    rw [volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  -- For each `S`, `DtN_a - DtN_b = mainS S + errS S`:
  have hDtN_eq : ∀ S : Finset (Fin k),
      weakPolySemilinearDtN hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) =
      mainS S + errS S := fun S => by
    rw [weakPolySemilinearDtN_harmonic_test_eq hL hMa N ha_c ha_b (hgS_cd S) hf₀_cd hf₀_harm
        (hS_sm S),
      weakPolySemilinearDtN_harmonic_test_eq hL hMa N hb_c hb_b (hgS_cd S) hf₀_cd hf₀_harm
        (hS_sm S)]
    dsimp only [mainS, errS]
    set ua := weakPolySemilinearSolC hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
    set ub := weakPolySemilinearSolC hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
    have hi1 : IntegrableOn (fun x => polyNonlin N a (extBox3 hL ua) x * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((continuous_polyNonlin ha_c (continuous_extBox3 hL ua)).mul hf₀_cd.continuous)
    have hi2 : IntegrableOn (fun x => polyNonlin N b (extBox3 hL ub) x * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((continuous_polyNonlin hb_c (continuous_extBox3 hL ub)).mul hf₀_cd.continuous)
    have hi_m : IntegrableOn (fun x => (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k * f₀ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((((ha_c k hk_mem).sub (hb_c k hk_mem)).mul ((hgS_cd S).continuous.pow k)).mul
          hf₀_cd.continuous)
    have hi_e : IntegrableOn (fun x =>
          ((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
            (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k) * f₀ x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((((continuous_polyNonlin ha_c (continuous_extBox3 hL ua)).sub
          (continuous_polyNonlin hb_c (continuous_extBox3 hL ub))).sub
          (((ha_c k hk_mem).sub (hb_c k hk_mem)).mul ((hgS_cd S).continuous.pow k))).mul
          hf₀_cd.continuous)
    have hlin : (⟪h1GradLp L (weakHarmLiftH1 hL (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
          h1GradLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ +
          ∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL ua) x * f₀ x) -
        (⟪h1GradLp L (weakHarmLiftH1 hL (fun x => ε * ∑ i ∈ S, f i x) (hgS_cd S)),
          h1GradLp L (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))⟫_ℝ +
          ∫ x in boxSetND b3 L, polyNonlin N b (extBox3 hL ub) x * f₀ x) =
        (∫ x in boxSetND b3 L, polyNonlin N a (extBox3 hL ua) x * f₀ x) -
          (∫ x in boxSetND b3 L, polyNonlin N b (extBox3 hL ub) x * f₀ x) := by ring
    rw [hlin, ← integral_sub hi1 hi2, ← integral_add hi_m hi_e]
    refine setIntegral_congr_fun hX fun x _ => by ring
  -- Bound `|errS S|`:
  have herr_bd : ∀ S : Finset (Fin k),
      |errS S| ≤ L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) := by
    intro S
    dsimp only [errS]
    set ua := weakPolySemilinearSolC hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
    set ub := weakPolySemilinearSolC hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
    have hpt : ∀ x ∈ boxSetND b3 L,
        |((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
          (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k) * f₀ x| ≤
          B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) := fun x hx => by
      have hcl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
      rw [abs_mul]
      have hlin_err := polyNonlin_diff_linearization_err_le hL hMa
        (by positivity : 0 ≤ ε * (k : ℝ) * B)
        hk2 hkN ha_c hb_c ha_b hb_b hagree (hgS_cd S) (hS_sm S) (hS_norm S) hsmall_eps hcl
      rw [weakHarmLiftC_eq_of_harmonic hL (hharmS S) x] at hlin_err
      have hpow_eq : (2 * (ε * (k : ℝ) * B)) ^ (k + 1) =
          (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) := by
        rw [show 2 * (ε * (k : ℝ) * B) = (2 * (k : ℝ) * B) * ε by ring, mul_pow]
      have h1 : |(polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
            (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k| ≤
          polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) := by
        calc _ ≤ polyErrConst L M_a N * (2 * (ε * (k : ℝ) * B)) ^ (k + 1) := hlin_err
          _ = polyErrConst L M_a N * ((2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1)) := by rw [hpow_eq]
          _ = _ := by ring
      calc _ ≤ (polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1)) * B :=
            mul_le_mul h1 (hf₀_b x hcl) (abs_nonneg _)
              (by have := polyErrConst_nonneg (L := L) hMa N; positivity)
        _ = _ := by ring
    have hi_e : IntegrableOn (fun x =>
          |((polyNonlin N a (extBox3 hL ua) x - polyNonlin N b (extBox3 hL ub) x) -
            (a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k) * f₀ x|) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((((continuous_polyNonlin ha_c (continuous_extBox3 hL ua)).sub
          (continuous_polyNonlin hb_c (continuous_extBox3 hL ub))).sub
          (((ha_c k hk_mem).sub (hb_c k hk_mem)).mul ((hgS_cd S).continuous.pow k))).mul
          hf₀_cd.continuous).abs
    calc |∫ x in boxSetND b3 L, _|
        ≤ ∫ x in boxSetND b3 L, |_ * f₀ x| := abs_integral_le_integral_abs
      _ ≤ ∫ _x in boxSetND b3 L,
            B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) :=
          setIntegral_mono_on hi_e (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            hX hpt
      _ = L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_box]; ring
  -- Alternating sum of `mainS` equals `(k! * ε^k) * ∫ (a_k - b_k) f₀ ∏ f_i`:
  have hmain_alt : ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * mainS S =
      ((k.factorial : ℝ) * ε ^ k) *
        ∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x := by
    have hpull : ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * mainS S =
        ∫ x in boxSetND b3 L,
          ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
            ((a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k * f₀ x) := by
      simp_rw [mainS, ← integral_const_mul]
      rw [← sl_integral_finset_sum]
      intro S _
      exact integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul ((((ha_c k hk_mem).sub (hb_c k hk_mem)).mul
          ((hgS_cd S).continuous.pow k)).mul hf₀_cd.continuous))
    rw [hpull, ← integral_const_mul]
    refine setIntegral_congr_fun hX fun x _ => ?_
    have hinc := fin_inclusion_exclusion_pow k (fun i => f i x)
    have hfactor : ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          ((a k x - b k x) * (ε * ∑ i ∈ S, f i x) ^ k * f₀ x) =
        ((a k x - b k x) * f₀ x * ε ^ k) *
          ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * (∑ i ∈ S, f i x) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by rw [mul_pow]; ring
    rw [hfactor, hinc]; ring
  have hcomb_alt :
      ((k.factorial : ℝ) * ε ^ k) *
        ∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x =
      (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
        (weakPolySemilinearDtN hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakPolySemilinearDtN hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))) -
      (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * errS S) := by
    rw [← hmain_alt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by rw [hDtN_eq S]; ring
  have hcard_pow : ((Finset.univ : Finset (Finset (Fin k))).card : ℝ) = (2 : ℝ) ^ k := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; push_cast; rfl
  have hsum_dtn : |∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
        (weakPolySemilinearDtN hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakPolySemilinearDtN hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))| ≤ (2 : ℝ) ^ k * δ := by
    calc _ ≤ ∑ S : Finset (Fin k), |(-1 : ℝ) ^ (k - S.card) *
              (weakPolySemilinearDtN hL hMa N ha_c ha_b (hgS_cd S) (hS_sm S)
                  (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
                weakPolySemilinearDtN hL hMa N hb_c hb_b (hgS_cd S) (hS_sm S)
                  (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin k), δ := Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hDtN S
      _ = (2 : ℝ) ^ k * δ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
  have hsum_err : |∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * errS S| ≤
      (2 : ℝ) ^ k * (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) *
        ε ^ (k + 1)) := by
    calc _ ≤ ∑ S : Finset (Fin k), |(-1 : ℝ) ^ (k - S.card) * errS S| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin k),
            L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1) :=
          Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herr_bd S
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
  have hfac_pos : 0 < (k.factorial : ℝ) * ε ^ k :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hε k)
  have htot : ((k.factorial : ℝ) * ε ^ k) *
        |∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x| ≤
      (2 : ℝ) ^ k * δ + (2 : ℝ) ^ k *
        (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε ^ (k + 1)) := by
    rw [← abs_of_pos hfac_pos, ← abs_mul, hcomb_alt]
    exact (abs_sub _ _).trans (add_le_add hsum_dtn hsum_err)
  have hdiv := (le_div_iff₀' hfac_pos).mpr htot
  refine hdiv.trans_eq ?_
  have hkfac_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hεk_ne : ε ^ k ≠ 0 := (pow_pos hε k).ne'
  field_simp [hkfac_ne, hεk_ne]
  rw [pow_succ]; ring

/-! ### Section 3: Fourier Ball Bound, Simultaneous Inductive Uniqueness, Optimal
`O((log(1/δ))⁻¹)` Stability, and Concrete Degree-3 Witness -/

/-- **Explicit Fourier Ball Bound at First Differing Order `k` for Polynomial Semilinear
Calderón in 3D:**
Assume `2 ≤ k ≤ N`, `a_j = b_j` on `closedBox3 L` for all `2 ≤ j < k`, and the nonlinear weak `H¹`
DtN maps differ by at most `δ * ‖h‖_{H¹}` on all small `C²` traces. For every frequency `ξ ∈ ℝ³`
and every `ε > 0` with `ε * k * exp(√3 L ‖ξ‖ / 4) ≤ polySemilinearRadius L M_a N`, writing
`B = exp(√3 L ‖ξ‖ / 4)` and `H = √(L³) * (1 + ‖ξ‖) * B`:
`‖∫_{Q_L} (a_k - b_k) exp(-i ⟪ξ, x⟫)‖ ≤
  4 * (2^k / (k! ε^k)) * (δ * H) +
  4 * (2^k / k!) * (L³ * B * polyErrConst L M_a N * (2 k B)^{k+1}) * ε`. -/
theorem poly_semilinear_calderon_fourier_bound_3D
    {L M_a ε δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (ξ : R3)
    (hsmall_eps :
      ε * (k : ℝ) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ polySemilinearRadius L M_a N) :
    let B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B
    ‖∫ x in boxSetND b3 L,
        ((a k x - b k x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤
      4 * (((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * (δ * H) +
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε) := by
  intro B H
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  set v : R3 := (-(1 / 2 : ℝ)) • ξ
  have hv_norm : ‖v‖ = ‖ξ‖ / 2 := by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]; ring
  obtain ⟨w, hvw_orth, hvw_norm⟩ := exists_ortho_same_norm_R3 v
  have hw_norm : ‖w‖ = ‖ξ‖ / 2 := hvw_norm.trans hv_norm
  have hneg_orth : ⟪v, -w⟫_ℝ = 0 := by rw [inner_neg_right, hvw_orth, neg_zero]
  have hneg_norm : ‖v‖ = ‖-w‖ := by rw [norm_neg, hvw_norm]
  have hbox_norm : ∀ x ∈ closedBox3 L, ‖x‖ ≤ Real.sqrt 3 * L / 2 := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcoord_b : ∀ j : Fin 3, |x j| ≤ L / 2 := fun j => by
        rcases hx with ⟨t, ht, rfl⟩
        have heq : (boxCoordEquiv b3 t) j = t j := by rw [← sl_inner_b3 j, boxCoordEquiv_inner]
        rw [heq]
        exact abs_le.mpr ⟨by linarith [(ht j (Set.mem_univ j)).1], (ht j (Set.mem_univ j)).2⟩
      have h0 : |x 0| ≤ L / 2 := hcoord_b 0
      have h1 : |x 1| ≤ L / 2 := hcoord_b 1
      have h2 : |x 2| ≤ L / 2 := hcoord_b 2
      have s0 : ‖x 0‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have s1 : ‖x 1‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have s2 : ‖x 2‖ ^ 2 ≤ (L / 2) ^ 2 := by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hnn : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq hnn
  have hexp_b : ∀ (w' : R3), ‖w'‖ = ‖ξ‖ / 2 → ∀ x ∈ closedBox3 L,
      Real.exp ⟪w', x⟫_ℝ ≤ B := fun w' hw' x hx => by
    dsimp only [B]
    refine Real.exp_le_exp.mpr ?_
    calc ⟪w', x⟫_ℝ ≤ |⟪w', x⟫_ℝ| := le_abs_self _
      _ ≤ ‖w'‖ * ‖x‖ := abs_real_inner_le_norm w' x
      _ ≤ (‖ξ‖ / 2) * (Real.sqrt 3 * L / 2) := by
          rw [hw']; exact mul_le_mul_of_nonneg_left (hbox_norm x hx) (by positivity)
      _ = Real.sqrt 3 * L * ‖ξ‖ / 4 := by ring
  have hcos_b : ∀ (w' : R3), ‖w'‖ = ‖ξ‖ / 2 → ∀ x ∈ closedBox3 L,
      |harmCosExp v w' x| ≤ B := fun w' hw' x hx => by
    unfold harmCosExp
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ⟪w', x⟫_ℝ * |Real.cos ⟪v, x⟫_ℝ|
        ≤ Real.exp ⟪w', x⟫_ℝ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp ⟪w', x⟫_ℝ := mul_one _
      _ ≤ B := hexp_b w' hw' x hx
  have hsin_b : ∀ (w' : R3), ‖w'‖ = ‖ξ‖ / 2 → ∀ x ∈ closedBox3 L,
      |harmSinExp v w' x| ≤ B := fun w' hw' x hx => by
    unfold harmSinExp
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ⟪w', x⟫_ℝ * |Real.sin ⟪v, x⟫_ℝ|
        ≤ Real.exp ⟪w', x⟫_ℝ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ = Real.exp ⟪w', x⟫_ℝ := mul_one _
      _ ≤ B := hexp_b w' hw' x hx
  have h1_le_B : 1 ≤ B := by dsimp only [B]; exact Real.one_le_exp (by positivity)
  have hH1_bd : ∀ (f₀ : R3 → ℝ) (hf₀ : ContDiff ℝ 2 f₀),
      (∀ x ∈ closedBox3 L, |f₀ x| ≤ B) →
      (∀ x ∈ closedBox3 L, ∑ j : Fin 3, (gradVec f₀ x j) ^ 2 ≤ ‖ξ‖ ^ 2 * B ^ 2) →
      ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ≤ H := by
    intro f₀ hf₀ hfb hgb
    have hsq : ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ^ 2 ≤ H ^ 2 := by
      rw [h1_norm_sq_eq L (embH1 L hL f₀ (hf₀.of_le (by norm_num))),
        h1ValNormSq_embH1 hL (hf₀.of_le (by norm_num)),
        h1GradNormSq_embH1 hL (hf₀.of_le (by norm_num))]
      have hval_le : ∫ x in boxSetND b3 L, f₀ x ^ 2 ≤ L ^ 3 * B ^ 2 := by
        have hle := setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L (f := fun x => f₀ x ^ 2)
            (hf₀.continuous.pow 2))
          (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
          (measurableSet_boxSetND b3 L)
          (fun x hx => by
            have h := hfb x (boxSetND_subset_closedBox3 L hx)
            have hs := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at hs)
        have hvol : ∫ _x in boxSetND b3 L, B ^ 2 = L ^ 3 * B ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
        linarith
      have hgrad_le : ∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec f₀ x j) ^ 2 ≤
          L ^ 3 * (‖ξ‖ ^ 2 * B ^ 2) := by
        have hcg : Continuous (fun x : R3 => ∑ j : Fin 3, (gradVec f₀ x j) ^ 2) :=
          sl_cont_finset_sum Finset.univ fun j _ =>
            (continuous_gradVec_coord_h1 (hf₀.of_le (by norm_num)) j).pow 2
        have hle := setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L hcg)
          (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
          (measurableSet_boxSetND b3 L)
          (fun x hx => hgb x (boxSetND_subset_closedBox3 L hx))
        have hvol : ∫ _x in boxSetND b3 L, ‖ξ‖ ^ 2 * B ^ 2 = L ^ 3 * (‖ξ‖ ^ 2 * B ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
        linarith
      dsimp only [H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1ξ : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      have hmul := mul_le_mul_of_nonneg_left h1ξ (mul_nonneg (pow_pos hL 3).le (sq_nonneg B))
      linarith
    have hH_nn : 0 ≤ H := by dsimp only [H, B]; positivity
    calc ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖
        = Real.sqrt (‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt hsq
      _ = H := Real.sqrt_sq hH_nn
  have hgrad_cos : ∀ x ∈ closedBox3 L,
      ∑ j : Fin 3, (gradVec (harmCosExp v w) x j) ^ 2 ≤ ‖ξ‖ ^ 2 * B ^ 2 := fun x hx => by
    have hpt : ∀ j : Fin 3, gradVec (harmCosExp v w) x j =
        w j * harmCosExp v w x - v j * harmSinExp v w x := fun j => by
      have h1 : gradVec (harmCosExp v w) x j = dirDerivR b3 j (harmCosExp v w) x := by
        simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      rw [h1, dirDerivR_harmCosExp]
    simp_rw [hpt]
    have hsq_j : ∀ j : Fin 3, (w j * harmCosExp v w x - v j * harmSinExp v w x) ^ 2 ≤
        2 * (w j ^ 2 + v j ^ 2) * B ^ 2 := fun j => by
      have h1 : (w j * harmCosExp v w x - v j * harmSinExp v w x) ^ 2 ≤
          2 * ((w j * harmCosExp v w x) ^ 2 + (v j * harmSinExp v w x) ^ 2) := by
        nlinarith [sq_nonneg (w j * harmCosExp v w x + v j * harmSinExp v w x)]
      have hc2 : (harmCosExp v w x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcos_b w hw_norm x hx) 2; rwa [sq_abs] at h
      have hs2 : (harmSinExp v w x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hsin_b w hw_norm x hx) 2; rwa [sq_abs] at h
      have h2 : (w j * harmCosExp v w x) ^ 2 ≤ w j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
      have h3 : (v j * harmSinExp v w x) ^ 2 ≤ v j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      linarith
    calc ∑ j : Fin 3, (w j * harmCosExp v w x - v j * harmSinExp v w x) ^ 2
        ≤ ∑ j : Fin 3, 2 * (w j ^ 2 + v j ^ 2) * B ^ 2 := Finset.sum_le_sum fun j _ => hsq_j j
      _ = 2 * ((∑ j : Fin 3, w j ^ 2) + (∑ j : Fin 3, v j ^ 2)) * B ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2) * B ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq v]
          simp [Real.norm_eq_abs, sq_abs]
      _ = ‖ξ‖ ^ 2 * B ^ 2 := by rw [hw_norm, hv_norm]; ring
  have hgrad_sin : ∀ x ∈ closedBox3 L,
      ∑ j : Fin 3, (gradVec (harmSinExp v w) x j) ^ 2 ≤ ‖ξ‖ ^ 2 * B ^ 2 := fun x hx => by
    have hpt : ∀ j : Fin 3, gradVec (harmSinExp v w) x j =
        w j * harmSinExp v w x + v j * harmCosExp v w x := fun j => by
      have h1 : gradVec (harmSinExp v w) x j = dirDerivR b3 j (harmSinExp v w) x := by
        simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      rw [h1, dirDerivR_harmSinExp]
    simp_rw [hpt]
    have hsq_j : ∀ j : Fin 3, (w j * harmSinExp v w x + v j * harmCosExp v w x) ^ 2 ≤
        2 * (w j ^ 2 + v j ^ 2) * B ^ 2 := fun j => by
      have h1 : (w j * harmSinExp v w x + v j * harmCosExp v w x) ^ 2 ≤
          2 * ((w j * harmSinExp v w x) ^ 2 + (v j * harmCosExp v w x) ^ 2) := by
        nlinarith [sq_nonneg (w j * harmSinExp v w x - v j * harmCosExp v w x)]
      have hc2 : (harmCosExp v w x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcos_b w hw_norm x hx) 2; rwa [sq_abs] at h
      have hs2 : (harmSinExp v w x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hsin_b w hw_norm x hx) 2; rwa [sq_abs] at h
      have h2 : (w j * harmSinExp v w x) ^ 2 ≤ w j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      have h3 : (v j * harmCosExp v w x) ^ 2 ≤ v j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
      linarith
    calc ∑ j : Fin 3, (w j * harmSinExp v w x + v j * harmCosExp v w x) ^ 2
        ≤ ∑ j : Fin 3, 2 * (w j ^ 2 + v j ^ 2) * B ^ 2 := Finset.sum_le_sum fun j _ => hsq_j j
      _ = 2 * ((∑ j : Fin 3, w j ^ 2) + (∑ j : Fin 3, v j ^ 2)) * B ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2) * B ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq v]
          simp [Real.norm_eq_abs, sq_abs]
      _ = ‖ξ‖ ^ 2 * B ^ 2 := by rw [hw_norm, hv_norm]; ring
  set Bound := ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * (δ * H) +
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε
  have hpair : ∀ (f₀ g₁ : R3 → ℝ) (hf₀ : ContDiff ℝ 2 f₀) (hg₁ : ContDiff ℝ 2 g₁),
      (∀ x ∈ closedBox3 L, laplacianR f₀ x = 0) →
      (∀ x ∈ closedBox3 L, laplacianR g₁ x = 0) →
      (∀ x ∈ closedBox3 L, |f₀ x| ≤ B) →
      (∀ x ∈ closedBox3 L, |g₁ x| ≤ B) →
      ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ≤ H →
      |∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * g₁ x| ≤ Bound := by
    intro f₀ g₁ hf₀ hg₁ hf₀_h hg₁_h hf₀_b hg₁_b hf₀_H
    let j0 : Fin k := ⟨0, by omega⟩
    let f : Fin k → R3 → ℝ := fun j => if j = j0 then g₁ else fun _ => 1
    have hprod_eq : ∀ x : R3, ∏ j : Fin k, f j x = g₁ x := fun x => by
      rw [Finset.prod_eq_single j0]
      · simp [f]
      · intro j _ hj; simp [f, hj]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hf_cd : ∀ j : Fin k, ContDiff ℝ 2 (f j) := fun j => by
      dsimp only [f]; split_ifs
      · exact hg₁
      · exact contDiff_const
    have hf_harm : ∀ j : Fin k, ∀ x ∈ closedBox3 L, laplacianR (f j) x = 0 := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_h x hx
      · unfold laplacianR dirDerivR; simp
    have hf_b : ∀ j : Fin k, ∀ x ∈ closedBox3 L, |f j x| ≤ B := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_b x hx
      · simpa using h1_le_B
    have hlin := poly_semilinear_higher_order_linearization_bound hL hMa (Real.exp_pos _).le hε
      (mul_nonneg hδ (by dsimp only [H, B]; positivity)) hk2 hkN ha_c hb_c ha_b hb_b hagree
      hf₀ hf₀_h hf₀_b hf_cd hf_harm hf_b hsmall_eps
      (fun S => (hDtN _ f₀ _ hf₀ _).trans (mul_le_mul_of_nonneg_left hf₀_H hδ))
    simpa [hprod_eq, Bound] using hlin
  have hcc := hpair (harmCosExp v w) (harmCosExp v (-w))
    (contDiff_harmCosExp v w) (contDiff_harmCosExp v (-w))
    (fun x _ => laplacianR_harmCosExp_eq_zero hvw_orth hvw_norm.symm x)
    (fun x _ => laplacianR_harmCosExp_eq_zero hneg_orth hneg_norm x)
    (hcos_b w hw_norm) (hcos_b (-w) (by rw [norm_neg]; exact hw_norm))
    (hH1_bd _ (contDiff_harmCosExp v w) (hcos_b w hw_norm) hgrad_cos)
  have hss := hpair (harmSinExp v w) (harmSinExp v (-w))
    (contDiff_harmSinExp v w) (contDiff_harmSinExp v (-w))
    (fun x _ => laplacianR_harmSinExp_eq_zero hvw_orth hvw_norm.symm x)
    (fun x _ => laplacianR_harmSinExp_eq_zero hneg_orth hneg_norm x)
    (hsin_b w hw_norm) (hsin_b (-w) (by rw [norm_neg]; exact hw_norm))
    (hH1_bd _ (contDiff_harmSinExp v w) (hsin_b w hw_norm) hgrad_sin)
  have hcs := hpair (harmCosExp v w) (harmSinExp v (-w))
    (contDiff_harmCosExp v w) (contDiff_harmSinExp v (-w))
    (fun x _ => laplacianR_harmCosExp_eq_zero hvw_orth hvw_norm.symm x)
    (fun x _ => laplacianR_harmSinExp_eq_zero hneg_orth hneg_norm x)
    (hcos_b w hw_norm) (hsin_b (-w) (by rw [norm_neg]; exact hw_norm))
    (hH1_bd _ (contDiff_harmCosExp v w) (hcos_b w hw_norm) hgrad_cos)
  have hsc := hpair (harmSinExp v w) (harmCosExp v (-w))
    (contDiff_harmSinExp v w) (contDiff_harmCosExp v (-w))
    (fun x _ => laplacianR_harmSinExp_eq_zero hvw_orth hvw_norm.symm x)
    (fun x _ => laplacianR_harmCosExp_eq_zero hneg_orth hneg_norm x)
    (hsin_b w hw_norm) (hcos_b (-w) (by rw [norm_neg]; exact hw_norm))
    (hH1_bd _ (contDiff_harmSinExp v w) (hsin_b w hw_norm) hgrad_sin)
  have htrig_cos : ∀ x : R3, Real.cos ⟪ξ, x⟫_ℝ =
      harmCosExp v w x * harmCosExp v (-w) x - harmSinExp v w x * harmSinExp v (-w) x := fun x => by
    unfold harmCosExp harmSinExp
    have hexp1 : Real.exp ⟪w, x⟫_ℝ * Real.exp ⟪-w, x⟫_ℝ = 1 := by
      rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
    have h2v : 2 * ⟪v, x⟫_ℝ = -⟪ξ, x⟫_ℝ := by
      dsimp only [v]; rw [inner_smul_left]; simp
    calc Real.cos ⟪ξ, x⟫_ℝ = Real.cos (-⟪ξ, x⟫_ℝ) := (Real.cos_neg _).symm
      _ = Real.cos (2 * ⟪v, x⟫_ℝ) := by rw [h2v]
      _ = Real.cos (⟪v, x⟫_ℝ + ⟪v, x⟫_ℝ) := by rw [two_mul]
      _ = Real.cos ⟪v, x⟫_ℝ * Real.cos ⟪v, x⟫_ℝ - Real.sin ⟪v, x⟫_ℝ * Real.sin ⟪v, x⟫_ℝ :=
          Real.cos_add _ _
      _ = (Real.exp ⟪w, x⟫_ℝ * Real.exp ⟪-w, x⟫_ℝ) *
            (Real.cos ⟪v, x⟫_ℝ * Real.cos ⟪v, x⟫_ℝ - Real.sin ⟪v, x⟫_ℝ * Real.sin ⟪v, x⟫_ℝ) := by
          rw [hexp1, one_mul]
      _ = _ := by ring
  have htrig_sin : ∀ x : R3, -Real.sin ⟪ξ, x⟫_ℝ =
      harmCosExp v w x * harmSinExp v (-w) x + harmSinExp v w x * harmCosExp v (-w) x := fun x => by
    unfold harmCosExp harmSinExp
    have hexp1 : Real.exp ⟪w, x⟫_ℝ * Real.exp ⟪-w, x⟫_ℝ = 1 := by
      rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
    have h2v : 2 * ⟪v, x⟫_ℝ = -⟪ξ, x⟫_ℝ := by
      dsimp only [v]; rw [inner_smul_left]; simp
    calc -Real.sin ⟪ξ, x⟫_ℝ = Real.sin (-⟪ξ, x⟫_ℝ) := (Real.sin_neg _).symm
      _ = Real.sin (2 * ⟪v, x⟫_ℝ) := by rw [h2v]
      _ = Real.sin (⟪v, x⟫_ℝ + ⟪v, x⟫_ℝ) := by rw [two_mul]
      _ = Real.sin ⟪v, x⟫_ℝ * Real.cos ⟪v, x⟫_ℝ + Real.cos ⟪v, x⟫_ℝ * Real.sin ⟪v, x⟫_ℝ :=
          Real.sin_add _ _
      _ = (Real.exp ⟪w, x⟫_ℝ * Real.exp ⟪-w, x⟫_ℝ) *
            (Real.sin ⟪v, x⟫_ℝ * Real.cos ⟪v, x⟫_ℝ + Real.cos ⟪v, x⟫_ℝ * Real.sin ⟪v, x⟫_ℝ) := by
          rw [hexp1, one_mul]
      _ = _ := by ring
  set I_re := ∫ x in boxSetND b3 L, (a k x - b k x) * Real.cos ⟪ξ, x⟫_ℝ
  set I_im := ∫ x in boxSetND b3 L, (a k x - b k x) * (-Real.sin ⟪ξ, x⟫_ℝ)
  have hC_eq : ∫ x in boxSetND b3 L,
      ((a k x - b k x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
      (I_re : ℂ) + (I_im : ℂ) * Complex.I := by
    have hpt : ∀ x : R3,
        ((a k x - b k x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
          (((a k x - b k x) * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) +
          (((a k x - b k x) * (-Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := fun x => by
      have harg : -Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : R3 => (((a k x - b k x) * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((ha_c k hk_mem).sub (hb_c k hk_mem)).mul
          (Real.continuous_cos.comp (innerSL ℝ ξ).continuous))
    have hc2 : Continuous (fun x : R3 =>
      (((a k x - b k x) * (-Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (((ha_c k hk_mem).sub (hb_c k hk_mem)).mul
          (Real.continuous_sin.comp (innerSL ℝ ξ).continuous).neg)).mul continuous_const
    rw [integral_add (integrableOn_boxSetND_of_continuousC b3 L hc1)
      (integrableOn_boxSetND_of_continuousC b3 L hc2), integral_mul_const]
    have hre_c : ∫ x in boxSetND b3 L, (((a k x - b k x) * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) =
        (I_re : ℂ) := integral_ofReal
    have him_c : ∫ x in boxSetND b3 L, (((a k x - b k x) * (-Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) =
        (I_im : ℂ) := integral_ofReal
    rw [hre_c, him_c]
  have hIre_bd : |I_re| ≤ 2 * Bound := by
    have heq : I_re =
        (∫ x in boxSetND b3 L, (a k x - b k x) * harmCosExp v w x * harmCosExp v (-w) x) -
        (∫ x in boxSetND b3 L, (a k x - b k x) * harmSinExp v w x * harmSinExp v (-w) x) := by
      rw [← integral_sub
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (a k x - b k x) * harmCosExp v w x * harmCosExp v (-w) x)
          ((((ha_c k hk_mem).sub (hb_c k hk_mem)).mul (contDiff_harmCosExp v w).continuous).mul
            (contDiff_harmCosExp v (-w)).continuous))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (a k x - b k x) * harmSinExp v w x * harmSinExp v (-w) x)
          ((((ha_c k hk_mem).sub (hb_c k hk_mem)).mul (contDiff_harmSinExp v w).continuous).mul
            (contDiff_harmSinExp v (-w)).continuous))]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [htrig_cos x]; ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hcc, hss])
  have hIim_bd : |I_im| ≤ 2 * Bound := by
    have heq : I_im =
        (∫ x in boxSetND b3 L, (a k x - b k x) * harmCosExp v w x * harmSinExp v (-w) x) +
        (∫ x in boxSetND b3 L, (a k x - b k x) * harmSinExp v w x * harmCosExp v (-w) x) := by
      rw [← integral_add
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (a k x - b k x) * harmCosExp v w x * harmSinExp v (-w) x)
          ((((ha_c k hk_mem).sub (hb_c k hk_mem)).mul (contDiff_harmCosExp v w).continuous).mul
            (contDiff_harmSinExp v (-w)).continuous))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (a k x - b k x) * harmSinExp v w x * harmCosExp v (-w) x)
          ((((ha_c k hk_mem).sub (hb_c k hk_mem)).mul (contDiff_harmSinExp v w).continuous).mul
            (contDiff_harmCosExp v (-w)).continuous))]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [htrig_sin x]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith [hcs, hsc])
  rw [hC_eq]
  calc ‖(I_re : ℂ) + (I_im : ℂ) * Complex.I‖
      ≤ ‖(I_re : ℂ)‖ + ‖(I_im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |I_re| + |I_im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * Bound + 2 * Bound := add_le_add hIre_bd hIim_bd
    _ = 4 * Bound := by ring

/-- **Inductive Recovery Step for Coefficient `k`:** if `a_j = b_j` for all `2 ≤ j < k` and the
polynomial semilinear weak `H¹` DtN maps agree, then `a_k = b_k` on `closedBox3 L`. -/
lemma poly_semilinear_calderon_step_uniqueness_3D
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a k x = b k x := by
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hDtN_zero : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      0 * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun g h hg hh hsm => by
    rw [hDtN g h hg hh hsm, sub_self, abs_zero, zero_mul]
  have hFour_zero : ∀ ξ : R3,
      ∫ x in boxSetND b3 L, ((a k x - b k x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) = 0 := fun ξ => by
    set B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
    set C_err : ℝ := 4 * (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)))
    have hB_pos : 0 < B := Real.exp_pos _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hCerr_nn : 0 ≤ C_err := by
      dsimp only [C_err]
      have hpe := polyErrConst_nonneg (L := L) hMa N
      positivity
    have hnorm_zero : ‖∫ x in boxSetND b3 L, ((a k x - b k x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      set ε : ℝ := min (polySemilinearRadius L M_a N / ((k : ℝ) * B)) (η / (C_err + 1))
      have hε_pos : 0 < ε :=
        lt_min (div_pos (polySemilinearRadius_pos hMa N) (mul_pos hk_pos hB_pos))
          (div_pos hη (by linarith))
      have hsmall : ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N := by
        calc ε * (k : ℝ) * B = ε * ((k : ℝ) * B) := by ring
          _ ≤ (polySemilinearRadius L M_a N / ((k : ℝ) * B)) * ((k : ℝ) * B) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hk_pos hB_pos).le
          _ = polySemilinearRadius L M_a N := div_mul_cancel₀ _ (mul_pos hk_pos hB_pos).ne'
      have hfb := poly_semilinear_calderon_fourier_bound_3D hL hMa hε_pos le_rfl hk2 hkN
        ha_c hb_c ha_b hb_b hagree hDtN_zero ξ hsmall
      dsimp only at hfb
      have hbd : 4 * (((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) *
            (0 * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) +
          ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε) =
          C_err * ε := by dsimp only [C_err]; ring
      rw [hbd] at hfb
      have hCε : C_err * ε ≤ η := by
        calc C_err * ε ≤ (C_err + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
          _ ≤ (C_err + 1) * (η / (C_err + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          _ = η := mul_div_cancel₀ _ (by linarith)
      linarith
    exact norm_le_zero_iff.mp hnorm_zero
  have hboxF : ∀ ξ : R3, boxFourier3D L (fun x => a k x - b k x) (-ξ) = 0 := fun ξ => by
    unfold boxFourier3D
    have heq : (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫_ℝ : ℂ)) * ((a k x - b k x : ℝ) : ℂ)) =
        ∫ x in boxSetND b3 L, ((a k x - b k x : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪-ξ, x⟫_ℝ : ℂ)) := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [mul_comm]
      congr 2
      rw [neg_neg, inner_neg_left]; push_cast; ring
    exact heq.trans (hFour_zero (-ξ))
  have hzero := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL (f := fun x => a k x - b k x)
    ((ha_c k hk_mem).sub (hb_c k hk_mem))
    hboxF
  intro x hx
  have h := hzero x hx
  linarith

/-- **HEADLINE THEOREM 1 (Feizmohammadi–Oksanen / LLLS Simultaneous Inductive Uniqueness for
Realizable Weak `H¹ ∩ C` Polynomial Semilinear Calderón `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` in 3D):**
For ANY degree `N ≥ 2` and ANY two continuous signed polynomial nonlinearities
`a_2, …, a_N, b_2, …, b_N ∈ C(closedBox3 L)` (ZERO positivity, ZERO smallness, ZERO `C²` regularity
on ANY coefficient!), if their nonlinear weak `H¹` Dirichlet-to-Neumann maps agree on all small `C²`
traces and `C²` test functions, then **`a_k x = b_k x` simultaneously for EVERY `2 ≤ k ≤ N` and
EVERY `x ∈ closedBox3 L`**! -/
theorem poly_semilinear_calderon_simultaneous_uniqueness_3D
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_mem
    have ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk_mem
    have hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x := fun j hj2 hjk =>
      ih j hjk (Finset.mem_Icc.mpr ⟨hj2, le_trans hjk.le hkN⟩)
    exact poly_semilinear_calderon_step_uniqueness_3D hL hMa hk2 hkN ha_c hb_c ha_b hb_b hagree hDtN

private lemma rpow_four_mul_exp_neg_div_4k_le {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    t ^ 4 * Real.exp (-t / (4 * (k : ℝ))) ≤ 6144 * (k : ℝ) ^ 4 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h4 := Real.pow_div_factorial_le_exp (t / (4 * (k : ℝ))) (by positivity) 4
  have hlb : t ^ 4 / (6144 * (k : ℝ) ^ 4) ≤ Real.exp (t / (4 * (k : ℝ))) := by
    have hrew : (t / (4 * (k : ℝ))) ^ 4 / (Nat.factorial 4 : ℝ) = t ^ 4 / (6144 * (k : ℝ) ^ 4) := by
      norm_num [Nat.factorial]; ring
    linarith
  have hneg : Real.exp (-t / (4 * (k : ℝ))) = (Real.exp (t / (4 * (k : ℝ))))⁻¹ := by
    rw [show (-t / (4 * (k : ℝ)) : ℝ) = -(t / (4 * (k : ℝ))) by ring, Real.exp_neg]
  rw [hneg]
  have hinv := inv_anti₀ (by positivity : 0 < t ^ 4 / (6144 * (k : ℝ) ^ 4)) hlb
  rw [inv_div] at hinv
  calc t ^ 4 * (Real.exp (t / (4 * (k : ℝ))))⁻¹
      ≤ t ^ 4 * (6144 * (k : ℝ) ^ 4 / t ^ 4) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 6144 * (k : ℝ) ^ 4 := mul_div_cancel₀ _ (pow_pos ht 4).ne'

/-- **HEADLINE THEOREM 2 (Optimal `O((log(1/δ))⁻¹)` Logarithmic `H⁻¹(Q_L)` Stability at First
Differing Order `k` for Polynomial Semilinear Calderón in 3D):**
For ANY `2 ≤ k ≤ N`, ANY `0 < δ ≤ 1 / 4`, ANY two continuous signed polynomial nonlinearities
agreeing below order `k` (`a_j = b_j` for `2 ≤ j < k`) whose weak `H¹` DtN maps differ by at most
`δ * ‖h‖_{H¹}`, and EVERY `C²` test function `φ` supported in `Q_L`:
`|∫_{Q_L} (a_k - b_k) φ| ≤ C_poly_stab(L, M_a, N, k) * (log(1/δ))⁻¹ * ‖φ‖_{H¹(Q_L)}`! -/
theorem poly_semilinear_calderon_log_stability_3D
    {L M_a δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) :
    let D : ℝ := 8 * (k : ℝ) * ((k : ℝ) + 2) * L
    let t₀ : ℝ := 4 * (k : ℝ) * ((k : ℝ) / polySemilinearRadius L M_a N + 1)
    let K_lin : ℝ := 4 * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      (Real.sqrt (L ^ 3) + L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))
    let C_asym : ℝ := 6144 * (k : ℝ) ^ 4 * K_lin * (1 + 1 / D) / ((D * Real.pi) ^ (3 / 2 : ℝ)) +
      2 * M_a * Real.sqrt (L ^ 3) * D
    let C_poly : ℝ := max C_asym (2 * M_a * Real.sqrt (L ^ 3) * max t₀ 1)
    |∫ x in boxSetND b3 L, (a k x - b k x) * φ x| ≤
      C_poly * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D t₀ K_lin C_asym C_poly
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hpe_nn : 0 ≤ polyErrConst L M_a N := polyErrConst_nonneg hMa N
  set t : ℝ := Real.log (1 / δ)
  have ht_ge_one : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hK_nn : 0 ≤ K_lin := by dsimp only [K_lin]; positivity
  have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  by_cases ht_big : t₀ ≤ t
  · -- Asymptotic regime `t ≥ t₀`: set `R_cut = t / D`, `ε = exp(-t / (2 k))`!
    set R_cut : ℝ := t / D
    have hR_pos : 0 < R_cut := div_pos ht_pos hD_pos
    set ε : ℝ := Real.exp (-t / (2 * (k : ℝ)))
    have hε_pos : 0 < ε := Real.exp_pos _
    have hR_exp_bound : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        Real.sqrt 3 * L * ‖ξ‖ / 4 ≤ t / (4 * (k : ℝ) * ((k : ℝ) + 2)) := fun ξ hξ => by
      have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt 3 * L * ‖ξ‖ / 4
          ≤ 2 * L * R_cut / 4 := by
            gcongr
        _ = t / (16 * (k : ℝ) * ((k : ℝ) + 2)) := by
            dsimp only [R_cut, D]; field_simp [hL.ne', hk_pos.ne']; ring
        _ ≤ t / (4 * (k : ℝ) * ((k : ℝ) + 2)) := by
            apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
            nlinarith [hk_pos]
    have hsmall_at : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ε * (k : ℝ) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ polySemilinearRadius L M_a N := by
      intro ξ hξ
      have hB_le : Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ Real.exp (t / (4 * (k : ℝ))) := by
        apply Real.exp_le_exp.mpr
        refine (hR_exp_bound ξ hξ).trans ?_
        apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
        nlinarith [hk_pos]
      have hprod : ε * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4) ≤ Real.exp (-t / (4 * (k : ℝ))) := by
        calc ε * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
            ≤ Real.exp (-t / (2 * (k : ℝ))) * Real.exp (t / (4 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hB_le hε_pos.le
          _ = Real.exp (-t / (4 * (k : ℝ))) := by
              rw [← Real.exp_add]; congr 1; field_simp [hk_pos.ne']; ring
      have hRrad_pos : 0 < polySemilinearRadius L M_a N := polySemilinearRadius_pos hMa N
      have hexp_inv : Real.exp (-t / (4 * (k : ℝ))) ≤ polySemilinearRadius L M_a N / (k : ℝ) := by
        have h1 : (k : ℝ) / polySemilinearRadius L M_a N ≤ t / (4 * (k : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
          dsimp only [t₀] at ht_big; linarith
        have h2 : (k : ℝ) / polySemilinearRadius L M_a N ≤ Real.exp (t / (4 * (k : ℝ))) := by
          have hlin := Real.add_one_le_exp (t / (4 * (k : ℝ)))
          linarith
        have hneg : Real.exp (-t / (4 * (k : ℝ))) = (Real.exp (t / (4 * (k : ℝ))))⁻¹ := by
          rw [show (-t / (4 * (k : ℝ)) : ℝ) = -(t / (4 * (k : ℝ))) by ring, Real.exp_neg]
        rw [hneg]
        have hinv := inv_anti₀ (div_pos hk_pos hRrad_pos) h2
        rwa [inv_div] at hinv
      calc ε * (k : ℝ) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
          = (k : ℝ) * (ε * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)) := by ring
        _ ≤ (k : ℝ) * Real.exp (-t / (4 * (k : ℝ))) := mul_le_mul_of_nonneg_left hprod hk_pos.le
        _ ≤ (k : ℝ) * (polySemilinearRadius L M_a N / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_inv hk_pos.le
        _ = polySemilinearRadius L M_a N := mul_div_cancel₀ _ hk_pos.ne'
    set ε_R : ℝ := K_lin * (1 + R_cut) * Real.exp (-t / (4 * (k : ℝ)))
    have hε_R_nn : 0 ≤ ε_R := by dsimp only [ε_R]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => a k x - b k x) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      have hsmall_neg : ε * (k : ℝ) * Real.exp (Real.sqrt 3 * L * ‖-ξ‖ / 4) ≤
          polySemilinearRadius L M_a N := by rw [norm_neg]; exact hsmall_at ξ hξ
      have hfb := poly_semilinear_calderon_fourier_bound_3D hL hMa hε_pos hδ_pos.le hk2 hkN
        ha_c hb_c ha_b hb_b hagree hDtN (-ξ) hsmall_neg
      dsimp only at hfb
      rw [norm_neg] at hfb
      have hbox_eq : boxFourier3D L (fun x => a k x - b k x) (-ξ) =
          ∫ x in boxSetND b3 L, ((a k x - b k x : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (⟪-ξ, x⟫_ℝ : ℂ)) := by
        unfold boxFourier3D
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        rw [mul_comm]
        congr 2
        rw [neg_neg, inner_neg_left]; push_cast; ring
      rw [hbox_eq]
      set B : ℝ := Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 4)
      have hδ_eq : δ = Real.exp (-t) := by
        dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
      have hεk_eq : ε ^ k = Real.exp (-t / 2) := by
        dsimp only [ε]
        rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
      have hB_le_1 : B ≤ Real.exp (t / (4 * (k : ℝ))) := by
        dsimp only [B]
        apply Real.exp_le_exp.mpr
        refine (hR_exp_bound ξ hξ).trans ?_
        apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
        nlinarith [hk_pos]
      have hB_pow : B ^ (k + 2) ≤ Real.exp (t / (4 * (k : ℝ))) := by
        dsimp only [B]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left (hR_exp_bound ξ hξ)
          (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
        have h2 : ((k + 2 : ℕ) : ℝ) * (t / (4 * (k : ℝ) * ((k : ℝ) + 2))) =
            t / (4 * (k : ℝ)) := by
          push_cast; field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne']
        linarith
      have hterm1 : ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) *
            (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) ≤
          ((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) * (1 + R_cut) *
            Real.exp (-t / (4 * (k : ℝ))) := by
        have hfactor : δ * B / ε ^ k ≤ Real.exp (-t / (4 * (k : ℝ))) := by
          rw [hδ_eq, hεk_eq]
          have hdiv : Real.exp (-t) / Real.exp (-t / 2) = Real.exp (-t / 2) := by
            rw [← Real.exp_sub]; congr 1; ring
          calc Real.exp (-t) * B / Real.exp (-t / 2)
              = (Real.exp (-t) / Real.exp (-t / 2)) * B := by ring
            _ = Real.exp (-t / 2) * B := by rw [hdiv]
            _ ≤ Real.exp (-t / 2) * Real.exp (t / (4 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hB_le_1 (Real.exp_pos _).le
            _ = Real.exp (-t / 2 + t / (4 * (k : ℝ))) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-t / (4 * (k : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                have h1 : t / (2 * (k : ℝ)) ≤ t / 2 := by
                  apply div_le_div_of_nonneg_left ht_pos.le (by norm_num)
                  linarith
                have h2 : t / (4 * (k : ℝ)) + t / (4 * (k : ℝ)) = t / (2 * (k : ℝ)) := by
                  field_simp [hk_pos.ne']; ring
                have hn1 : -t / (4 * (k : ℝ)) = -(t / (4 * (k : ℝ))) := by ring
                have hn2 : -t / 2 = -(t / 2) := by ring
                linarith
        have h1 : 1 + ‖ξ‖ ≤ 1 + R_cut := by linarith
        calc ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) *
              (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B))
            = ((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                ((1 + ‖ξ‖) * (δ * B / ε ^ k)) := by ring
          _ ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                ((1 + R_cut) * Real.exp (-t / (4 * (k : ℝ)))) := by
              have ha := mul_le_mul h1 hfactor (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left ha (by positivity)
          _ = _ := by ring
      have hterm2 : ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε ≤
          ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) * (1 + R_cut) *
            Real.exp (-t / (4 * (k : ℝ))) := by
        have hBε : B ^ (k + 2) * ε ≤ Real.exp (-t / (4 * (k : ℝ))) := by
          calc B ^ (k + 2) * ε
              ≤ Real.exp (t / (4 * (k : ℝ))) * Real.exp (-t / (2 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_right hB_pow hε_pos.le
            _ = Real.exp (-t / (4 * (k : ℝ))) := by
                rw [← Real.exp_add]; congr 1; field_simp [hk_pos.ne']; ring
        have hrew : L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε =
            L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1) * (B ^ (k + 2) * ε) := by
          rw [mul_pow]; ring
        have h1R : 1 ≤ 1 + R_cut := by linarith
        calc ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
              (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε
            = ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
                (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
                (1 * (B ^ (k + 2) * ε)) := by rw [one_mul, mul_assoc, hrew]; ring
          _ ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
                (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
                ((1 + R_cut) * Real.exp (-t / (4 * (k : ℝ)))) := by
              have ha := mul_le_mul h1R hBε (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left ha (by positivity)
          _ = _ := by ring
      have hsum_eq : 4 * (((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) * (1 + R_cut) *
            Real.exp (-t / (4 * (k : ℝ))) +
          ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) * (1 + R_cut) *
            Real.exp (-t / (4 * (k : ℝ)))) = ε_R := by dsimp only [ε_R, K_lin]; ring
      linarith
    have hdiff_bd : ∀ x ∈ closedBox3 L, |a k x - b k x| ≤ 2 * M_a := fun x hx =>
      (abs_sub _ _).trans (by linarith [ha_b k hk_mem x hx, hb_b k hk_mem x hx])
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_a)
      hR_pos hε_R_nn ((ha_c k hk_mem).sub (hb_c k hk_mem)) hdiff_bd hlow hφ
      (fun x hx => hφ_supp x hx)
    have hlow_term : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        (6144 * (k : ℝ) ^ 4 * K_lin * (1 + 1 / D) / ((D * Real.pi) ^ (3 / 2 : ℝ))) * t⁻¹ := by
      have hR32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
          t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ) := by
        dsimp only [R_cut]
        rw [div_div, Real.div_rpow ht_pos.le (by positivity)]
      have h1R : 1 + R_cut ≤ (1 + 1 / D) * t := by
        dsimp only [R_cut]; rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
      have hcore : t * t ^ (3 / 2 : ℝ) * Real.exp (-t / (4 * (k : ℝ))) ≤
          6144 * (k : ℝ) ^ 4 * t⁻¹ := by
        have ht32 : t ^ (3 / 2 : ℝ) ≤ t ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht_ge_one (by norm_num)
        have h2 : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
        have h1 : t * t ^ (3 / 2 : ℝ) ≤ t ^ 3 := by
          rw [h2] at ht32
          have := mul_le_mul_of_nonneg_left ht32 ht_pos.le
          linarith
        have hmain : t * (t * t ^ (3 / 2 : ℝ) * Real.exp (-t / (4 * (k : ℝ)))) ≤
            6144 * (k : ℝ) ^ 4 := by
          have h3 : t * (t * t ^ (3 / 2 : ℝ)) ≤ t ^ 4 := by
            have := mul_le_mul_of_nonneg_left h1 ht_pos.le
            have : t * t ^ 3 = t ^ 4 := by ring
            linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-t / (4 * (k : ℝ)))).le
          linarith [rpow_four_mul_exp_neg_div_4k_le ht_pos hk_pos_nat]
        rw [le_mul_inv_iff₀ ht_pos]; linarith
      rw [hR32]
      dsimp only [ε_R]
      calc K_lin * (1 + R_cut) * Real.exp (-t / (4 * (k : ℝ))) *
            (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ))
          ≤ K_lin * ((1 + 1 / D) * t) * Real.exp (-t / (4 * (k : ℝ))) *
              (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ)) := by
            have hnn : 0 ≤ Real.exp (-t / (4 * (k : ℝ))) *
                (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ)) := by positivity
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1R hK_nn) hnn
            linarith
        _ = (K_lin * (1 + 1 / D) / (D * Real.pi) ^ (3 / 2 : ℝ)) *
              (t * t ^ (3 / 2 : ℝ) * Real.exp (-t / (4 * (k : ℝ)))) := by ring
        _ ≤ (K_lin * (1 + 1 / D) / (D * Real.pi) ^ (3 / 2 : ℝ)) * (6144 * (k : ℝ) ^ 4 * t⁻¹) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (6144 * (k : ℝ) ^ 4 * K_lin * (1 + 1 / D) /
              ((D * Real.pi) ^ (3 / 2 : ℝ))) * t⁻¹ := by
            ring
    have htail_term : 2 * M_a * Real.sqrt (L ^ 3) / R_cut =
        (2 * M_a * Real.sqrt (L ^ 3) * D) * t⁻¹ := by
      dsimp only [R_cut]; field_simp [ht_pos.ne', hD_pos.ne']
    have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
        C_poly * t⁻¹ := by
      have h1 : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_a * Real.sqrt (L ^ 3) / R_cut ≤
          C_asym * t⁻¹ := by
        rw [htail_term]; dsimp only [C_asym]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr ht_pos.le))
    exact hstab.trans (mul_le_mul_of_nonneg_right hcomb hφ_norm_nn)
  · -- Pre-asymptotic regime `1 ≤ t < t₀`: direct Cauchy-Schwarz on `Q_L`!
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
        rw [h1_norm_sq_eq L (embH1 L hL φ (hφ.of_le (by norm_num))),
          h1ValNormSq_embH1 hL (hφ.of_le (by norm_num))]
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
        _ = _ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hφ_norm_nn)
    have hdirect : |∫ x in boxSetND b3 L, (a k x - b k x) * φ x| ≤
        2 * M_a * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      calc |∫ x in boxSetND b3 L, (a k x - b k x) * φ x|
          ≤ ∫ x in boxSetND b3 L, |(a k x - b k x) * φ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in boxSetND b3 L, 2 * M_a * |φ x| :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR b3 L
                (f := fun x => |(a k x - b k x) * φ x|)
                (((ha_c k hk_mem).sub (hb_c k hk_mem)).mul hφ.continuous).abs)
              (integrableOn_boxSetND_of_continuousR b3 L
                (f := fun x => 2 * M_a * |φ x|) (continuous_const.mul hφ.continuous.abs))
              (measurableSet_boxSetND b3 L)
              (fun x hx => by
                rw [abs_mul]
                have ha1 := ha_b k hk_mem x (boxSetND_subset_closedBox3 L hx)
                have hb1 := hb_b k hk_mem x (boxSetND_subset_closedBox3 L hx)
                exact mul_le_mul_of_nonneg_right
                  ((abs_sub _ _).trans (by linarith)) (abs_nonneg _))
        _ = 2 * M_a * ∫ x in boxSetND b3 L, |φ x| := integral_const_mul _ _
        _ ≤ 2 * M_a * (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
            mul_le_mul_of_nonneg_left hφ_L1 (by positivity)
        _ = _ := by ring
    have ht_le : t ≤ max t₀ 1 := le_trans ht_big.le (le_max_left _ _)
    have h1_le : 1 ≤ max t₀ 1 * t⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div ht_pos]; exact ht_le
    have hC_ge : 2 * M_a * Real.sqrt (L ^ 3) ≤ C_poly * t⁻¹ := by
      calc 2 * M_a * Real.sqrt (L ^ 3)
          = 2 * M_a * Real.sqrt (L ^ 3) * 1 := (mul_one _).symm
        _ ≤ 2 * M_a * Real.sqrt (L ^ 3) * (max t₀ 1 * t⁻¹) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * M_a * Real.sqrt (L ^ 3) * max t₀ 1) * t⁻¹ := by ring
        _ ≤ C_poly * t⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr ht_pos.le)
    exact hdirect.trans (mul_le_mul_of_nonneg_right hC_ge hφ_norm_nn)

/-- **HEADLINE THEOREM 3 (Concrete Degree-3 Non-Vacuous Witness With Shared Quadratic Term and
`cornerSqTrace`):**
On `Q_1` with `N = 3`, `M_a = 1`, take two genuinely nonlinear cubic polynomials:
- `a`: `a_2 = slBump3D`, `a_3 = slBump3D` (i.e., `-Δ u + slBump3D * (u² + u³) = 0`),
- `b`: `b_2 = slBump3D`, `b_3 = 0` (i.e., `-Δ u + slBump3D * u² = 0`).
Then simultaneously:
1. They SHARE the same nonzero quadratic term (`a_2 = b_2 = slBump3D`) and differ at cubic order
   (`a_3 0 = 1 ≠ 0 = b_3 0`);
2. A nonzero rescaling `c * cornerSqTrace 1` of the corner-singularity trace admits a realizable
   weak `H¹(Q_1) ∩ C(closedBox3 1)` solution to `-Δ u + slBump3D * (u² + u³) = 0`;
3. `a` and `b` produce **DISTINCT** nonlinear weak `H¹` Dirichlet-to-Neumann maps! -/
theorem concrete_poly_semilinear_calderon_witness_3D :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : ℕ → R3 → ℝ := fun j => if j = 2 ∨ j = 3 then slBump3D else fun _ => 0
    let b : ℕ → R3 → ℝ := fun j => if j = 2 then slBump3D else fun _ => 0
    let ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
      dsimp only [a]; split_ifs
      · exact slBump3D_contDiff.continuous
      · exact continuous_const
    let hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun j _ => by
      dsimp only [b]; split_ifs
      · exact slBump3D_contDiff.continuous
      · exact continuous_const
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
    let hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |b j x| ≤ 1 := fun j _ x hx => by
      dsimp only [b]; split_ifs
      · exact hsl_b x hx
      · simp
    (a 2 = b 2 ∧ a 3 0 = 1 ∧ b 3 0 = 0) ∧
    (∃ c : ℝ, 0 < c ∧
      ∃ (hg : ContDiff ℝ 2 (fun x : R3 => c * cornerSqTrace 1 x))
        (hsm : ‖weakHarmLiftCB hL (fun x : R3 => c * cornerSqTrace 1 x) hg‖ ≤
          polySemilinearRadius 1 1 3),
        weakPolySemilinearSolH1 hL hMa 3 ha_c ha_b hg hsm -
          embH1 1 hL (fun x : R3 => c * cornerSqTrace 1 x) (hg.of_le (by norm_num)) ∈
          H10Box3 1 hL) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
       (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius 1 1 3),
      weakPolySemilinearDtN hL hMa 3 ha_c ha_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num))) ≠
        weakPolySemilinearDtN hL hMa 3 hb_c hb_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL hMa a b ha_c hb_c hsl_b ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have hw0 : slBump3D 0 = 1 := by
    unfold slBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  refine ⟨⟨by simp [a, b], by simp [a, hw0], by simp [b]⟩, ?_, ?_⟩
  · -- Part 2: Nonzero rescaling of `cornerSqTrace 1` is realizably solvable in `H¹(Q_1) ∩ C`!
    have hcorn_cd : ContDiff ℝ 2 (cornerSqTrace 1) := (contDiff_cornerSqTrace 1).of_le (by simp)
    set M₀ : ℝ := ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖
    set R₀ : ℝ := polySemilinearRadius 1 1 3
    have hR₀_pos : 0 < R₀ := polySemilinearRadius_pos hMa 3
    set c : ℝ := R₀ / (M₀ + 1)
    have hc_pos : 0 < c :=
      div_pos hR₀_pos (by linarith [norm_nonneg (weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd)])
    have hgc : ContDiff ℝ 2 (fun x : R3 => c * cornerSqTrace 1 x) := contDiff_const.mul hcorn_cd
    have hsm : ‖weakHarmLiftCB hL (fun x : R3 => c * cornerSqTrace 1 x) hgc‖ ≤ R₀ := by
      have hscale : weakHarmLiftCB hL (fun x : R3 => c * cornerSqTrace 1 x) hgc =
          c • weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd := by
        ext x
        simp only [weakHarmLiftCB, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, SemilinearCalderon3D.weakHarmLiftC]
        have hlap : laplacianR (fun y : R3 => c * cornerSqTrace 1 y) =
            fun y => c * laplacianR (cornerSqTrace 1) y := by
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
          unfold laplacianR; simp_rw [hdir, ← Finset.mul_sum]
        rw [hlap, dirichletGreenC_smul hL c]; ring
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c, M₀]
      have hM_nn : 0 ≤ ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ := norm_nonneg _
      have hle : R₀ / (‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1) *
          ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ ≤
          R₀ / (‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1) *
          (‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hR₀_pos.le (by linarith))
      rwa [div_mul_cancel₀ _ (by linarith : ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1 ≠ 0)]
        at hle
    exact ⟨c, hc_pos, hgc, hsm, weakPolySemilinearSolH1_sub_mem hL hMa 3 ha_c ha_b hgc hsm⟩
  · -- Part 3: Distinct nonlinear DtN maps via simultaneous uniqueness at `k = 3`!
    by_contra hall
    push Not at hall
    have huniq := poly_semilinear_calderon_simultaneous_uniqueness_3D hL hMa 3 ha_c hb_c ha_b hb_b
      hall 3 (by decide)
    have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      boxSetND_subset_closedBox3 1 (fun j => by simp [b3]; norm_num)
    have h0_eq := huniq 0 h0_mem
    simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
