/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D

/-!
# Curved-Metric Conjugated Normal-Operator Coercivity & Stationary-Phase Remainder (`NC-9`)

This module advances Track NC beyond `NC-8` (`NonRadialLocalNormalOperator3D`, PR #1521) by
bridging `NC-8`'s principal-symbol ellipticity (`uvScalarSymbol3D`, `uvSym2Symbol3D`) and global
`sInf` Stefanov–Uhlmann–Vasy (SUV) bootstrap toward full curved-metric operator coercivity on thin
non-radial 3D outer caps:

1. **Section 1 — Schur's Test (Discrete & General `σ`-Finite Measure Space) & Large-`λ` Coercive
   Perturbation Stability:**
   - Proves the AM–GM scaling lemma `le_sqrt_mul_of_am_gm_scaling` and applies it to establish
     exact Schur's test in BOTH discrete `Finset` form (`schur_test_finset_bilinear_bound`,
     `schur_test_finset_quadratic_bound`) and general `SFinite` measure-space integral-operator
     form (`schur_test_measure_bilinear_bound`, covering `outerShell3D`, `Icc a b`, `ℝ³`, `S²`).
   - Proves `coercive_perturbation_lower_bound` and `large_lambda_coercive_injectivity`: if a
     principal quadratic form satisfies `c₀ * E ≤ Q₀` and a curved-metric remainder satisfies
     `|R| ≤ (C_rem / √lam + C_ε * ε) * E`, then explicit thresholds `C_ε * ε ≤ c₀ / 4` and
     `(4 * C_rem / c₀) ^ 2 ≤ lam` yield `(c₀ / 2) * E ≤ Q₀ + R` and hence `Q₀ + R ≤ 0 → E = 0`.

2. **Section 2 — Exact Closed-Form Gaussian Moments & Curved-Metric `O(λ^{-1/2})` Stationary-Phase
   Approximation:**
   - Proves the exact closed-form cubic Gaussian moment `abs_cube_mul_gaussian_integral_le`
     (`≤ 4 / a ^ 2`) via FTC (`F(s) = -(s² / a + 2 / a²) * exp (-a s² / 2)`), the sharp elementary
     quadratic Gaussian moment `sq_mul_gaussian_integral_le` (`≤ 3 / (a * √a)`) via
     `0 ≤ |t| * (1 - √a * |t|) ^ 2`, and the main-term Gaussian lower bound
     `gaussian_integral_lower_bound` (`≥ 2 * exp (-1 / 2) * min τ (1 / √a)`).
   - Proves `geodesic_quadratic_trajectory_deviation_3D` (`‖γ t - (γ 0 + t • γ' 0)‖ ≤ (M₂ / 2) t²`)
     and `nonradial_grazing_cubic_phase_expansion_3D`
     (`|(Φ(γ t) - Φ(γ 0)) - (κ₀ / 2) t²| ≤ (C₃ / 6) |t|³`) directly from the curved non-radial
     geodesic ODE for ANY strictly radial-foliation convex Lipschitz-`C¹` SPD 3D metric `(g₀, Dg₀)`.
   - Proves `nonradial_curved_grazing_xray_stationary_phase_3D`: the true curved-metric conjugated
     grazing X-ray transform `conjugatedGrazingXRay3D lam (f ∘ γ) γ τ` agrees with the Euclidean
     osculating tangent Gaussian model `∫_{-τ}^{τ} exp (-λ κ₀ t² / 2) * f (γ 0 + t • γ' 0) dt` up
     to `O(1 / λ) + O(1 / λ^{3/2})` (relative error `O(1 / √λ)` vs the `Θ(1 / √λ)` main signal!).

3. **Section 3 — Large-`λ` Model-Symbol Coercivity under an Assumed Remainder Bound (Scalar &
   Full 3-Component Symmetric 2-Tensors with Schur Kernel Remainder):**
   - Adds to `NC-8`'s model-symbol bounds `uv_conjugated_normal_op_scalar_coercivity_3D` and
     `uv_conjugated_normal_op_sym2_coercivity_3D` a free real remainder `R` whose size
     `|R| ≤ (C_rem / √lam + C_ε * ε) * E` is assumed (no curved metric appears), and proves
     explicit `(ε, lam)` coercivity and that the perturbed model form has no kernel
     (`uv_curved_normal_op_scalar_coercivity_3D`, `uv_curved_normal_op_sym2_coercivity_3D`, and
     Schur-matrix `uv_curved_normal_op_sym2_schur_kernel_coercivity_3D`).

4. **Section 4 — Packaging of the `NC-8` Layer-Stripping Closure Lemma & Concrete Non-Radial
   Curved Stationary-Phase Witness:**
   - `suv_curved_coercive_global_outer_shell_rigidity_3D` packages `NC-8`'s closure lemma
     `suv_local_to_global_outer_shell_layer_stripping_3D` with `large_lambda_coercive_injectivity`.
     Its quantities `E`, `Q₀`, `R` are free real numbers, not yet connected to `g₀`, `g₁` or to
     boundary distance data, so its hypothesis is equivalent to the local cap hypothesis of the
     closure lemma (take `E = Q₀ = R = 0`). It is a restatement of that lemma, not a new rigidity
     theorem.
   - Proves exact Lipschitz constants `L_g = 1 / 4`, `L_Dg = 1 / 20` on
     `nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) and proves
     explicit `λ₀` for which the curved-metric phase + trajectory remainder is strictly `< 1 / 2`
     of the Gaussian main signal for every unit-speed grazing geodesic on `outerShell3D (1/2) 1`!
-/

open MeasureTheory Set Real
open scoped Topology
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D
open MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D

namespace MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

set_option autoImplicit false

@[expose] public section

/-! ## Section 1: Schur's Test & Large-`λ` Coercive Perturbation Stability -/

/-- **AM–GM Scaling Lemma:** if `2 * S ≤ t * A + t⁻¹ * B` holds for every `t > 0` with
`0 ≤ S, A, B`, then `S ≤ √(A * B)`. -/
theorem le_sqrt_mul_of_am_gm_scaling {S A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hscale : ∀ t > 0, 2 * S ≤ t * A + t⁻¹ * B) : S ≤ √(A * B) := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_mul, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have ht : 0 < (B + 1) / (2 * ε) := by positivity
    have h1 := hscale ((B + 1) / (2 * ε)) ht
    rw [mul_zero, zero_add, inv_div] at h1
    have hfrac : 2 * ε / (B + 1) * B ≤ 2 * ε := by
      have hB1 : 0 < B + 1 := by linarith
      have hdiv : B / (B + 1) ≤ 1 := (div_le_one hB1).2 (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ 2 * ε)
      linarith [show 2 * ε / (B + 1) * B = 2 * ε * (B / (B + 1)) by ring]
    linarith
  · by_cases hB0 : B = 0
    · subst hB0
      rw [mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have ht : 0 < 2 * ε / (A + 1) := by positivity
      have h1 := hscale (2 * ε / (A + 1)) ht
      rw [mul_zero, add_zero] at h1
      have hfrac : 2 * ε / (A + 1) * A ≤ 2 * ε := by
        have hA1 : 0 < A + 1 := by linarith
        have hdiv : A / (A + 1) ≤ 1 := (div_le_one hA1).2 (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ 2 * ε)
        linarith [show 2 * ε / (A + 1) * A = 2 * ε * (A / (A + 1)) by ring]
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hrA : 0 < √A := Real.sqrt_pos.2 hA_pos
      have hrB : 0 < √B := Real.sqrt_pos.2 hB_pos
      have h1 := hscale (√B / √A) (div_pos hrB hrA)
      have hval : √B / √A * A + (√B / √A)⁻¹ * B = 2 * √(A * B) := by
        rw [inv_div, Real.sqrt_mul hA_pos.le]
        have h1a : A / √A = √A := by rw [div_eq_iff hrA.ne', Real.mul_self_sqrt hA_pos.le]
        have h2b : B / √B = √B := by rw [div_eq_iff hrB.ne', Real.mul_self_sqrt hB_pos.le]
        calc √B / √A * A + √A / √B * B = √B * (A / √A) + √A * (B / √B) := by ring
          _ = √B * √A + √A * √B := by rw [h1a, h2b]
          _ = 2 * (√A * √B) := by ring
      linarith

/-- Elementary weighted AM–GM inequality: for `t > 0`, `2 * |a| * |b| ≤ t * a² + t⁻¹ * b²`. -/
private theorem two_mul_abs_le_weighted_sq {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    2 * |a| * |b| ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (t * |a| - |b|) ^ 2 := sq_nonneg _
  have h1 : 2 * t * |a| * |b| ≤ t ^ 2 * a ^ 2 + b ^ 2 := by
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have hdiv := div_le_div_of_nonneg_right h1 ht.le
  have hl : 2 * t * |a| * |b| / t = 2 * |a| * |b| := by field_simp [ht.ne']
  have hr : (t ^ 2 * a ^ 2 + b ^ 2) / t = t * a ^ 2 + t⁻¹ * b ^ 2 := by
    field_simp [ht.ne']
  linarith

/-- **Discrete Schur's Test (`Finset` Bilinear Operator Norm Bound):** for any matrix/kernel
`K : ι → ι → ℝ` on a finite index set `s` with row `ℓ¹` bound `M₁` and column `ℓ¹` bound `M₂`,
`|∑ i ∈ s, ∑ j ∈ s, K i j * u j * v i| ≤ √(M₁ * M₂) * √(∑ j ∈ s, u j ^ 2) * √(∑ i ∈ s, v i ^ 2)`.
-/
theorem schur_test_finset_bilinear_bound {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ)
    (u v : ι → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |K i j| ≤ M₁)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, |K i j| ≤ M₂) :
    |∑ i ∈ s, ∑ j ∈ s, K i j * u j * v i| ≤
      √(M₁ * M₂) * √(∑ j ∈ s, u j ^ 2) * √(∑ i ∈ s, v i ^ 2) := by
  set U : ℝ := ∑ j ∈ s, u j ^ 2
  set V : ℝ := ∑ i ∈ s, v i ^ 2
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscale : ∀ t > 0,
      2 * |∑ i ∈ s, ∑ j ∈ s, K i j * u j * v i| ≤ t * (M₂ * U) + t⁻¹ * (M₁ * V) := by
    intro t ht
    have htri : |∑ i ∈ s, ∑ j ∈ s, K i j * u j * v i| ≤
        ∑ i ∈ s, ∑ j ∈ s, |K i j| * (|u j| * |v i|) := by
      calc |∑ i ∈ s, ∑ j ∈ s, K i j * u j * v i|
          ≤ ∑ i ∈ s, |∑ j ∈ s, K i j * u j * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, ∑ j ∈ s, |K i j * u j * v i| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s, ∑ j ∈ s, |K i j| * (|u j| * |v i|) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_mul, mul_assoc]
    have h2 : 2 * ∑ i ∈ s, ∑ j ∈ s, |K i j| * (|u j| * |v i|) ≤
        t * (∑ i ∈ s, ∑ j ∈ s, |K i j| * u j ^ 2) +
        t⁻¹ * (∑ i ∈ s, ∑ j ∈ s, |K i j| * v i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have ham := two_mul_abs_le_weighted_sq ht (u j) (v i)
      have hm := mul_le_mul_of_nonneg_left ham (abs_nonneg (K i j))
      linarith
    have hU_bd : ∑ i ∈ s, ∑ j ∈ s, |K i j| * u j ^ 2 ≤ M₂ * U := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg (u j))
    have hV_bd : ∑ i ∈ s, ∑ j ∈ s, |K i j| * v i ^ 2 ≤ M₁ * V := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (v i))
    have hfin : t * (∑ i ∈ s, ∑ j ∈ s, |K i j| * u j ^ 2) +
        t⁻¹ * (∑ i ∈ s, ∑ j ∈ s, |K i j| * v i ^ 2) ≤ t * (M₂ * U) + t⁻¹ * (M₁ * V) :=
      add_le_add (mul_le_mul_of_nonneg_left hU_bd ht.le)
        (mul_le_mul_of_nonneg_left hV_bd (inv_nonneg.2 ht.le))
    linarith
  have hsq := le_sqrt_mul_of_am_gm_scaling (mul_nonneg hM₂ hU_nn) (mul_nonneg hM₁ hV_nn) hscale
  have hrew : √(M₂ * U * (M₁ * V)) = √(M₁ * M₂) * √U * √V := by
    rw [show M₂ * U * (M₁ * V) = (M₁ * M₂) * U * V by ring,
      Real.sqrt_mul (mul_nonneg (mul_nonneg hM₁ hM₂) hU_nn),
      Real.sqrt_mul (mul_nonneg hM₁ hM₂)]
  linarith

/-- **Discrete Schur's Test (Quadratic Form Specialization `v = u`):** -/
theorem schur_test_finset_quadratic_bound {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ)
    (u : ι → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |K i j| ≤ M₁)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, |K i j| ≤ M₂) :
    |∑ i ∈ s, ∑ j ∈ s, K i j * u j * u i| ≤ √(M₁ * M₂) * ∑ i ∈ s, u i ^ 2 := by
  have h := schur_test_finset_bilinear_bound s K u u hM₁ hM₂ hrow hcol
  have hU_nn : 0 ≤ ∑ i ∈ s, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_assoc, Real.mul_self_sqrt hU_nn] at h
  exact h

/-- **General Measure-Space Schur's Test (Integral-Operator `L²` Norm Bound):** on ANY `SFinite`
measure space `(α, μ)` (including `outerShell3D r₀ R`, `Icc a b`, `ℝ³`, and `S²`), any integral
kernel `K : α → α → ℝ` with row `L¹` bound `M₁` and column `L¹` bound `M₂` satisfies
`|∫ x, ∫ y, K x y * u y * v x ∂μ ∂μ| ≤ √(M₁ * M₂) * √(∫ y, u y ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ)`. -/
theorem schur_test_measure_bilinear_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (K : α → α → ℝ) (u v : α → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hK_uv : Integrable (Function.uncurry fun x y => K x y * u y * v x) (μ.prod μ))
    (hK_u : Integrable (Function.uncurry fun x y => |K x y| * u y ^ 2) (μ.prod μ))
    (hK_v : Integrable (Function.uncurry fun x y => |K x y| * v x ^ 2) (μ.prod μ))
    (hu_sq : Integrable (fun y => u y ^ 2) μ)
    (hv_sq : Integrable (fun x => v x ^ 2) μ)
    (hrow_int : ∀ x, Integrable (fun y => |K x y|) μ)
    (hcol_int : ∀ y, Integrable (fun x => |K x y|) μ)
    (hrow : ∀ x, ∫ y, |K x y| ∂μ ≤ M₁)
    (hcol : ∀ y, ∫ x, |K x y| ∂μ ≤ M₂) :
    |∫ x, ∫ y, K x y * u y * v x ∂μ ∂μ| ≤
      √(M₁ * M₂) * √(∫ y, u y ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ) := by
  set U : ℝ := ∫ y, u y ^ 2 ∂μ
  set V : ℝ := ∫ x, v x ^ 2 ∂μ
  have hU_nn : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hV_nn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hK_u' : Integrable (fun p : α × α => |K p.1 p.2| * u p.2 ^ 2) (μ.prod μ) := hK_u
  have hK_v' : Integrable (fun p : α × α => |K p.1 p.2| * v p.1 ^ 2) (μ.prod μ) := hK_v
  have hprod_eq : (∫ x, ∫ y, K x y * u y * v x ∂μ ∂μ) =
      ∫ p : α × α, K p.1 p.2 * u p.2 * v p.1 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (fun p : α × α => K p.1 p.2 * u p.2 * v p.1) hK_uv).symm
  have hU_bd : (∫ p : α × α, |K p.1 p.2| * u p.2 ^ 2 ∂(μ.prod μ)) ≤ M₂ * U := by
    rw [MeasureTheory.integral_prod (fun p : α × α => |K p.1 p.2| * u p.2 ^ 2) hK_u',
      MeasureTheory.integral_integral_swap hK_u]
    have hpt : ∀ y, (∫ x, |K x y| * u y ^ 2 ∂μ) ≤ M₂ * u y ^ 2 := fun y => by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg (u y))
    have hint_lhs : Integrable (fun y => ∫ x, |K x y| * u y ^ 2 ∂μ) μ :=
      hK_u.swap.integral_prod_left
    calc (∫ y, ∫ x, |K x y| * u y ^ 2 ∂μ ∂μ)
        ≤ ∫ y, M₂ * u y ^ 2 ∂μ := integral_mono hint_lhs (hu_sq.const_mul M₂) hpt
      _ = M₂ * U := integral_const_mul M₂ _
  have hV_bd : (∫ p : α × α, |K p.1 p.2| * v p.1 ^ 2 ∂(μ.prod μ)) ≤ M₁ * V := by
    rw [MeasureTheory.integral_prod (fun p : α × α => |K p.1 p.2| * v p.1 ^ 2) hK_v']
    have hpt : ∀ x, (∫ y, |K x y| * v x ^ 2 ∂μ) ≤ M₁ * v x ^ 2 := fun x => by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg (v x))
    have hint_lhs : Integrable (fun x => ∫ y, |K x y| * v x ^ 2 ∂μ) μ := hK_v.integral_prod_left
    calc (∫ x, ∫ y, |K x y| * v x ^ 2 ∂μ ∂μ)
        ≤ ∫ x, M₁ * v x ^ 2 ∂μ := integral_mono hint_lhs (hv_sq.const_mul M₁) hpt
      _ = M₁ * V := integral_const_mul M₁ _
  have _ := hrow_int
  have _ := hcol_int
  have hscale : ∀ t > 0,
      2 * |∫ x, ∫ y, K x y * u y * v x ∂μ ∂μ| ≤ t * (M₂ * U) + t⁻¹ * (M₁ * V) := by
    intro t ht
    rw [hprod_eq]
    have habs : |∫ p : α × α, K p.1 p.2 * u p.2 * v p.1 ∂(μ.prod μ)| ≤
        ∫ p : α × α, |K p.1 p.2 * u p.2 * v p.1| ∂(μ.prod μ) :=
      abs_integral_le_integral_abs
    have hpt : ∀ p : α × α,
        2 * |K p.1 p.2 * u p.2 * v p.1| ≤
          t * (|K p.1 p.2| * u p.2 ^ 2) + t⁻¹ * (|K p.1 p.2| * v p.1 ^ 2) := fun p => by
      rw [abs_mul, abs_mul]
      have ham := two_mul_abs_le_weighted_sq ht (u p.2) (v p.1)
      have hm := mul_le_mul_of_nonneg_left ham (abs_nonneg (K p.1 p.2))
      linarith
    have hint1 : Integrable (fun p : α × α => 2 * |K p.1 p.2 * u p.2 * v p.1|) (μ.prod μ) :=
      hK_uv.norm.const_mul 2
    have hint2 : Integrable (fun p : α × α =>
        t * (|K p.1 p.2| * u p.2 ^ 2) + t⁻¹ * (|K p.1 p.2| * v p.1 ^ 2)) (μ.prod μ) :=
      (hK_u'.const_mul t).add (hK_v'.const_mul t⁻¹)
    have hmono := integral_mono hint1 hint2 hpt
    rw [integral_const_mul, integral_add (hK_u'.const_mul t) (hK_v'.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hmono
    have hfin := add_le_add (mul_le_mul_of_nonneg_left hU_bd ht.le)
      (mul_le_mul_of_nonneg_left hV_bd (inv_nonneg.2 ht.le))
    linarith
  have hsq := le_sqrt_mul_of_am_gm_scaling (mul_nonneg hM₂ hU_nn) (mul_nonneg hM₁ hV_nn) hscale
  have hrew : √(M₂ * U * (M₁ * V)) = √(M₁ * M₂) * √U * √V := by
    rw [show M₂ * U * (M₁ * V) = (M₁ * M₂) * U * V by ring,
      Real.sqrt_mul (mul_nonneg (mul_nonneg hM₁ hM₂) hU_nn),
      Real.sqrt_mul (mul_nonneg hM₁ hM₂)]
  linarith

/-- **Large-`λ` Coercive Perturbation Stability:** if a principal operator satisfies `c₀ * E ≤ Q₀`
and the curved-metric / thin-cap remainder satisfies `|R| ≤ (C_rem / √lam + C_ε * ε) * E`, then
for explicit thresholds `C_ε * ε ≤ c₀ / 4` and `(4 * C_rem / c₀) ^ 2 ≤ lam` (with `lam > 0`),
the full perturbed quadratic form retains at least half the coercivity: `(c₀ / 2) * E ≤ Q₀ + R`. -/
theorem coercive_perturbation_lower_bound {c₀ C_rem C_ε ε lam E Q₀ R : ℝ}
    (hc₀ : 0 < c₀) (hCrem : 0 ≤ C_rem) (hE : 0 ≤ E) (hlam : 0 < lam)
    (hcoer : c₀ * E ≤ Q₀)
    (hrem : |R| ≤ (C_rem / √lam + C_ε * ε) * E)
    (hε_small : C_ε * ε ≤ c₀ / 4)
    (hlam_large : (4 * C_rem / c₀) ^ 2 ≤ lam) :
    (c₀ / 2) * E ≤ Q₀ + R := by
  have hrt_pos : 0 < √lam := Real.sqrt_pos.2 hlam
  have hrt_ge : 4 * C_rem / c₀ ≤ √lam := by
    have h1 := Real.sqrt_le_sqrt hlam_large
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * C_rem / c₀)] at h1
  have hrem_lam : C_rem / √lam ≤ c₀ / 4 := by
    rw [div_le_iff₀ hrt_pos]
    have h1 := mul_le_mul_of_nonneg_left hrt_ge (by positivity : (0 : ℝ) ≤ c₀ / 4)
    have h2 : c₀ / 4 * (4 * C_rem / c₀) = C_rem := by field_simp [hc₀.ne']
    linarith
  have hsum_le : (C_rem / √lam + C_ε * ε) * E ≤ (c₀ / 2) * E :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  have hR_ge : -((c₀ / 2) * E) ≤ R := by linarith [(abs_le.1 hrem).1]
  linarith

/-- **Large-`λ` Coercive Perturbation Injectivity:** under `coercive_perturbation_lower_bound`,
non-positivity `Q₀ + R ≤ 0` forces `E = 0` (given the stated thresholds). -/
theorem large_lambda_coercive_injectivity {c₀ C_rem C_ε ε lam E Q₀ R : ℝ}
    (hc₀ : 0 < c₀) (hCrem : 0 ≤ C_rem) (hE : 0 ≤ E) (hlam : 0 < lam)
    (hcoer : c₀ * E ≤ Q₀)
    (hrem : |R| ≤ (C_rem / √lam + C_ε * ε) * E)
    (hε_small : C_ε * ε ≤ c₀ / 4)
    (hlam_large : (4 * C_rem / c₀) ^ 2 ≤ lam)
    (hnonpos : Q₀ + R ≤ 0) :
    E = 0 := by
  have hlo := coercive_perturbation_lower_bound hc₀ hCrem hE hlam hcoer hrem hε_small hlam_large
  have hle : (c₀ / 2) * E ≤ 0 := hlo.trans hnonpos
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (half_pos hc₀)) hE

/-! ## Section 2: Exact Gaussian Moments & Curved-Metric `O(λ^{-1/2})` Remainder Decay -/

/-- **Exact Closed-Form Cubic Gaussian Moment Bound:** for every `a > 0` and `τ ≥ 0`,
`∫ t in (-τ)..τ, |t| ^ 3 * exp (-a * t² / 2) ≤ 4 / a ^ 2` via exact FTC with antiderivative
`F(s) = -(s² / a + 2 / a²) * exp (-a s² / 2)`. -/
theorem abs_cube_mul_gaussian_integral_le {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    (∫ t in (-τ)..τ, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) ≤ 4 / a ^ 2 := by
  have hcont : Continuous (fun t : ℝ => |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) :=
    (continuous_abs.pow 3).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hsplit : (∫ t in (-τ)..τ, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) =
      (∫ t in (-τ)..0, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) +
      (∫ t in (0 : ℝ)..τ, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-τ) 0) (hcont.intervalIntegrable 0 τ)).symm
  have hpos_val : (∫ t in (0 : ℝ)..τ, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) =
      2 / a ^ 2 - (τ ^ 2 / a + 2 / a ^ 2) * Real.exp (-(a / 2) * τ ^ 2) := by
    have hcongr : (∫ t in (0 : ℝ)..τ, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) =
        ∫ t in (0 : ℝ)..τ, t ^ 3 * Real.exp (-(a / 2) * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hτ] at ht
      rw [abs_of_nonneg ht.1]
    rw [hcongr]
    have hF : ∀ t ∈ uIcc (0 : ℝ) τ,
        HasDerivAt (fun s => -(s ^ 2 / a + 2 / a ^ 2) * Real.exp (-(a / 2) * s ^ 2))
          (t ^ 3 * Real.exp (-(a / 2) * t ^ 2)) t := fun t _ => by
      have hp : HasDerivAt (fun s : ℝ => -(s ^ 2 / a + 2 / a ^ 2)) (-(2 * t / a)) t := by
        have h1 := ((hasDerivAt_pow 2 t).div_const a).add (hasDerivAt_const t (2 / a ^ 2))
        convert h1.neg using 1
        norm_num
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(a / 2) * s ^ 2))
          (Real.exp (-(a / 2) * t ^ 2) * (-(a / 2) * (2 * t))) t := by
        have h1 : HasDerivAt (fun s : ℝ => -(a / 2) * s ^ 2) (-(a / 2) * (2 * t)) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-(a / 2))
        exact h1.exp
      convert hp.mul he using 1
      field_simp [ha.ne']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_pow 3).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable 0 τ)
    rw [hftc]
    simp only [sq, mul_zero, zero_div, zero_add, Real.exp_zero, mul_one]
    ring
  have hneg_val : (∫ t in (-τ)..0, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) =
      2 / a ^ 2 - (τ ^ 2 / a + 2 / a ^ 2) * Real.exp (-(a / 2) * τ ^ 2) := by
    have hcongr : (∫ t in (-τ)..0, |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) =
        ∫ t in (-τ)..0, (-(t ^ 3)) * Real.exp (-(a / 2) * t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (neg_nonpos.2 hτ)] at ht
      rw [abs_of_nonpos ht.2]; ring
    rw [hcongr]
    have hF : ∀ t ∈ uIcc (-τ) (0 : ℝ),
        HasDerivAt (fun s => (s ^ 2 / a + 2 / a ^ 2) * Real.exp (-(a / 2) * s ^ 2))
          ((-(t ^ 3)) * Real.exp (-(a / 2) * t ^ 2)) t := fun t _ => by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / a + 2 / a ^ 2) (2 * t / a) t := by
        have h1 := ((hasDerivAt_pow 2 t).div_const a).add (hasDerivAt_const t (2 / a ^ 2))
        convert h1 using 1
        norm_num
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(a / 2) * s ^ 2))
          (Real.exp (-(a / 2) * t ^ 2) * (-(a / 2) * (2 * t))) t := by
        have h1 : HasDerivAt (fun s : ℝ => -(a / 2) * s ^ 2) (-(a / 2) * (2 * t)) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-(a / 2))
        exact h1.exp
      convert hp.mul he using 1
      field_simp [ha.ne']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_pow 3).neg.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable (-τ) 0)
    rw [hftc]
    simp only [sq, mul_zero, zero_div, zero_add, Real.exp_zero, mul_one, neg_mul_neg]
  rw [hsplit, hpos_val, hneg_val]
  have htail : 0 ≤ (τ ^ 2 / a + 2 / a ^ 2) * Real.exp (-(a / 2) * τ ^ 2) := by positivity
  linarith [show 2 / a ^ 2 + 2 / a ^ 2 = 4 / a ^ 2 by ring]

/-- **Sharp Elementary Quadratic Gaussian Moment Bound:** for every `a > 0` and `τ ≥ 0`,
`∫ t in (-τ)..τ, t ^ 2 * exp (-a * t² / 2) ≤ 3 / (a * √a)`, proved from
`0 ≤ |t| * (1 - √a * |t|) ^ 2` plus `abs_mul_gaussian_integral_le` (`NC-8`) and
`abs_cube_mul_gaussian_integral_le` (exact scaling within `1.20x` of `√(2π) ≈ 2.5066`!). -/
theorem sq_mul_gaussian_integral_le {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    (∫ t in (-τ)..τ, t ^ 2 * Real.exp (-(a / 2) * t ^ 2)) ≤ 3 / (a * √a) := by
  have hrt : 0 < √a := Real.sqrt_pos.2 ha
  have hpt : ∀ t ∈ Icc (-τ) τ,
      t ^ 2 * Real.exp (-(a / 2) * t ^ 2) ≤
        (1 / (2 * √a)) * (|t| * Real.exp (-(a / 2) * t ^ 2)) +
        (√a / 2) * (|t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) := fun t _ => by
    have hquad : t ^ 2 ≤ (1 / (2 * √a)) * |t| + (√a / 2) * |t| ^ 3 := by
      have h0 : 0 ≤ |t| * (1 - √a * |t|) ^ 2 := mul_nonneg (abs_nonneg t) (sq_nonneg _)
      have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
      have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
      have hexp : |t| * (1 - √a * |t|) ^ 2 = |t| - 2 * √a * t ^ 2 + a * |t| ^ 3 := by
        calc |t| * (1 - √a * |t|) ^ 2
            = |t| - 2 * √a * |t| ^ 2 + √a ^ 2 * |t| ^ 3 := by ring
          _ = |t| - 2 * √a * t ^ 2 + a * |t| ^ 3 := by rw [habs2, hsq]
      have h1 : 2 * √a * t ^ 2 ≤ |t| + a * |t| ^ 3 := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * √a)
      have hl : 2 * √a * t ^ 2 / (2 * √a) = t ^ 2 := by field_simp [hrt.ne']
      have hr : (|t| + a * |t| ^ 3) / (2 * √a) =
          (1 / (2 * √a)) * |t| + (√a / 2) * |t| ^ 3 := by
        have hda : a / √a = √a := by rw [div_eq_iff hrt.ne', Real.mul_self_sqrt ha.le]
        calc (|t| + a * |t| ^ 3) / (2 * √a)
            = (1 / (2 * √a)) * |t| + (a / √a) / 2 * |t| ^ 3 := by ring
          _ = (1 / (2 * √a)) * |t| + (√a / 2) * |t| ^ 3 := by rw [hda]
      linarith
    have hm := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-(a / 2) * t ^ 2)).le
    linarith
  have hc0 : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-(a / 2) * t ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hc1 : Continuous (fun t : ℝ => |t| * Real.exp (-(a / 2) * t ^ 2)) :=
    continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hc3 : Continuous (fun t : ℝ => |t| ^ 3 * Real.exp (-(a / 2) * t ^ 2)) :=
    (continuous_abs.pow 3).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (hc0.intervalIntegrable (μ := volume) (-τ) τ)
    (((hc1.const_mul (1 / (2 * √a))).add (hc3.const_mul (√a / 2))).intervalIntegrable
      (μ := volume) (-τ) τ) hpt
  simp only [Pi.add_apply] at hmono
  rw [intervalIntegral.integral_add
      ((hc1.const_mul (1 / (2 * √a))).intervalIntegrable (μ := volume) (-τ) τ)
      ((hc3.const_mul (√a / 2)).intervalIntegrable (μ := volume) (-τ) τ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h1 := mul_le_mul_of_nonneg_left (abs_mul_gaussian_integral_le ha hτ)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * √a))
  have h3 := mul_le_mul_of_nonneg_left (abs_cube_mul_gaussian_integral_le ha hτ)
    (by positivity : (0 : ℝ) ≤ √a / 2)
  have hsum : 1 / (2 * √a) * (2 / a) + √a / 2 * (4 / a ^ 2) = 3 / (a * √a) := by
    have hda : √a / a = 1 / √a := by
      rw [div_eq_div_iff ha.ne' hrt.ne', one_mul, Real.mul_self_sqrt ha.le]
    calc 1 / (2 * √a) * (2 / a) + √a / 2 * (4 / a ^ 2)
        = 1 / (a * √a) + 2 * (√a / a) / a := by ring
      _ = 1 / (a * √a) + 2 * (1 / √a) / a := by rw [hda]
      _ = 3 / (a * √a) := by ring
  linarith

/-- **Gaussian Main-Term Lower Bound:** for `a > 0` and `τ > 0`,
`2 * exp (-1 / 2) * min τ (1 / √a) ≤ ∫ t in (-τ)..τ, exp (-a * t² / 2)`. -/
theorem gaussian_integral_lower_bound {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    2 * Real.exp (-(1 / 2)) * min τ (1 / √a) ≤
      ∫ t in (-τ)..τ, Real.exp (-(a / 2) * t ^ 2) := by
  have hrt : 0 < √a := Real.sqrt_pos.2 ha
  set δ : ℝ := min τ (1 / √a)
  have hδ_pos : 0 < δ := lt_min hτ (one_div_pos.2 hrt)
  have hδ_le_τ : δ ≤ τ := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / √a := min_le_right _ _
  have hcont : Continuous (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-τ) (-δ))
    (hcont.intervalIntegrable (μ := volume) (-δ) δ)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-τ) δ)
    (hcont.intervalIntegrable (μ := volume) δ τ)
  have hnn_l : 0 ≤ ∫ t in (-τ)..(-δ), Real.exp (-(a / 2) * t ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
  have hnn_r : 0 ≤ ∫ t in δ..τ, Real.exp (-(a / 2) * t ^ 2) :=
    intervalIntegral.integral_nonneg hδ_le_τ fun _ _ => (Real.exp_pos _).le
  have hmid_pt : ∀ t ∈ Icc (-δ) δ, Real.exp (-(1 / 2)) ≤ Real.exp (-(a / 2) * t ^ 2) :=
    fun t ht => by
      refine Real.exp_le_exp.2 ?_
      have ht_abs : |t| ≤ δ := abs_le.2 ht
      have htsq : t ^ 2 ≤ 1 / a := by
        have h1 := pow_le_pow_left₀ (abs_nonneg t) (ht_abs.trans hδ_le_inv) 2
        rw [sq_abs, one_div_pow, Real.sq_sqrt ha.le] at h1
        exact h1
      have h2 := mul_le_mul_of_nonneg_left htsq (by positivity : (0 : ℝ) ≤ a / 2)
      have h3 : a / 2 * (1 / a) = 1 / 2 := by field_simp [ha.ne']
      linarith
  have hmid := intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_const (μ := volume) (c := Real.exp (-(1 / 2))))
    (hcont.intervalIntegrable (-δ) δ) hmid_pt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  linarith [show (δ - -δ) * Real.exp (-(1 / 2)) = 2 * Real.exp (-(1 / 2)) * δ by ring]

/-- **Elementary Exponential Lip/Decay Bound:** for all `A, B : ℝ`,
`|exp (-A) - exp (-B)| ≤ |A - B| * exp (-min A B)`. -/
theorem abs_exp_neg_sub_exp_neg_le (A B : ℝ) :
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| * Real.exp (-min A B) := by
  rcases le_total A B with hAB | hBA
  · rw [min_eq_left hAB, abs_of_nonpos (sub_nonpos.2 hAB), neg_sub]
    have hge : Real.exp (-B) ≤ Real.exp (-A) := Real.exp_le_exp.2 (neg_le_neg hAB)
    rw [abs_of_nonneg (sub_nonneg.2 hge)]
    have hfac : Real.exp (-A) - Real.exp (-B) =
        Real.exp (-A) * (1 - Real.exp (-(B - A))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have hexp : 1 - Real.exp (-(B - A)) ≤ B - A := by
      have h1 := Real.add_one_le_exp (-(B - A))
      linarith
    rw [hfac]
    have hm := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-A)).le
    linarith
  · rw [min_eq_right hBA, abs_of_nonneg (sub_nonneg.2 hBA)]
    have hge : Real.exp (-A) ≤ Real.exp (-B) := Real.exp_le_exp.2 (neg_le_neg hBA)
    rw [abs_of_nonpos (sub_nonpos.2 hge), neg_sub]
    have hfac : Real.exp (-B) - Real.exp (-A) =
        Real.exp (-B) * (1 - Real.exp (-(A - B))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have hexp : 1 - Real.exp (-(A - B)) ≤ A - B := by
      have h1 := Real.add_one_le_exp (-(A - B))
      linarith
    rw [hfac]
    have hm := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-B)).le
    linarith

/-- **Curved-Metric Cubic Phase Deviation Error (`O(1 / (λ κ_min²))`):** replacing a curved
geodesic phase `φ t - φ 0 = (κ / 2) t² + O(M₃ |t|³)` (with lower convexity `≥ (κ_min / 2) t²`)
by its osculating quadratic Gaussian `-(lam * κ / 2) t²` incurs error at most
`4 * B * M₃ / (lam * κ_min ^ 2)` — a relative error of `O(1 / √lam)` vs the `Θ(1 / √lam)` main
Gaussian integral! -/
theorem curved_phase_gaussian_error_3D {lam τ κ_min κ M₃ B : ℝ} {φ f : ℝ → ℝ}
    (hlam : 0 < lam) (hτ : 0 ≤ τ) (hκ_min : 0 < κ_min) (hκ_ge : κ_min ≤ κ)
    (hM₃ : 0 ≤ M₃) (hB : 0 ≤ B)
    (hφ_c : ContinuousOn φ (Icc (-τ) τ))
    (hf_c : ContinuousOn f (Icc (-τ) τ))
    (hφ_lo : ∀ t ∈ Icc (-τ) τ, (κ_min / 2) * t ^ 2 ≤ φ t - φ 0)
    (hφ_cub : ∀ t ∈ Icc (-τ) τ, |(φ t - φ 0) - (κ / 2) * t ^ 2| ≤ M₃ * |t| ^ 3)
    (hf_bd : ∀ t ∈ Icc (-τ) τ, |f t| ≤ B) :
    |∫ t in (-τ)..τ,
        (Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)) * f t| ≤
      4 * B * M₃ / (lam * κ_min ^ 2) := by
  have hle : -τ ≤ τ := by linarith
  have hpt : ∀ t ∈ Icc (-τ) τ,
      |(Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)) * f t| ≤
        (lam * B * M₃) * (|t| ^ 3 * Real.exp (-(lam * κ_min / 2) * t ^ 2)) := fun t ht => by
    rw [abs_mul]
    have hexp_diff :
        |Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)| ≤
          lam * M₃ * |t| ^ 3 * Real.exp (-(lam * κ_min / 2) * t ^ 2) := by
      have h1 := abs_exp_neg_sub_exp_neg_le (lam * (φ t - φ 0)) (lam * ((κ / 2) * t ^ 2))
      rw [show -(lam * (φ t - φ 0)) = -lam * (φ t - φ 0) by ring,
        show -(lam * ((κ / 2) * t ^ 2)) = -(lam * κ / 2) * t ^ 2 by ring] at h1
      have hsub : |lam * (φ t - φ 0) - lam * ((κ / 2) * t ^ 2)| ≤ lam * M₃ * |t| ^ 3 := by
        rw [← mul_sub, abs_mul, abs_of_pos hlam]
        have := mul_le_mul_of_nonneg_left (hφ_cub t ht) hlam.le
        linarith
      have hmin_ge : (lam * κ_min / 2) * t ^ 2 ≤
          min (lam * (φ t - φ 0)) (lam * ((κ / 2) * t ^ 2)) := by
        refine le_min ?_ ?_
        · have := mul_le_mul_of_nonneg_left (hφ_lo t ht) hlam.le
          linarith
        · have := mul_le_mul_of_nonneg_right hκ_ge (sq_nonneg t)
          have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ lam / 2)
          linarith
      have hexp_le : Real.exp (-min (lam * (φ t - φ 0)) (lam * ((κ / 2) * t ^ 2))) ≤
          Real.exp (-(lam * κ_min / 2) * t ^ 2) :=
        Real.exp_le_exp.2 (by linarith)
      exact h1.trans (mul_le_mul hsub hexp_le (Real.exp_pos _).le (by positivity))
    have hm := mul_le_mul hexp_diff (hf_bd t ht) (abs_nonneg _) (by positivity)
    linarith
  have hint_lhs : IntervalIntegrable (fun t =>
      |(Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)) * f t|)
      volume (-τ) τ := by
    have hc_l : ContinuousOn (fun t =>
        |(Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)) * f t|)
        (Icc (-τ) τ) :=
      (((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hφ_c.sub continuousOn_const))).sub
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn).mul
          hf_c).abs
    exact hc_l.intervalIntegrable_of_Icc hle
  have hc_rhs : Continuous (fun t : ℝ => |t| ^ 3 * Real.exp (-(lam * κ_min / 2) * t ^ 2)) :=
    (continuous_abs.pow 3).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have habs_int :
      |∫ t in (-τ)..τ,
          (Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)) * f t| ≤
        ∫ t in (-τ)..τ,
          |(Real.exp (-lam * (φ t - φ 0)) - Real.exp (-(lam * κ / 2) * t ^ 2)) * f t| :=
    intervalIntegral.abs_integral_le_integral_abs hle
  have hmono := intervalIntegral.integral_mono_on hle hint_lhs
    ((hc_rhs.const_mul (lam * B * M₃)).intervalIntegrable (-τ) τ) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hcub := abs_cube_mul_gaussian_integral_le (a := lam * κ_min) (mul_pos hlam hκ_min) hτ
  have hmul := mul_le_mul_of_nonneg_left hcub (by positivity : (0 : ℝ) ≤ lam * B * M₃)
  have hsimp : lam * B * M₃ * (4 / (lam * κ_min) ^ 2) = 4 * B * M₃ / (lam * κ_min ^ 2) := by
    field_simp [hlam.ne', hκ_min.ne']
  linarith

/-- **Quadratic Geodesic Trajectory Deviation Bound (`‖γ t - (γ 0 + t • γ' 0)‖ ≤ (M₂ / 2) t²`):**
for ANY `C²` curve `γ` on `Icc (-τ) τ` (`τ ≥ 0`) with bounded acceleration `‖γ'' s‖ ≤ M₂`,
its deviation from the osculating tangent line `γ 0 + t • γ' 0` is strictly quadratic. -/
theorem geodesic_quadratic_trajectory_deviation_3D {τ M₂ : ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)} (hτ : 0 ≤ τ)
    (hγ_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ (γ' t) (Icc (-τ) τ) t)
    (hγ'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ' (γ'' t) (Icc (-τ) τ) t)
    (hacc : ∀ s ∈ Icc (-τ) τ, ‖γ'' s‖ ≤ M₂) :
    ∀ t ∈ Icc (-τ) τ, ‖γ t - (γ 0 + t • γ' 0)‖ ≤ (M₂ / 2) * t ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (γ'' 0)).trans (hacc 0 ⟨by linarith, hτ⟩)
  intro t ht
  set d : EuclideanSpace ℝ (Fin 3) := γ t - (γ 0 + t • γ' 0)
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; positivity
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    set w : EuclideanSpace ℝ (Fin 3) := (1 / ‖d‖) • d
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hd_pos.le)]
      field_simp [hd_pos.ne']
    have hw_d : inner ℝ w d = ‖d‖ := by
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hd_pos.ne']
    let h : ℝ → ℝ := fun s => inner ℝ w (γ s - (γ 0 + s • γ' 0))
    let h' : ℝ → ℝ := fun s => inner ℝ w (γ' s - γ' 0)
    let h'' : ℝ → ℝ := fun s => inner ℝ w (γ'' s)
    have hh_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt h (h' s) (Icc (-τ) τ) s := fun s hs => by
      have hlin : HasDerivWithinAt (fun u : ℝ => γ 0 + u • γ' 0) (γ' 0) (Icc (-τ) τ) s := by
        have h1 := ((hasDerivAt_id s).smul_const (γ' 0)).const_add (γ 0)
        simpa [one_smul] using h1.hasDerivWithinAt
      exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt s ((hγ_d s hs).sub hlin)
    have hh'_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt h' (h'' s) (Icc (-τ) τ) s := fun s hs => by
      have h1 := (hγ'_d s hs).sub (hasDerivWithinAt_const s (Icc (-τ) τ) (γ' 0))
      rw [sub_zero] at h1
      exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt s h1
    have hh''_bd : ∀ s ∈ Icc (-τ) τ, |h'' s| ≤ M₂ := fun s hs => by
      calc |inner ℝ w (γ'' s)| ≤ ‖w‖ * ‖γ'' s‖ := abs_real_inner_le_norm w (γ'' s)
        _ = ‖γ'' s‖ := by rw [hw_norm, one_mul]
        _ ≤ M₂ := hacc s hs
    have hh0 : h 0 = 0 := by simp [h]
    have hh'0 : h' 0 = 0 := by simp [h']
    have hht_le : h t ≤ (M₂ / 2) * t ^ 2 := by
      by_cases ht0 : 0 ≤ t
      · -- Forward `s ∈ Icc 0 t`: `M₂ * s - h' s` monotone ⇒ `(M₂ / 2) s² - h s` monotone!
        have hsub : Icc (0 : ℝ) t ⊆ Icc (-τ) τ := Icc_subset_Icc (by linarith) ht.2
        let G : ℝ → ℝ := fun s => M₂ * s - h' s
        have hG_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt G (M₂ - h'' s) (Icc (0 : ℝ) t) s :=
          fun s hs => by
            have h1 : HasDerivWithinAt (fun u : ℝ => M₂ * u) M₂ (Icc (0 : ℝ) t) s := by
              simpa using ((hasDerivAt_id s).const_mul M₂).hasDerivWithinAt
            exact h1.sub ((hh'_d s (hsub hs)).mono hsub)
        have hG_mono : MonotoneOn G (Icc (0 : ℝ) t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun s hs => (hG_d s hs).continuousWithinAt)
            (fun s hs => ((hG_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
              (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
                (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
            (fun s hs => ?_)
          have hs_Ioo : s ∈ Ioo (0 : ℝ) t := by rwa [interior_Icc] at hs
          have hda := (hG_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
            (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
          rw [hda.deriv]
          linarith [(abs_le.1 (hh''_bd s (hsub ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩))).2]
        let F : ℝ → ℝ := fun s => (M₂ / 2) * s ^ 2 - h s
        have hF_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt F (G s) (Icc (0 : ℝ) t) s :=
          fun s hs => by
            have h1 : HasDerivWithinAt (fun u : ℝ => (M₂ / 2) * u ^ 2) (M₂ * s)
                (Icc (0 : ℝ) t) s := by
              have ha := ((hasDerivAt_pow 2 s).const_mul (M₂ / 2)).hasDerivWithinAt
                (s := Icc (0 : ℝ) t)
              convert ha using 1; ring
            exact h1.sub ((hh_d s (hsub hs)).mono hsub)
        have hF_mono : MonotoneOn F (Icc (0 : ℝ) t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun s hs => (hF_d s hs).continuousWithinAt)
            (fun s hs => ((hF_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
              (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
                (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
            (fun s hs => ?_)
          have hs_Ioo : s ∈ Ioo (0 : ℝ) t := by rwa [interior_Icc] at hs
          have hda := (hF_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
            (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
          rw [hda.deriv]
          have hG0 : G 0 = 0 := by simp [G, hh'0]
          linarith [hG_mono ⟨le_rfl, ht0⟩ ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ hs_Ioo.1.le]
        have hF0 : F 0 = 0 := by simp [F, hh0]
        have hFt := hF_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
        dsimp only [F] at hFt; linarith
      · -- Backward `s ∈ Icc t 0`: `h' s - M₂ * s` antitone ⇒ `(M₂ / 2) s² - h s` antitone!
        have ht_le0 : t ≤ 0 := le_of_not_ge ht0
        have hsub : Icc t (0 : ℝ) ⊆ Icc (-τ) τ := Icc_subset_Icc ht.1 hτ
        let G : ℝ → ℝ := fun s => h' s - M₂ * s
        have hG_d : ∀ s ∈ Icc t (0 : ℝ), HasDerivWithinAt G (h'' s - M₂) (Icc t (0 : ℝ)) s :=
          fun s hs => by
            have h1 : HasDerivWithinAt (fun u : ℝ => M₂ * u) M₂ (Icc t (0 : ℝ)) s := by
              simpa using ((hasDerivAt_id s).const_mul M₂).hasDerivWithinAt
            exact ((hh'_d s (hsub hs)).mono hsub).sub h1
        have hG_anti : AntitoneOn G (Icc t (0 : ℝ)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
            (fun s hs => (hG_d s hs).continuousWithinAt)
            (fun s hs => ((hG_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
              (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
                (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
            (fun s hs => ?_)
          have hs_Ioo : s ∈ Ioo t (0 : ℝ) := by rwa [interior_Icc] at hs
          have hda := (hG_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
            (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
          rw [hda.deriv]
          linarith [(abs_le.1 (hh''_bd s (hsub ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩))).2]
        let F : ℝ → ℝ := fun s => (M₂ / 2) * s ^ 2 - h s
        have hF_d : ∀ s ∈ Icc t (0 : ℝ), HasDerivWithinAt F (-G s) (Icc t (0 : ℝ)) s :=
          fun s hs => by
            have h1 : HasDerivWithinAt (fun u : ℝ => (M₂ / 2) * u ^ 2) (M₂ * s)
                (Icc t (0 : ℝ)) s := by
              have ha := ((hasDerivAt_pow 2 s).const_mul (M₂ / 2)).hasDerivWithinAt
                (s := Icc t (0 : ℝ))
              convert ha using 1; ring
            convert h1.sub ((hh_d s (hsub hs)).mono hsub) using 1
            dsimp only [G]; ring
        have hF_anti : AntitoneOn F (Icc t (0 : ℝ)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
            (fun s hs => (hF_d s hs).continuousWithinAt)
            (fun s hs => ((hF_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
              (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
                (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
            (fun s hs => ?_)
          have hs_Ioo : s ∈ Ioo t (0 : ℝ) := by rwa [interior_Icc] at hs
          have hda := (hF_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
            (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
          rw [hda.deriv]
          have hG0 : G 0 = 0 := by simp [G, hh'0]
          linarith [hG_anti ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ ⟨ht_le0, le_rfl⟩ hs_Ioo.2.le]
        have hF0 : F 0 = 0 := by simp [F, hh0]
        have hFt := hF_anti ⟨le_rfl, ht_le0⟩ ⟨ht_le0, le_rfl⟩ ht_le0
        dsimp only [F] at hFt; linarith
    have hht_eq : h t = ‖d‖ := hw_d
    linarith

/-- **Curved-Metric Trajectory Deviation Error (`O(1 / (λ κ)^{3/2})`):** replacing `f (γ t)` by
`f (γ 0 + t • γ' 0)` inside the Gaussian-weighted grazing transform incurs error at most
`(3 * L * M₂ / 2) / ((lam * κ) * √(lam * κ))` — a FULL `O(1 / (lam * κ))` relative improvement over
the `Θ(1 / √(lam * κ))` Gaussian main term! -/
theorem curved_trajectory_gaussian_error_3D {lam τ κ L M₂ : ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hlam : 0 < lam) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂)
    (hγ_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ (γ' t) (Icc (-τ) τ) t)
    (hγ'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ' (γ'' t) (Icc (-τ) τ) t)
    (hacc : ∀ s ∈ Icc (-τ) τ, ‖γ'' s‖ ≤ M₂)
    (hfγ_c : ContinuousOn (fun t => f (γ t)) (Icc (-τ) τ))
    (hflin_c : ContinuousOn (fun t => f (γ 0 + t • γ' 0)) (Icc (-τ) τ))
    (hf_lip : ∀ t ∈ Icc (-τ) τ,
      |f (γ t) - f (γ 0 + t • γ' 0)| ≤ L * ‖γ t - (γ 0 + t • γ' 0)‖) :
    |∫ t in (-τ)..τ, Real.exp (-(lam * κ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))| ≤
      (3 * L * M₂ / 2) / ((lam * κ) * √(lam * κ)) := by
  have hle : -τ ≤ τ := by linarith
  have hdev := geodesic_quadratic_trajectory_deviation_3D hτ hγ_d hγ'_d hacc
  have hpt : ∀ t ∈ Icc (-τ) τ,
      |Real.exp (-(lam * κ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))| ≤
        (L * M₂ / 2) * (t ^ 2 * Real.exp (-(lam * κ / 2) * t ^ 2)) := fun t ht => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff : |f (γ t) - f (γ 0 + t • γ' 0)| ≤ (L * M₂ / 2) * t ^ 2 :=
      (hf_lip t ht).trans (by
        have := mul_le_mul_of_nonneg_left (hdev t ht) hL
        linarith)
    have hm := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-(lam * κ / 2) * t ^ 2)).le
    linarith
  have hint_lhs : IntervalIntegrable
      (fun t => |Real.exp (-(lam * κ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))|)
      volume (-τ) τ :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
      (hfγ_c.sub hflin_c)).abs).intervalIntegrable_of_Icc hle
  have hc_rhs : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-(lam * κ / 2) * t ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have habs_int :
      |∫ t in (-τ)..τ, Real.exp (-(lam * κ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))| ≤
        ∫ t in (-τ)..τ, |Real.exp (-(lam * κ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))| :=
    intervalIntegral.abs_integral_le_integral_abs hle
  have hmono := intervalIntegral.integral_mono_on hle hint_lhs
    ((hc_rhs.const_mul (L * M₂ / 2)).intervalIntegrable (-τ) τ) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsq := sq_mul_gaussian_integral_le (a := lam * κ) (mul_pos hlam hκ) hτ
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ L * M₂ / 2)
  linarith [show L * M₂ / 2 * (3 / (lam * κ * √(lam * κ))) =
    (3 * L * M₂ / 2) / ((lam * κ) * √(lam * κ)) by ring]

/-- **1D Cubic Remainder from Lipschitz Second Derivative:** if `φ' 0 = 0` and
`|φ'' s - φ'' 0| ≤ C₃ * |s|` on `Icc (-τ) τ`, then `|(φ t - φ 0) - (φ'' 0 / 2) t²| ≤ (C₃ / 6) |t|³`.
-/
private theorem cubic_phase_remainder_of_lipschitz_second_deriv {τ C₃ : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hC₃ : 0 ≤ C₃)
    (hφ_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ (φ' t) (Icc (-τ) τ) t)
    (hφ'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ' (φ'' t) (Icc (-τ) τ) t)
    (hφ'0 : φ' 0 = 0)
    (hlip : ∀ t ∈ Icc (-τ) τ, |φ'' t - φ'' 0| ≤ C₃ * |t|) :
    ∀ t ∈ Icc (-τ) τ, |(φ t - φ 0) - (φ'' 0 / 2) * t ^ 2| ≤ (C₃ / 6) * |t| ^ 3 := by
  -- Prove upper bound for any `(ψ, ψ', ψ'')` with `ψ 0 = ψ' 0 = 0` and `|ψ'' s| ≤ C₃ |s|`.
  have hupper : ∀ (ψ ψ' ψ'' : ℝ → ℝ),
      (∀ t ∈ Icc (-τ) τ, HasDerivWithinAt ψ (ψ' t) (Icc (-τ) τ) t) →
      (∀ t ∈ Icc (-τ) τ, HasDerivWithinAt ψ' (ψ'' t) (Icc (-τ) τ) t) →
      ψ 0 = 0 → ψ' 0 = 0 →
      (∀ t ∈ Icc (-τ) τ, |ψ'' t| ≤ C₃ * |t|) →
      ∀ t ∈ Icc (-τ) τ, ψ t ≤ (C₃ / 6) * |t| ^ 3 := by
    intro ψ ψ' ψ'' hψd hψ'd hψ0 hψ'0 hψ''bd t ht
    by_cases ht0 : 0 ≤ t
    · have hsub : Icc (0 : ℝ) t ⊆ Icc (-τ) τ := Icc_subset_Icc (by linarith) ht.2
      rw [abs_of_nonneg ht0]
      let G : ℝ → ℝ := fun s => (C₃ / 2) * s ^ 2 - ψ' s
      have hG_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt G (C₃ * s - ψ'' s) (Icc (0 : ℝ) t) s :=
        fun s hs => by
          have h1 : HasDerivWithinAt (fun u : ℝ => (C₃ / 2) * u ^ 2) (C₃ * s)
              (Icc (0 : ℝ) t) s := by
            convert ((hasDerivAt_pow 2 s).const_mul (C₃ / 2)).hasDerivWithinAt
              (s := Icc (0 : ℝ) t) using 1; ring
          exact h1.sub ((hψ'd s (hsub hs)).mono hsub)
      have hG_mono : MonotoneOn G (Icc (0 : ℝ) t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s hs => (hG_d s hs).continuousWithinAt)
          (fun s hs => ((hG_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
            (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
              (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
          (fun s hs => ?_)
        have hs_Ioo : s ∈ Ioo (0 : ℝ) t := by rwa [interior_Icc] at hs
        have hda := (hG_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
          (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
        rw [hda.deriv]
        have hb := (abs_le.1 (hψ''bd s (hsub ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩))).2
        rw [abs_of_nonneg hs_Ioo.1.le] at hb; linarith
      let F : ℝ → ℝ := fun s => (C₃ / 6) * s ^ 3 - ψ s
      have hF_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt F (G s) (Icc (0 : ℝ) t) s :=
        fun s hs => by
          have h1 : HasDerivWithinAt (fun u : ℝ => (C₃ / 6) * u ^ 3) ((C₃ / 2) * s ^ 2)
              (Icc (0 : ℝ) t) s := by
            convert ((hasDerivAt_pow 3 s).const_mul (C₃ / 6)).hasDerivWithinAt
              (s := Icc (0 : ℝ) t) using 1; ring
          exact h1.sub ((hψd s (hsub hs)).mono hsub)
      have hF_mono : MonotoneOn F (Icc (0 : ℝ) t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s hs => (hF_d s hs).continuousWithinAt)
          (fun s hs => ((hF_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
            (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
              (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
          (fun s hs => ?_)
        have hs_Ioo : s ∈ Ioo (0 : ℝ) t := by rwa [interior_Icc] at hs
        have hda := (hF_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
          (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
        rw [hda.deriv]
        have hG0 : G 0 = 0 := by simp [G, hψ'0]
        linarith [hG_mono ⟨le_rfl, ht0⟩ ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ hs_Ioo.1.le]
      have hF0 : F 0 = 0 := by simp [F, hψ0]
      have hFt := hF_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
      dsimp only [F] at hFt; linarith
    · have ht_le0 : t ≤ 0 := le_of_not_ge ht0
      have hsub : Icc t (0 : ℝ) ⊆ Icc (-τ) τ := Icc_subset_Icc ht.1 hτ
      rw [abs_of_nonpos ht_le0]
      let G : ℝ → ℝ := fun s => ψ' s + (C₃ / 2) * s ^ 2
      have hG_d : ∀ s ∈ Icc t (0 : ℝ), HasDerivWithinAt G (ψ'' s + C₃ * s) (Icc t (0 : ℝ)) s :=
        fun s hs => by
          have h1 : HasDerivWithinAt (fun u : ℝ => (C₃ / 2) * u ^ 2) (C₃ * s)
              (Icc t (0 : ℝ)) s := by
            convert ((hasDerivAt_pow 2 s).const_mul (C₃ / 2)).hasDerivWithinAt
              (s := Icc t (0 : ℝ)) using 1; ring
          exact ((hψ'd s (hsub hs)).mono hsub).add h1
      have hG_anti : AntitoneOn G (Icc t (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun s hs => (hG_d s hs).continuousWithinAt)
          (fun s hs => ((hG_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
            (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
              (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
          (fun s hs => ?_)
        have hs_Ioo : s ∈ Ioo t (0 : ℝ) := by rwa [interior_Icc] at hs
        have hda := (hG_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
          (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
        rw [hda.deriv]
        have hb := (abs_le.1 (hψ''bd s (hsub ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩))).2
        rw [abs_of_nonpos hs_Ioo.2.le] at hb; linarith
      let F : ℝ → ℝ := fun s => (C₃ / 6) * (-s) ^ 3 - ψ s
      have hF_d : ∀ s ∈ Icc t (0 : ℝ), HasDerivWithinAt F (-G s) (Icc t (0 : ℝ)) s :=
        fun s hs => by
          have h1 : HasDerivWithinAt (fun u : ℝ => (C₃ / 6) * (-u) ^ 3) (-(C₃ / 2) * s ^ 2)
              (Icc t (0 : ℝ)) s := by
            have ha := ((hasDerivAt_neg s).pow 3).const_mul (C₃ / 6)
            convert ha.hasDerivWithinAt (s := Icc t (0 : ℝ)) using 1; ring
          convert h1.sub ((hψd s (hsub hs)).mono hsub) using 1
          dsimp only [G]; ring
      have hF_anti : AntitoneOn F (Icc t (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun s hs => (hF_d s hs).continuousWithinAt)
          (fun s hs => ((hF_d s (interior_subset hs)).differentiableWithinAt.differentiableAt
            (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1)
              (by rw [interior_Icc] at hs; exact hs.2))).differentiableWithinAt)
          (fun s hs => ?_)
        have hs_Ioo : s ∈ Ioo t (0 : ℝ) := by rwa [interior_Icc] at hs
        have hda := (hF_d s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt
          (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
        rw [hda.deriv]
        have hG0 : G 0 = 0 := by simp [G, hψ'0]
        linarith [hG_anti ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ ⟨ht_le0, le_rfl⟩ hs_Ioo.2.le]
      have hF0 : F 0 = 0 := by simp [F, hψ0]
      have hFt := hF_anti ⟨le_rfl, ht_le0⟩ ⟨ht_le0, le_rfl⟩ ht_le0
      dsimp only [F] at hFt; linarith
  -- Apply `hupper` to both `+(φ t - φ 0 - (φ'' 0 / 2) t²)` and its negation!
  have _ := hC₃
  let r : ℝ → ℝ := fun s => (φ s - φ 0) - (φ'' 0 / 2) * s ^ 2
  let r' : ℝ → ℝ := fun s => φ' s - φ'' 0 * s
  let r'' : ℝ → ℝ := fun s => φ'' s - φ'' 0
  have hr_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt r (r' s) (Icc (-τ) τ) s := fun s hs => by
    have h1 := (hφ_d s hs).sub (hasDerivWithinAt_const s (Icc (-τ) τ) (φ 0))
    rw [sub_zero] at h1
    have h2 : HasDerivWithinAt (fun u : ℝ => (φ'' 0 / 2) * u ^ 2) (φ'' 0 * s)
        (Icc (-τ) τ) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (φ'' 0 / 2)).hasDerivWithinAt
        (s := Icc (-τ) τ) using 1; ring
    exact h1.sub h2
  have hr'_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt r' (r'' s) (Icc (-τ) τ) s := fun s hs => by
    have h1 : HasDerivWithinAt (fun u : ℝ => φ'' 0 * u) (φ'' 0) (Icc (-τ) τ) s := by
      simpa using ((hasDerivAt_id s).const_mul (φ'' 0)).hasDerivWithinAt
    exact (hφ'_d s hs).sub h1
  intro t ht
  rw [abs_le]
  constructor
  · have hneg := hupper (fun s => -r s) (fun s => -r' s) (fun s => -r'' s)
      (fun s hs => (hr_d s hs).neg) (fun s hs => (hr'_d s hs).neg)
      (by simp [r]) (by simp [r', hφ'0])
      (fun s hs => by rw [abs_neg]; exact hlip s hs) t ht
    dsimp only [r] at hneg; linarith
  · exact hupper r r' r'' hr_d hr'_d (by simp [r]) (by simp [r', hφ'0]) hlip t ht

/-- **Curved Non-Radial Geodesic Cubic Phase Expansion:** on ANY strictly radial-foliation convex
non-radial `C¹` SPD 3D metric `(g₀, Dg₀)` whose metric and first derivative are Lipschitz (`L_g`,
`L_Dg`) on `outerShell3D r₀ R`, EVERY unit-speed grazing geodesic `γ` satisfies
`|(Φ (γ t) - Φ (γ 0)) - (κ₀ / 2) t²| ≤ (C₃ / 6) |t|³` with explicit closed-form `C₃` and
`κ₀ = ‖γ' 0‖² + ⟨γ 0, γ'' 0⟩ ≥ κ_min > 0`! -/
theorem nonradial_grazing_cubic_phase_expansion_3D {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    κ_min ≤ κ₀ ∧
    (∀ t ∈ Icc (-τ) τ,
      |(carlemanPhi3D (γ t) - carlemanPhi3D (γ 0)) - (κ₀ / 2) * t ^ 2| ≤ (C₃ / 6) * |t| ^ 3) := by
  dsimp only
  have hR_pos : 0 < R := hr₀.trans_le ((hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩).1.trans
    (hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩).2)
  obtain ⟨hφ_d, hφ'_d, hvel, hacc, hφ''_bd, hdrift⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d
      hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  have hrt : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hLacc_nn : 0 ≤ L_acc := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hκ₀_ge : (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀ ≤
      ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0) := (hφ''_bd 0 h0_mem).1
  -- Step 1: Bound `‖γ'' t - γ'' 0‖ ≤ L_acc * |t|` directly from the geodesic ODE!
  have hacc_lip : ∀ t ∈ Icc (-τ) τ, ‖γ'' t - γ'' 0‖ ≤ L_acc * |t| := by
    intro t ht
    set d : EuclideanSpace ℝ (Fin 3) := γ'' t - γ'' 0
    by_cases hd0 : d = 0
    · rw [hd0, norm_zero]; positivity
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      have hode_t := hgeo.ode t ht d
      have hode_0 := hgeo.ode 0 h0_mem d
      have hcoer := hg₀_lo (γ 0) (hgeo.in_shell 0 h0_mem) d
      have hdeq : g₀ (γ 0) d d =
          (g₀ (γ 0) (γ'' t) d - g₀ (γ t) (γ'' t) d) +
          (koszulForm Dg₀ (γ 0) (γ' 0) d - koszulForm Dg₀ (γ t) (γ' t) d) := by
        have hlin : g₀ (γ 0) d d = g₀ (γ 0) (γ'' t) d - g₀ (γ 0) (γ'' 0) d := by
          rw [show g₀ (γ 0) d = g₀ (γ 0) (γ'' t) - g₀ (γ 0) (γ'' 0) from
            map_sub (g₀ (γ 0)) (γ'' t) (γ'' 0), sub_apply]
        linarith
      -- Term A: metric Lipschitz difference `|g₀(γ 0)(γ'' t) d - g₀(γ t)(γ'' t) d|`
      have hA : |g₀ (γ 0) (γ'' t) d - g₀ (γ t) (γ'' t) d| ≤
          (L_g * M₂ / √c₀) * |t| * ‖d‖ := by
        have h1 := hg₀_lip (γ 0) (hgeo.in_shell 0 h0_mem) (γ t) (hgeo.in_shell t ht) (γ'' t) d
        rw [norm_sub_rev] at h1
        have h2 : L_g * ‖γ t - γ 0‖ * ‖γ'' t‖ ≤ (L_g * M₂ / √c₀) * |t| := by
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hdrift t ht).1 hLg_nn) (hacc t ht)
            (norm_nonneg _) (by positivity)
          linarith [show L_g * (1 / √c₀ * |t|) * M₂ = (L_g * M₂ / √c₀) * |t| by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hd_pos.le)
      -- Term B: Koszul difference splits into `Dg₀(γ 0) - Dg₀(γ t)` + velocity drift `γ' t - γ' 0`
      have hv_t : ‖γ' t‖ ≤ 1 / √c₀ := (hvel t ht).2
      have hv_0 : ‖γ' 0‖ ≤ 1 / √c₀ := (hvel 0 h0_mem).2
      have hv_t_sq : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hv_t 2
        rw [one_div_pow, Real.sq_sqrt hc₀.le] at h1; exact h1
      have hB1 : |koszulForm Dg₀ (γ 0) (γ' t) d - koszulForm Dg₀ (γ t) (γ' t) d| ≤
          ((3 / 2) * L_Dg / (c₀ * √c₀)) * |t| * ‖d‖ := by
        dsimp only [koszulForm]
        have h1 := hDg₀_lip (γ 0) (hgeo.in_shell 0 h0_mem) (γ t) (hgeo.in_shell t ht)
          (γ' t) d (γ' t)
        have h2 := hDg₀_lip (γ 0) (hgeo.in_shell 0 h0_mem) (γ t) (hgeo.in_shell t ht)
          (γ' t) (γ' t) d
        rw [norm_sub_rev (γ 0) (γ t)] at h1 h2
        have hsplit : (Dg₀ (γ 0) (γ' t) d (γ' t) - (1 / 2) * Dg₀ (γ 0) (γ' t) (γ' t) d) -
            (Dg₀ (γ t) (γ' t) d (γ' t) - (1 / 2) * Dg₀ (γ t) (γ' t) (γ' t) d) =
            (Dg₀ (γ 0) (γ' t) d (γ' t) - Dg₀ (γ t) (γ' t) d (γ' t)) +
            (-(1 / 2)) * (Dg₀ (γ 0) (γ' t) (γ' t) d - Dg₀ (γ t) (γ' t) (γ' t) d) := by ring
        rw [hsplit]
        have h2' : |(-(1 / 2)) * (Dg₀ (γ 0) (γ' t) (γ' t) d - Dg₀ (γ t) (γ' t) (γ' t) d)| ≤
            (1 / 2) * (L_Dg * ‖γ t - γ 0‖ * ‖γ' t‖ * ‖γ' t‖ * ‖d‖) := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left h2 (by norm_num)
        have htri := (abs_add_le _ _).trans (add_le_add h1 h2')
        have hsum_eq : L_Dg * ‖γ t - γ 0‖ * ‖γ' t‖ * ‖d‖ * ‖γ' t‖ +
            (1 / 2) * (L_Dg * ‖γ t - γ 0‖ * ‖γ' t‖ * ‖γ' t‖ * ‖d‖) =
            (3 / 2) * L_Dg * ‖γ t - γ 0‖ * ‖γ' t‖ ^ 2 * ‖d‖ := by ring
        rw [hsum_eq] at htri
        have hprod : (3 / 2) * L_Dg * ‖γ t - γ 0‖ * ‖γ' t‖ ^ 2 ≤
            ((3 / 2) * L_Dg / (c₀ * √c₀)) * |t| := by
          have hm := mul_le_mul
            (mul_le_mul_of_nonneg_left (hdrift t ht).1 (by positivity : (0 : ℝ) ≤ (3 / 2) * L_Dg))
            hv_t_sq (sq_nonneg _) (by positivity)
          linarith [show (3 / 2) * L_Dg * (1 / √c₀ * |t|) * (1 / c₀) =
            ((3 / 2) * L_Dg / (c₀ * √c₀)) * |t| by ring]
        exact htri.trans (mul_le_mul_of_nonneg_right hprod hd_pos.le)
      have hB2 : |koszulForm Dg₀ (γ 0) (γ' 0) d - koszulForm Dg₀ (γ 0) (γ' t) d| ≤
          (3 * M_Dg₀ * M₂ / √c₀) * |t| * ‖d‖ := by
        have hball_ud : UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
          uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
            ⟨0, interior_mono Metric.ball_subset_closedBall
              (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hR_pos)⟩
        have hDg_sub1 : ∀ a₁ a₂ b : EuclideanSpace ℝ (Fin 3),
            Dg₀ (γ 0) (a₁ - a₂) b = Dg₀ (γ 0) a₁ b - Dg₀ (γ 0) a₂ b := fun a₁ a₂ b => by
          have hx0 : γ 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell 0 h0_mem).2
          have h1 := (hg₀_d (γ 0) hx0 a₁ b).sub (hg₀_d (γ 0) hx0 a₂ b)
          have h2 := hg₀_d (γ 0) hx0 (a₁ - a₂) b
          have hfun : (fun y => g₀ y (a₁ - a₂) b) = (fun y => g₀ y a₁ b - g₀ y a₂ b) := by
            ext y; simp only [map_sub, sub_apply]
          rw [hfun] at h2
          exact (hball_ud (γ 0) hx0).eq h2 h1
        have hDg_sub2 : ∀ a b₁ b₂ : EuclideanSpace ℝ (Fin 3),
            Dg₀ (γ 0) a (b₁ - b₂) = Dg₀ (γ 0) a b₁ - Dg₀ (γ 0) a b₂ := fun a b₁ b₂ => by
          have hx0 : γ 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell 0 h0_mem).2
          have h1 := (hg₀_d (γ 0) hx0 a b₁).sub (hg₀_d (γ 0) hx0 a b₂)
          have h2 := hg₀_d (γ 0) hx0 a (b₁ - b₂)
          have hfun : (fun y => g₀ y a (b₁ - b₂)) = (fun y => g₀ y a b₁ - g₀ y a b₂) := by
            ext y; simp only [map_sub]
          rw [hfun] at h2
          exact (hball_ud (γ 0) hx0).eq h2 h1
        dsimp only [koszulForm]
        have hterm1 : Dg₀ (γ 0) (γ' 0) d (γ' 0) - Dg₀ (γ 0) (γ' t) d (γ' t) =
            Dg₀ (γ 0) (γ' 0 - γ' t) d (γ' 0) + Dg₀ (γ 0) (γ' t) d (γ' 0 - γ' t) := by
          have h1 := congrArg (fun L => L (γ' 0)) (hDg_sub1 (γ' 0) (γ' t) d)
          simp only [sub_apply] at h1
          rw [h1, map_sub]; ring
        have hterm2 : Dg₀ (γ 0) (γ' 0) (γ' 0) d - Dg₀ (γ 0) (γ' t) (γ' t) d =
            Dg₀ (γ 0) (γ' 0 - γ' t) (γ' 0) d + Dg₀ (γ 0) (γ' t) (γ' 0 - γ' t) d := by
          have h1 := congrArg (fun L => L d) (hDg_sub1 (γ' 0) (γ' t) (γ' 0))
          have h2 := congrArg (fun L => L d) (hDg_sub2 (γ' t) (γ' 0) (γ' t))
          simp only [sub_apply] at h1 h2
          rw [h1, h2]; ring
        have hbd1 : |Dg₀ (γ 0) (γ' 0) d (γ' 0) - Dg₀ (γ 0) (γ' t) d (γ' t)| ≤
            M_Dg₀ * (‖γ' 0‖ + ‖γ' t‖) * ‖γ' t - γ' 0‖ * ‖d‖ := by
          rw [hterm1]
          have ha := hDg₀_bd (γ 0) (hgeo.in_shell 0 h0_mem) (γ' 0 - γ' t) d (γ' 0)
          have hb := hDg₀_bd (γ 0) (hgeo.in_shell 0 h0_mem) (γ' t) d (γ' 0 - γ' t)
          rw [norm_sub_rev (γ' 0) (γ' t)] at ha hb
          have htr := (abs_add_le _ _).trans (add_le_add ha hb)
          linarith
        have hbd2 : |Dg₀ (γ 0) (γ' 0) (γ' 0) d - Dg₀ (γ 0) (γ' t) (γ' t) d| ≤
            M_Dg₀ * (‖γ' 0‖ + ‖γ' t‖) * ‖γ' t - γ' 0‖ * ‖d‖ := by
          rw [hterm2]
          have ha := hDg₀_bd (γ 0) (hgeo.in_shell 0 h0_mem) (γ' 0 - γ' t) (γ' 0) d
          have hb := hDg₀_bd (γ 0) (hgeo.in_shell 0 h0_mem) (γ' t) (γ' 0 - γ' t) d
          rw [norm_sub_rev (γ' 0) (γ' t)] at ha hb
          have htr := (abs_add_le _ _).trans (add_le_add ha hb)
          linarith
        have hsplit : (Dg₀ (γ 0) (γ' 0) d (γ' 0) - (1 / 2) * Dg₀ (γ 0) (γ' 0) (γ' 0) d) -
            (Dg₀ (γ 0) (γ' t) d (γ' t) - (1 / 2) * Dg₀ (γ 0) (γ' t) (γ' t) d) =
            (Dg₀ (γ 0) (γ' 0) d (γ' 0) - Dg₀ (γ 0) (γ' t) d (γ' t)) +
            (-(1 / 2)) * (Dg₀ (γ 0) (γ' 0) (γ' 0) d - Dg₀ (γ 0) (γ' t) (γ' t) d) := by ring
        rw [hsplit]
        have hbd2' : |(-(1 / 2)) * (Dg₀ (γ 0) (γ' 0) (γ' 0) d - Dg₀ (γ 0) (γ' t) (γ' t) d)| ≤
            (1 / 2) * (M_Dg₀ * (‖γ' 0‖ + ‖γ' t‖) * ‖γ' t - γ' 0‖ * ‖d‖) := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left hbd2 (by norm_num)
        have htr := (abs_add_le _ _).trans (add_le_add hbd1 hbd2')
        have hv_sum : ‖γ' 0‖ + ‖γ' t‖ ≤ 2 / √c₀ := by
          linarith [show 1 / √c₀ + 1 / √c₀ = 2 / √c₀ by ring]
        have hprod : (3 / 2) * M_Dg₀ * (‖γ' 0‖ + ‖γ' t‖) * ‖γ' t - γ' 0‖ ≤
            (3 * M_Dg₀ * M₂ / √c₀) * |t| := by
          have hm := mul_le_mul
            (mul_le_mul_of_nonneg_left hv_sum (by positivity : (0 : ℝ) ≤ (3 / 2) * M_Dg₀))
            (hdrift t ht).2 (norm_nonneg _) (by positivity)
          linarith [show (3 / 2) * M_Dg₀ * (2 / √c₀) * (M₂ * |t|) =
            (3 * M_Dg₀ * M₂ / √c₀) * |t| by ring]
        have htr' : (3 / 2) * M_Dg₀ * (‖γ' 0‖ + ‖γ' t‖) * ‖γ' t - γ' 0‖ * ‖d‖ ≤
            (3 * M_Dg₀ * M₂ / √c₀) * |t| * ‖d‖ :=
          mul_le_mul_of_nonneg_right hprod hd_pos.le
        linarith
      have hB : |koszulForm Dg₀ (γ 0) (γ' 0) d - koszulForm Dg₀ (γ t) (γ' t) d| ≤
          ((3 / 2) * L_Dg / (c₀ * √c₀) + 3 * M_Dg₀ * M₂ / √c₀) * |t| * ‖d‖ := by
        have hsp : koszulForm Dg₀ (γ 0) (γ' 0) d - koszulForm Dg₀ (γ t) (γ' t) d =
            (koszulForm Dg₀ (γ 0) (γ' 0) d - koszulForm Dg₀ (γ 0) (γ' t) d) +
            (koszulForm Dg₀ (γ 0) (γ' t) d - koszulForm Dg₀ (γ t) (γ' t) d) := by ring
        rw [hsp]
        have := (abs_add_le _ _).trans (add_le_add hB2 hB1)
        linarith
      have htot : c₀ * ‖d‖ ^ 2 ≤ (c₀ * L_acc) * |t| * ‖d‖ := by
        have habs : g₀ (γ 0) d d ≤ |g₀ (γ 0) (γ'' t) d - g₀ (γ t) (γ'' t) d| +
            |koszulForm Dg₀ (γ 0) (γ' 0) d - koszulForm Dg₀ (γ t) (γ' t) d| := by
          rw [hdeq]
          exact add_le_add (le_abs_self _) (le_abs_self _)
        have hcl : c₀ * L_acc = L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
            3 * M_Dg₀ * M₂ / √c₀ := by
          dsimp only [L_acc]; field_simp [hc₀.ne']
        have hdist : L_g * M₂ / √c₀ * |t| * ‖d‖ +
            ((3 / 2) * L_Dg / (c₀ * √c₀) + 3 * M_Dg₀ * M₂ / √c₀) * |t| * ‖d‖ =
            (c₀ * L_acc) * |t| * ‖d‖ := by rw [hcl]; ring
        linarith
      have hdiv : c₀ * ‖d‖ ≤ c₀ * (L_acc * |t|) := by
        have h1 : (c₀ * ‖d‖) * ‖d‖ ≤ (c₀ * (L_acc * |t|)) * ‖d‖ := by linarith
        exact le_of_mul_le_mul_right h1 hd_pos
      exact le_of_mul_le_mul_left hdiv hc₀
  -- Step 2: Lipschitz bound on `φ'' t = ‖γ' t‖² + ⟨γ t, γ'' t⟩` ⇒ cubic remainder!
  have hφ''_lip : ∀ t ∈ Icc (-τ) τ,
      |(‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) - (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0))| ≤
        C₃ * |t| := fun t ht => by
    have h1 : |‖γ' t‖ ^ 2 - ‖γ' 0‖ ^ 2| ≤ (2 / √c₀) * M₂ * |t| := by
      have hfac : ‖γ' t‖ ^ 2 - ‖γ' 0‖ ^ 2 = (‖γ' t‖ + ‖γ' 0‖) * (‖γ' t‖ - ‖γ' 0‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hv_sum : ‖γ' t‖ + ‖γ' 0‖ ≤ 2 / √c₀ := by
        linarith [(hvel t ht).2, (hvel 0 h0_mem).2, show 1 / √c₀ + 1 / √c₀ = 2 / √c₀ by ring]
      have hv_diff : |‖γ' t‖ - ‖γ' 0‖| ≤ M₂ * |t| :=
        (abs_norm_sub_norm_le (γ' t) (γ' 0)).trans (hdrift t ht).2
      have hm := mul_le_mul hv_sum hv_diff (abs_nonneg _) (by positivity)
      linarith
    have h2 : |inner ℝ (γ t) (γ'' t) - inner ℝ (γ 0) (γ'' 0)| ≤
        ((1 / √c₀) * M₂ + R * L_acc) * |t| := by
      have hsp : inner ℝ (γ t) (γ'' t) - inner ℝ (γ 0) (γ'' 0) =
          inner ℝ (γ t - γ 0) (γ'' t) + inner ℝ (γ 0) (γ'' t - γ'' 0) := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsp]
      have ha : |inner ℝ (γ t - γ 0) (γ'' t)| ≤ (1 / √c₀) * M₂ * |t| := by
        have hia := abs_real_inner_le_norm (γ t - γ 0) (γ'' t)
        have hm := mul_le_mul (hdrift t ht).1 (hacc t ht) (norm_nonneg _) (by positivity)
        linarith
      have hb : |inner ℝ (γ 0) (γ'' t - γ'' 0)| ≤ R * L_acc * |t| := by
        have hib := abs_real_inner_le_norm (γ 0) (γ'' t - γ'' 0)
        have hm := mul_le_mul (hgeo.in_shell 0 h0_mem).2 (hacc_lip t ht)
          (norm_nonneg _) hR_pos.le
        linarith
      have htr := (abs_add_le _ _).trans (add_le_add ha hb)
      linarith
    have hsp : (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) - (‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)) =
        (‖γ' t‖ ^ 2 - ‖γ' 0‖ ^ 2) + (inner ℝ (γ t) (γ'' t) - inner ℝ (γ 0) (γ'' 0)) := by ring
    rw [hsp]
    have htr := (abs_add_le _ _).trans (add_le_add h1 h2)
    dsimp only [C₃]; linarith
  refine ⟨hκ₀_ge, ?_⟩
  have hcub := cubic_phase_remainder_of_lipschitz_second_deriv hgeo.hτ.le hC₃_nn
    hφ_d hφ'_d hgeo.tan_zero hφ''_lip
  exact hcub

/-- **Full Curved-Metric Stationary-Phase / Osculating-Gaussian Approximation Theorem (`O(λ^{-1/2})`
Relative Error):** on ANY strictly radial-foliation convex non-radial Lipschitz-`C¹` SPD 3D metric
`(g₀, Dg₀)`, for ANY `L`-Lipschitz, `B`-bounded scalar field `f` and EVERY unit-speed grazing
geodesic `γ`, the true curved-metric conjugated grazing X-ray transform
`conjugatedGrazingXRay3D lam (f ∘ γ) γ τ` agrees with the frozen-coefficient Euclidean osculating
Gaussian transform `∫_{-τ}^{τ} exp (-λ κ₀ t² / 2) f (γ 0 + t • γ' 0) dt` up to
`4 * B * (C₃ / 6) / (lam * κ_min²) + (3 * L * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀))`! -/
theorem nonradial_curved_grazing_xray_stationary_phase_3D
    {r₀ R c₀ C₀ M_Dg₀ L_g L_Dg τ lam L B : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hLg_nn : 0 ≤ L_g) (hLDg_nn : 0 ≤ L_Dg) (hlam : 0 < lam) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₀ x a b = g₀ x b a)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x a b w| ≤ M_Dg₀ * ‖a‖ * ‖b‖ * ‖w‖)
    (hg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), |g₀ x a b - g₀ y a b| ≤ L_g * ‖x - y‖ * ‖a‖ * ‖b‖)
    (hDg₀_lip : ∀ x ∈ outerShell3D r₀ R, ∀ y ∈ outerShell3D r₀ R,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |Dg₀ x a b w - Dg₀ y a b w| ≤ L_Dg * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hfγ_c : ContinuousOn (fun t => f (γ t)) (Icc (-τ) τ))
    (hflin_c : ContinuousOn (fun t => f (γ 0 + t • γ' 0)) (Icc (-τ) τ))
    (hf_bd : ∀ t ∈ Icc (-τ) τ, |f (γ t)| ≤ B)
    (hf_lip : ∀ t ∈ Icc (-τ) τ,
      |f (γ t) - f (γ 0 + t • γ' 0)| ≤ L * ‖γ t - (γ 0 + t • γ' 0)‖) :
    let κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
    let κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
    let M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
    let L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
        3 * M_Dg₀ * M₂ / √c₀) / c₀
    let C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
    |conjugatedGrazingXRay3D lam (fun t => f (γ t)) γ τ -
      (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0))| ≤
      4 * B * (C₃ / 6) / (lam * κ_min ^ 2) +
      (3 * L * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) := by
  dsimp only
  set κ_min : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C₀
  set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
  set M₂ : ℝ := (3 / (2 * c₀ ^ 2)) * M_Dg₀
  set L_acc : ℝ := (L_g * M₂ / √c₀ + (3 / 2) * L_Dg / (c₀ * √c₀) +
      3 * M_Dg₀ * M₂ / √c₀) / c₀
  set C₃ : ℝ := (2 / √c₀) * M₂ + (1 / √c₀) * M₂ + R * L_acc
  have hκ_min_pos : 0 < κ_min := div_pos (by linarith) hC₀
  have hR_pos : 0 < R := hr₀.trans_le ((hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩).1.trans
    (hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩).2)
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  obtain ⟨hφ_d, -, -, hacc, -, -⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d
      hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  have hsand := nonradial_conjugated_weight_gaussian_sandwich_3D hc₀ hC₀ hMDg₀_nn hlam.le
    hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hgeo hunit
  obtain ⟨hκ₀_ge, hcub⟩ := nonradial_grazing_cubic_phase_expansion_3D hr₀ hc₀ hC₀ hMDg₀_nn
    hLg_nn hLDg_nn hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₀_lip hDg₀_lip hgeo hunit
  have hφ_c : ContinuousOn (fun t => carlemanPhi3D (γ t)) (Icc (-τ) τ) :=
    fun t ht => (hφ_d t ht).continuousWithinAt
  have hphase := curved_phase_gaussian_error_3D hlam hgeo.hτ.le hκ_min_pos hκ₀_ge
    (by positivity : (0 : ℝ) ≤ C₃ / 6) hB hφ_c hfγ_c
    (fun t ht => (hsand t ht).1) hcub hf_bd
  have htraj := curved_trajectory_gaussian_error_3D hlam hgeo.hτ.le
    (hκ_min_pos.trans_le hκ₀_ge) hL hM₂_nn hgeo.hasDeriv_γ hgeo.hasDeriv_γ' hacc
    hfγ_c hflin_c hf_lip
  have hle : -τ ≤ τ := by linarith [hgeo.hτ]
  have hint1 : IntervalIntegrable
      (fun t => Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * f (γ t))
      volume (-τ) τ :=
    ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hφ_c.sub continuousOn_const))).mul hfγ_c).intervalIntegrable_of_Icc
      hle
  have hint2 : IntervalIntegrable
      (fun t => Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ t)) volume (-τ) τ :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
      hfγ_c).intervalIntegrable_of_Icc hle
  have hint3 : IntervalIntegrable
      (fun t => Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0)) volume (-τ) τ :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
      hflin_c).intervalIntegrable_of_Icc hle
  have hdecomp : conjugatedGrazingXRay3D lam (fun t => f (γ t)) γ τ -
      (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0)) =
      (∫ t in (-τ)..τ,
        (Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) -
          Real.exp (-(lam * κ₀ / 2) * t ^ 2)) * f (γ t)) +
      (∫ t in (-τ)..τ,
        Real.exp (-(lam * κ₀ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))) := by
    dsimp only [conjugatedGrazingXRay3D]
    have h1 : (∫ t in (-τ)..τ,
        (Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) -
          Real.exp (-(lam * κ₀ / 2) * t ^ 2)) * f (γ t)) =
        (∫ t in (-τ)..τ, Real.exp (-lam * (carlemanPhi3D (γ t) - carlemanPhi3D (γ 0))) * f (γ t)) -
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ t)) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    have h2 : (∫ t in (-τ)..τ,
        Real.exp (-(lam * κ₀ / 2) * t ^ 2) * (f (γ t) - f (γ 0 + t • γ' 0))) =
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ t)) -
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0)) := by
      rw [← intervalIntegral.integral_sub hint2 hint3]
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    rw [h1, h2]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hphase htraj)

/-! ## Section 3: Large-`λ` Model-Symbol Coercivity under an Assumed Remainder (Scalar & Sym2) -/

/-- **Large-`λ` Scalar Model-Symbol Coercivity under an Assumed Remainder Bound:**
lifts `NC-8`'s model-symbol bound `uv_conjugated_normal_op_scalar_coercivity_3D` across a free
real remainder `R` assumed to be bounded by `(C_rem / √lam + C_ε * ε) * E_{H^{-1/2}}(u)`. -/
theorem uv_curved_normal_op_scalar_coercivity_3D {ι : Type*} (s : Finset ι)
    {lam α C_rem C_ε ε R : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hCrem : 0 ≤ C_rem)
    (ξsq u : ι → ℝ) (hξ_nn : ∀ k ∈ s, 0 ≤ ξsq k)
    (hrem : |R| ≤ (C_rem / √lam + C_ε * ε) *
      ∑ k ∈ s, u k ^ 2 / √(1 + ξsq k / (lam * α)))
    (hε_small : C_ε * ε ≤ π / (8 * Real.exp 1))
    (hlam_large : (8 * Real.exp 1 * C_rem / π) ^ 2 ≤ lam) :
    ((π / (4 * Real.exp 1)) * ∑ k ∈ s, u k ^ 2 / √(1 + ξsq k / (lam * α)) ≤
      (∑ k ∈ s, uvScalarSymbol3D (ξsq k / (lam * α)) * u k ^ 2) + R) ∧
    (((∑ k ∈ s, uvScalarSymbol3D (ξsq k / (lam * α)) * u k ^ 2) + R ≤ 0) →
      ∀ k ∈ s, u k = 0) := by
  set E : ℝ := ∑ k ∈ s, u k ^ 2 / √(1 + ξsq k / (lam * α))
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun k hk =>
    div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hc₀_pos : 0 < π / (2 * Real.exp 1) := by positivity
  have hcoer := uv_conjugated_normal_op_scalar_coercivity_3D s hlam hα ξsq u hξ_nn
  have hε' : C_ε * ε ≤ (π / (2 * Real.exp 1)) / 4 := by
    linarith [show π / (2 * Real.exp 1) / 4 = π / (8 * Real.exp 1) by ring]
  have hlam' : (4 * C_rem / (π / (2 * Real.exp 1))) ^ 2 ≤ lam := by
    have heq : 4 * C_rem / (π / (2 * Real.exp 1)) = 8 * Real.exp 1 * C_rem / π := by
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']; ring
    rwa [heq]
  have hlo := coercive_perturbation_lower_bound hc₀_pos hCrem hE_nn hlam hcoer hrem hε' hlam'
  refine ⟨by linarith [show (π / (2 * Real.exp 1)) / 2 * E = π / (4 * Real.exp 1) * E by ring],
    fun hnp k hk => ?_⟩
  have hE0 := large_lambda_coercive_injectivity hc₀_pos hCrem hE_nn hlam hcoer hrem hε' hlam' hnp
  have hterm0 : u k ^ 2 / √(1 + ξsq k / (lam * α)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).1 hE0 k hk
  have hden_pos : 0 < √(1 + ξsq k / (lam * α)) := by
    have h1 : 0 ≤ ξsq k / (lam * α) := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le
    exact Real.sqrt_pos.2 (by linarith)
  have hu2 : u k ^ 2 = 0 := (div_eq_zero_iff.1 hterm0).resolve_right hden_pos.ne'
  exact sq_eq_zero_iff.1 hu2

/-- **Large-`λ` Full 3-Component Symmetric-2-Tensor Model-Symbol Coercivity under an Assumed
Remainder Bound (the perturbed model form has no kernel on the finite mode set `s`):** lifts
`NC-8`'s model-symbol bound `uv_conjugated_normal_op_sym2_coercivity_3D` across a free real
remainder `R` assumed to be bounded by `(C_rem / √lam + C_ε * ε) * E_{H^{-5/2}}(h₁₁, h₁₂, h₂₂)`. -/
theorem uv_curved_normal_op_sym2_coercivity_3D {ι : Type*} (s : Finset ι)
    {lam α C_rem C_ε ε R : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hCrem : 0 ≤ C_rem)
    (ξsq h₁₁ h₁₂ h₂₂ : ι → ℝ) (hξ_nn : ∀ k ∈ s, 0 ≤ ξsq k)
    (hrem : |R| ≤ (C_rem / √lam + C_ε * ε) *
      ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
        (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ))
    (hε_small : C_ε * ε ≤ 1 / (400000 * Real.exp 1))
    (hlam_large : (400000 * Real.exp 1 * C_rem) ^ 2 ≤ lam) :
    ((1 / (200000 * Real.exp 1)) *
        ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
          (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) ≤
      (∑ k ∈ s, uvSym2Symbol3D (ξsq k / (lam * α)) (h₁₁ k) (h₁₂ k) (h₂₂ k)) + R) ∧
    (((∑ k ∈ s, uvSym2Symbol3D (ξsq k / (lam * α)) (h₁₁ k) (h₁₂ k) (h₂₂ k)) + R ≤ 0) →
      ∀ k ∈ s, h₁₁ k = 0 ∧ h₁₂ k = 0 ∧ h₂₂ k = 0) := by
  set E : ℝ := ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
      (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun k hk => by
    have h1 : 0 ≤ ξsq k / (lam * α) := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le
    exact div_nonneg (by positivity) (Real.rpow_pos_of_pos (by linarith) _).le
  have hc₀_pos : 0 < 1 / (100000 * Real.exp 1) := by positivity
  have hcoer := uv_conjugated_normal_op_sym2_coercivity_3D s hlam hα ξsq h₁₁ h₁₂ h₂₂ hξ_nn
  have hε' : C_ε * ε ≤ (1 / (100000 * Real.exp 1)) / 4 := by
    linarith [show (1 / (100000 * Real.exp 1)) / 4 = 1 / (400000 * Real.exp 1) by ring]
  have hlam' : (4 * C_rem / (1 / (100000 * Real.exp 1))) ^ 2 ≤ lam := by
    have heq : 4 * C_rem / (1 / (100000 * Real.exp 1)) = 400000 * Real.exp 1 * C_rem := by
      rw [div_div_eq_mul_div, div_one]; ring
    rwa [heq]
  have hlo := coercive_perturbation_lower_bound hc₀_pos hCrem hE_nn hlam hcoer hrem hε' hlam'
  refine ⟨by linarith [show (1 / (100000 * Real.exp 1)) / 2 * E =
      (1 / (200000 * Real.exp 1)) * E by ring], fun hnp k hk => ?_⟩
  have hE0 := large_lambda_coercive_injectivity hc₀_pos hCrem hE_nn hlam hcoer hrem hε' hlam' hnp
  have hterm0 : (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
      (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by
      have h1 : 0 ≤ ξsq j / (lam * α) := div_nonneg (hξ_nn j hj) (mul_pos hlam hα).le
      exact div_nonneg (by positivity) (Real.rpow_pos_of_pos (by linarith) _).le)).1 hE0 k hk
  have hden_pos : 0 < (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) := by
    have h1 : 0 ≤ ξsq k / (lam * α) := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le
    exact Real.rpow_pos_of_pos (by linarith) _
  have hsum0 : h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2 = 0 :=
    (div_eq_zero_iff.1 hterm0).resolve_right hden_pos.ne'
  refine ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (h₁₁ k), sq_nonneg (h₁₂ k), sq_nonneg (h₂₂ k)]),
    sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (h₁₁ k), sq_nonneg (h₁₂ k), sq_nonneg (h₂₂ k)]),
    sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (h₁₁ k), sq_nonneg (h₁₂ k), sq_nonneg (h₂₂ k)])⟩

/-- **Schur-Bounded Variable-Coefficient Kernel Perturbation of the 3D Sym2 Conjugated Normal
Operator:** directly combines `schur_test_finset_quadratic_bound` (Section 1) with
`uv_curved_normal_op_sym2_coercivity_3D`: if the curved-metric off-diagonal remainder matrix
`K : ι → ι → ℝ` acting on the weighted `H^{-5/4}` channel amplitudes has row/column `ℓ¹` norms
bounded by `M₁, M₂` with `√(M₁ * M₂) ≤ C_rem / √lam + C_ε * ε`, then the perturbed model form
has no kernel across all 3 radial-gauged tensor components (a statement about the model symbol
plus `K`; no curved metric appears). -/
theorem uv_curved_normal_op_sym2_schur_kernel_coercivity_3D {ι : Type*} (s : Finset ι)
    {lam α C_rem C_ε ε M₁ M₂ : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hCrem : 0 ≤ C_rem) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (ξsq h₁₁ h₁₂ h₂₂ : ι → ℝ) (K : ι → ι → ℝ)
    (hξ_nn : ∀ k ∈ s, 0 ≤ ξsq k)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |K i j| ≤ M₁)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, |K i j| ≤ M₂)
    (hM_bd : √(M₁ * M₂) ≤ C_rem / √lam + C_ε * ε)
    (hε_small : C_ε * ε ≤ 1 / (400000 * Real.exp 1))
    (hlam_large : (400000 * Real.exp 1 * C_rem) ^ 2 ≤ lam) :
    let w : ι → ℝ := fun k => (1 + ξsq k / (lam * α)) ^ (-(5 / 4 : ℝ))
    let R : ℝ :=
      (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₁ j) * (w i * h₁₁ i)) +
      2 * (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₂ j) * (w i * h₁₂ i)) +
      (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₂₂ j) * (w i * h₂₂ i))
    ((∑ k ∈ s, uvSym2Symbol3D (ξsq k / (lam * α)) (h₁₁ k) (h₁₂ k) (h₂₂ k)) + R ≤ 0) →
      ∀ k ∈ s, h₁₁ k = 0 ∧ h₁₂ k = 0 ∧ h₂₂ k = 0 := by
  dsimp only
  set w : ι → ℝ := fun k => (1 + ξsq k / (lam * α)) ^ (-(5 / 4 : ℝ))
  have hw_sq : ∀ k ∈ s, w k ^ 2 = ((1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ))⁻¹ := fun k hk => by
    have hpos : 0 < 1 + ξsq k / (lam * α) := by
      have := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le; linarith
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    congr 1; norm_num
  have hS1 := schur_test_finset_quadratic_bound s K (fun k => w k * h₁₁ k) hM₁ hM₂ hrow hcol
  have hS2 := schur_test_finset_quadratic_bound s K (fun k => w k * h₁₂ k) hM₁ hM₂ hrow hcol
  have hS3 := schur_test_finset_quadratic_bound s K (fun k => w k * h₂₂ k) hM₁ hM₂ hrow hcol
  have hrem : |(∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₁ j) * (w i * h₁₁ i)) +
        2 * (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₂ j) * (w i * h₁₂ i)) +
        (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₂₂ j) * (w i * h₂₂ i))| ≤
      (C_rem / √lam + C_ε * ε) *
        ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
          (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) := by
    have hS2' : |2 * (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₂ j) * (w i * h₁₂ i))| ≤
        2 * (√(M₁ * M₂) * ∑ k ∈ s, (w k * h₁₂ k) ^ 2) := by
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hS2 zero_le_two
    have htri : |(∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₁ j) * (w i * h₁₁ i)) +
          2 * (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₁₂ j) * (w i * h₁₂ i)) +
          (∑ i ∈ s, ∑ j ∈ s, K i j * (w j * h₂₂ j) * (w i * h₂₂ i))| ≤
        √(M₁ * M₂) * ((∑ k ∈ s, (w k * h₁₁ k) ^ 2) + 2 * (∑ k ∈ s, (w k * h₁₂ k) ^ 2) +
          (∑ k ∈ s, (w k * h₂₂ k) ^ 2)) := by
      have h1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hS1 hS2'))
        hS3)
      linarith
    have hsum_eq : (∑ k ∈ s, (w k * h₁₁ k) ^ 2) + 2 * (∑ k ∈ s, (w k * h₁₂ k) ^ 2) +
        (∑ k ∈ s, (w k * h₂₂ k) ^ 2) =
        ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
          (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_pow, mul_pow, mul_pow, hw_sq k hk, div_eq_mul_inv]
      ring
    rw [hsum_eq] at htri
    have hE_nn : 0 ≤ ∑ k ∈ s, (h₁₁ k ^ 2 + 2 * h₁₂ k ^ 2 + h₂₂ k ^ 2) /
        (1 + ξsq k / (lam * α)) ^ (5 / 2 : ℝ) :=
      Finset.sum_nonneg fun k hk => by
        have := div_nonneg (hξ_nn k hk) (mul_pos hlam hα).le
        exact div_nonneg (by positivity) (Real.rpow_pos_of_pos (by linarith) _).le
    exact htri.trans (mul_le_mul_of_nonneg_right hM_bd hE_nn)
  exact (uv_curved_normal_op_sym2_coercivity_3D s hlam hα hCrem ξsq h₁₁ h₁₂ h₂₂ hξ_nn hrem
    hε_small hlam_large).2

/-! ## Section 4: Packaging of the NC-8 Closure Lemma & Concrete Curved Witness -/

/-- **Packaging of the `NC-8` closure lemma:** composes `large_lambda_coercive_injectivity`
(Section 1) with `NC-8`'s topological `sInf` closure
`suv_local_to_global_outer_shell_layer_stripping_3D`. If at every level a coercive quadratic form
`E`, with `Q₀ + R ≤ 0`, controls the cap difference (faithfulness `E = 0 → g₁ = g₀`), then
`g₁ = g₀` on the shell. `E`, `Q₀`, `R` are free real numbers, not yet connected to `g₀`, `g₁` or
the boundary distance data; taking `E = Q₀ = R = 0` shows the hypothesis `hcoer_cap` is
equivalent to the closure lemma's local cap hypothesis, so this restates that lemma.

In detail: given two continuous 3D metrics `g₀, g₁` on `outerShell3D r₀ R` agreeing on `S²_R`,
if at every
peeling level `R₁ ∈ (r₀, R]` where `g₁ = g₀` on `outerShell3D R₁ R`, the residual difference on a
thin cap `outerShell3D (max r₀ (R₁ - ε)) R₁` carries a non-positive curved conjugated normal
quadratic form `Q₀ + R ≤ 0` with symbol coercivity `c₀ * E ≤ Q₀`, curved remainder
`|R| ≤ (C_rem / √lam + C_ε * ε) * E` at thresholds `C_ε * ε ≤ c₀ / 4` and `(4 C_rem / c₀)² ≤ lam`,
and faithfulness `E = 0 → g₁ = g₀` on the cap, then `g₁ = g₀` on all of `outerShell3D r₀ R`. -/
theorem suv_curved_coercive_global_outer_shell_rigidity_3D {r₀ R : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hg₀_c : ContinuousOn g₀ (outerShell3D r₀ R))
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hbdry_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, g₁ x = g₀ x)
    (hcoer_cap : ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      (∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x) →
      ∃ (ε c₀ C_rem C_ε lam E Q₀ R_rem : ℝ),
        0 < ε ∧ 0 < c₀ ∧ 0 ≤ C_rem ∧ 0 ≤ E ∧ 0 < lam ∧
        c₀ * E ≤ Q₀ ∧
        |R_rem| ≤ (C_rem / √lam + C_ε * ε) * E ∧
        C_ε * ε ≤ c₀ / 4 ∧
        (4 * C_rem / c₀) ^ 2 ≤ lam ∧
        Q₀ + R_rem ≤ 0 ∧
        (E = 0 → ∀ x ∈ outerShell3D (max r₀ (R₁ - ε)) R₁, g₁ x = g₀ x)) :
    ∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x := by
  refine suv_local_to_global_outer_shell_layer_stripping_3D hr₀ hr₀R hg₀_c hg₁_c hbdry_eq ?_
  intro R₁ hr₀R₁ hR₁R hcol
  obtain ⟨ε, c₀, C_rem, C_ε, lam, E, Q₀, R_rem, hε, hc₀, hCrem, hE, hlam,
    hcoer, hrem, hε_sm, hlam_lg, hnp, hfaith⟩ := hcoer_cap R₁ hr₀R₁ hR₁R hcol
  have hE0 := large_lambda_coercive_injectivity hc₀ hCrem hE hlam hcoer hrem hε_sm hlam_lg hnp
  exact ⟨ε, hε, hfaith hE0⟩

/-- **Exact Lipschitz Constants for `nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) on the Unit
Ball:** proves `L_g = 1 / 4` and `L_Dg = 1 / 20` (note that the off-diagonal `ε`-anisotropy term in
`Dg_ε` is spatially constant and cancels identically!). -/
theorem nonRadialAnisoCurvedMetric3D_lipschitz_bounds_3D {ε : ℝ} (hε : |ε| ≤ 1 / 10) :
    (∀ x ∈ outerShell3D (1 / 2) 1, ∀ y ∈ outerShell3D (1 / 2) 1,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        |nonRadialAnisoCurvedMetric3D ε x a b - nonRadialAnisoCurvedMetric3D ε y a b| ≤
          (1 / 4) * ‖x - y‖ * ‖a‖ * ‖b‖) ∧
    (∀ x ∈ outerShell3D (1 / 2) 1, ∀ y ∈ outerShell3D (1 / 2) 1,
      ∀ a b w : EuclideanSpace ℝ (Fin 3),
        |nonRadialAnisoCurvedMetric3DDeriv ε x a b w -
          nonRadialAnisoCurvedMetric3DDeriv ε y a b w| ≤
          (1 / 20) * ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖) := by
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hq_bd : ∀ z ∈ outerShell3D (1 / 2) 1,
      1 ≤ quadIndex 1 (1 / 100) ‖z‖ ∧ quadIndex 1 (1 / 100) ‖z‖ ≤ 101 / 100 := fun z hz => by
    dsimp only [quadIndex]
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hz.2]
    exact ⟨by nlinarith [sq_nonneg ‖z‖], by nlinarith⟩
  have hq_lip : ∀ x ∈ outerShell3D (1 / 2) 1, ∀ y ∈ outerShell3D (1 / 2) 1,
      |quadIndex 1 (1 / 100) ‖x‖ - quadIndex 1 (1 / 100) ‖y‖| ≤ (2 / 100) * ‖x - y‖ :=
    fun x hx y hy => by
      dsimp only [quadIndex]
      have hfac : (1 + 1 / 100 * ‖x‖ ^ 2) - (1 + 1 / 100 * ‖y‖ ^ 2) =
          (1 / 100) * (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100),
        abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      have hsum : ‖x‖ + ‖y‖ ≤ 2 := by linarith [hx.2, hy.2]
      have hdiff : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 100))
        hdiff (abs_nonneg _) (by positivity)
      linarith
  constructor
  · intro x hx y hy a b
    simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, smul_eq_mul,
      conformalMetric_apply]
    have hsp : (quadIndex 1 (1 / 100) ‖x‖ ^ 2 * inner ℝ a b +
          ε * inner ℝ e0 x * anisoShear01 a b) -
        (quadIndex 1 (1 / 100) ‖y‖ ^ 2 * inner ℝ a b +
          ε * inner ℝ e0 y * anisoShear01 a b) =
        (quadIndex 1 (1 / 100) ‖x‖ ^ 2 - quadIndex 1 (1 / 100) ‖y‖ ^ 2) * inner ℝ a b +
        ε * inner ℝ e0 (x - y) * anisoShear01 a b := by
      rw [inner_sub_right]; ring
    change |(quadIndex 1 (1 / 100) ‖x‖ ^ 2 * inner ℝ a b +
        ε * inner ℝ e0 x * anisoShear01 a b) -
      (quadIndex 1 (1 / 100) ‖y‖ ^ 2 * inner ℝ a b +
        ε * inner ℝ e0 y * anisoShear01 a b)| ≤ _
    rw [hsp]
    have h1 : |(quadIndex 1 (1 / 100) ‖x‖ ^ 2 - quadIndex 1 (1 / 100) ‖y‖ ^ 2) * inner ℝ a b| ≤
        (1 / 20) * ‖x - y‖ * ‖a‖ * ‖b‖ := by
      rw [abs_mul, show quadIndex 1 (1 / 100) ‖x‖ ^ 2 - quadIndex 1 (1 / 100) ‖y‖ ^ 2 =
        (quadIndex 1 (1 / 100) ‖x‖ + quadIndex 1 (1 / 100) ‖y‖) *
        (quadIndex 1 (1 / 100) ‖x‖ - quadIndex 1 (1 / 100) ‖y‖) by ring,
        abs_mul, abs_of_nonneg (by linarith [(hq_bd x hx).1, (hq_bd y hy).1])]
      have hqs : quadIndex 1 (1 / 100) ‖x‖ + quadIndex 1 (1 / 100) ‖y‖ ≤ 202 / 100 := by
        linarith [(hq_bd x hx).2, (hq_bd y hy).2]
      have hq2 : (quadIndex 1 (1 / 100) ‖x‖ + quadIndex 1 (1 / 100) ‖y‖) *
          |quadIndex 1 (1 / 100) ‖x‖ - quadIndex 1 (1 / 100) ‖y‖| ≤ (1 / 20) * ‖x - y‖ := by
        have hm := mul_le_mul hqs (hq_lip x hx y hy) (abs_nonneg _) (by norm_num)
        linarith [norm_nonneg (x - y)]
      have hm := mul_le_mul hq2 (abs_real_inner_le_norm a b) (abs_nonneg _) (by positivity)
      linarith
    have h2 : |ε * inner ℝ e0 (x - y) * anisoShear01 a b| ≤ (1 / 5) * ‖x - y‖ * ‖a‖ * ‖b‖ := by
      rw [abs_mul, abs_mul]
      have hi : |inner ℝ e0 (x - y)| ≤ ‖x - y‖ := by
        have := abs_real_inner_le_norm e0 (x - y); rwa [he0_norm, one_mul] at this
      have hm1 := mul_le_mul hε hi (abs_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hm1 (anisoShear01_abs_le a b) (abs_nonneg _) (by positivity)
      linarith [show (1 / 10 : ℝ) * ‖x - y‖ * (2 * ‖a‖ * ‖b‖) =
        (1 / 5) * ‖x - y‖ * ‖a‖ * ‖b‖ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · intro x hx y hy a b w
    simp only [nonRadialAnisoCurvedMetric3DDeriv, add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    have hsp : ((4 / 100 : ℝ) * quadIndex 1 (1 / 100) ‖x‖ * inner ℝ a b * inner ℝ x w +
          ε * anisoShear01 a b * inner ℝ e0 w) -
        ((4 / 100 : ℝ) * quadIndex 1 (1 / 100) ‖y‖ * inner ℝ a b * inner ℝ y w +
          ε * anisoShear01 a b * inner ℝ e0 w) =
        (4 / 100 : ℝ) * inner ℝ a b *
          ((quadIndex 1 (1 / 100) ‖x‖ - quadIndex 1 (1 / 100) ‖y‖) * inner ℝ x w +
            quadIndex 1 (1 / 100) ‖y‖ * inner ℝ (x - y) w) := by
      rw [inner_sub_left]; ring
    change |((4 / 100 : ℝ) * quadIndex 1 (1 / 100) ‖x‖ * inner ℝ a b * inner ℝ x w +
        ε * anisoShear01 a b * inner ℝ e0 w) -
      ((4 / 100 : ℝ) * quadIndex 1 (1 / 100) ‖y‖ * inner ℝ a b * inner ℝ y w +
        ε * anisoShear01 a b * inner ℝ e0 w)| ≤ _
    rw [hsp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 100)]
    have h1 : |(quadIndex 1 (1 / 100) ‖x‖ - quadIndex 1 (1 / 100) ‖y‖) * inner ℝ x w| ≤
        (2 / 100) * ‖x - y‖ * ‖w‖ := by
      rw [abs_mul]
      have hix : |inner ℝ x w| ≤ ‖w‖ := by
        have := abs_real_inner_le_norm x w
        have := mul_le_mul_of_nonneg_right hx.2 (norm_nonneg w)
        linarith
      exact mul_le_mul (hq_lip x hx y hy) hix (abs_nonneg _) (by positivity)
    have h2 : |quadIndex 1 (1 / 100) ‖y‖ * inner ℝ (x - y) w| ≤
        (101 / 100) * ‖x - y‖ * ‖w‖ := by
      rw [abs_mul, abs_of_pos (by linarith [(hq_bd y hy).1])]
      have hm := mul_le_mul (hq_bd y hy).2 (abs_real_inner_le_norm (x - y) w)
        (abs_nonneg _) (by norm_num)
      linarith
    have hsum : |(quadIndex 1 (1 / 100) ‖x‖ - quadIndex 1 (1 / 100) ‖y‖) * inner ℝ x w +
        quadIndex 1 (1 / 100) ‖y‖ * inner ℝ (x - y) w| ≤ (103 / 100) * ‖x - y‖ * ‖w‖ :=
      (abs_add_le _ _).trans (by linarith)
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a b) (by norm_num : (0 : ℝ) ≤ 4 / 100))
      hsum (abs_nonneg _) (by positivity)
    have hcoef : (4 / 100 : ℝ) * (103 / 100) ≤ 1 / 20 := by norm_num
    have hfin := mul_le_mul_of_nonneg_right hcoef
      (by positivity : (0 : ℝ) ≤ ‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖)
    linarith [show (4 / 100 : ℝ) * (‖a‖ * ‖b‖) * ((103 / 100) * ‖x - y‖ * ‖w‖) =
      (4 / 100 : ℝ) * (103 / 100) * (‖x - y‖ * ‖a‖ * ‖b‖ * ‖w‖) by ring]

/-- **Concrete Non-Radial Curved-Metric Stationary-Phase Dominance Witness:**
on the genuinely non-radial off-diagonal curved 3D metric `g₀ = nonRadialAnisoCurvedMetric3D ε`
(`|ε| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1`, for EVERY unit-speed grazing geodesic `γ` with
`τ ≥ 1 / 4` and EVERY `1`-Lipschitz, `1`-bounded scalar field `f`, there exists an explicit
Carleman threshold `λ₀ > 0` such that for ALL `lam ≥ λ₀`, the total curved-metric phase + trajectory
deviation error `|I_λ (f ∘ γ) - I_λ^{osc} (f)|` is strictly LESS than HALF the Gaussian main-term
lower bound `2 * exp (-1 / 2) / √(lam * (7 / 2))`! -/
theorem nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D {ε : ℝ} (hε : |ε| ≤ 1 / 10) :
    let g₀ := nonRadialAnisoCurvedMetric3D ε
    let Dg₀ := nonRadialAnisoCurvedMetric3DDeriv ε
    ∃ lam₀ > 0, ∀ (τ lam : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      (1 / 4 : ℝ) ≤ τ → lam₀ ≤ lam →
      IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' (1 / 2) 1 τ →
      g₀ (γ 0) (γ' 0) (γ' 0) = 1 →
      ContinuousOn (fun t => f (γ t)) (Icc (-τ) τ) →
      ContinuousOn (fun t => f (γ 0 + t • γ' 0)) (Icc (-τ) τ) →
      (∀ t ∈ Icc (-τ) τ, |f (γ t)| ≤ 1) →
      (∀ t ∈ Icc (-τ) τ, |f (γ t) - f (γ 0 + t • γ' 0)| ≤ ‖γ t - (γ 0 + t • γ' 0)‖) →
      let κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
      |conjugatedGrazingXRay3D lam (fun t => f (γ t)) γ τ -
        (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2) * f (γ 0 + t • γ' 0))| <
        (1 / 2) * (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2)) := by
  dsimp only
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  obtain ⟨hLg0, hLDg0⟩ := nonRadialAnisoCurvedMetric3D_lipschitz_bounds_3D hε
  -- Explicit uniform constants `(r₀=1/2, R=1, c₀=1/2, C₀=2, M_Dg₀=1/4, L_g=1/4, L_Dg=1/20)`.
  set M₂ : ℝ := (3 / (2 * (1 / 2 : ℝ) ^ 2)) * (1 / 4)
  set L_acc : ℝ := ((1 / 4) * M₂ / √(1 / 2) + (3 / 2) * (1 / 20) / ((1 / 2) * √(1 / 2)) +
      3 * (1 / 4) * M₂ / √(1 / 2)) / (1 / 2)
  set C₃ : ℝ := (2 / √(1 / 2)) * M₂ + (1 / √(1 / 2)) * M₂ + 1 * L_acc
  set κ_min : ℝ := (1 - (3 / (2 * (1 / 2 : ℝ))) * (1 / 4) * 1) / 2
  have hκ_min_eq : κ_min = 1 / 8 := by dsimp only [κ_min]; norm_num
  have hM₂_eq : M₂ = 3 / 2 := by dsimp only [M₂]; norm_num
  have hC₃_pos : 0 < C₃ := by positivity
  -- Choose `lam₀ = max 128 ((2 * √(7/2) * exp (1/2) * K_err + 1) ^ 2)`.
  set K_err : ℝ := 4 * (C₃ / 6) / κ_min ^ 2 + (3 * M₂ / 2) / (κ_min * √κ_min)
  have hK_err_pos : 0 < K_err := by
    have : 0 < κ_min := by rw [hκ_min_eq]; norm_num
    positivity
  set lam₀ : ℝ := max 128 ((2 * √(7 / 2) * Real.exp (1 / 2) * K_err + 1) ^ 2)
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 128) (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun τ lam γ γ' γ'' f hτ_ge hlam_ge hgeo hunit
    hfγ_c hflin_c hf_bd hf_lip => ?_⟩
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam_ge
  have hlam_ge1 : 1 ≤ lam := (by norm_num : (1 : ℝ) ≤ 128).trans ((le_max_left _ _).trans hlam_ge)
  have hlam_ge128 : 128 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hrt_lam : 1 ≤ √lam := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_ge1
  set κ₀ : ℝ := ‖γ' 0‖ ^ 2 + inner ℝ (γ 0) (γ'' 0)
  obtain ⟨-, -, -, -, hφ''_bd, -⟩ :=
    nonradial_grazing_geodesic_bounds_3D (by norm_num) (by norm_num) (by norm_num) hconv0
      hs0 hc0 hd0 hlo0 hhi0 hDg0 hgeo hunit
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hκ₀_ge : κ_min ≤ κ₀ := (hφ''_bd 0 h0_mem).1
  have hκ₀_le : κ₀ ≤ 7 / 2 := by
    have h := (hφ''_bd 0 h0_mem).2
    linarith [show (1 + 3 / (2 * (1 / 2 : ℝ)) * (1 / 4) * 1) / (1 / 2 : ℝ) = 7 / 2 by norm_num]
  have hκ_min_pos : 0 < κ_min := by rw [hκ_min_eq]; norm_num
  have hκ₀_pos : 0 < κ₀ := hκ_min_pos.trans_le hκ₀_ge
  have hsp := nonradial_curved_grazing_xray_stationary_phase_3D
    (r₀ := 1 / 2) (R := 1) (c₀ := 1 / 2) (C₀ := 2) (M_Dg₀ := 1 / 4)
    (L_g := 1 / 4) (L_Dg := 1 / 20) (L := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hlam_pos zero_le_one zero_le_one hconv0 hs0 hc0 hd0 hlo0 hhi0 hDg0 hLg0 hLDg0
    hgeo hunit hfγ_c hflin_c hf_bd (by simpa [one_mul] using hf_lip)
  -- Upper bound on RHS of `hsp` by `K_err / lam`.
  have herr_le : 4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) +
      (3 * 1 * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) ≤ K_err / lam := by
    have h1 : 4 * 1 * (C₃ / 6) / (lam * κ_min ^ 2) = (4 * (C₃ / 6) / κ_min ^ 2) / lam := by ring
    have h2 : (3 * 1 * M₂ / 2) / ((lam * κ₀) * √(lam * κ₀)) ≤
        ((3 * M₂ / 2) / (κ_min * √κ_min)) / lam := by
      have hden_le : lam * (κ_min * √κ_min) ≤ (lam * κ₀) * √(lam * κ₀) := by
        rw [Real.sqrt_mul hlam_pos.le]
        have hrt_κ : √κ_min ≤ √κ₀ := Real.sqrt_le_sqrt hκ₀_ge
        have hprod1 : κ_min * √κ_min ≤ κ₀ * √κ₀ :=
          mul_le_mul hκ₀_ge hrt_κ (Real.sqrt_nonneg _) hκ₀_pos.le
        have hprod2 : lam * (κ_min * √κ_min) ≤ lam * (κ₀ * √κ₀) :=
          mul_le_mul_of_nonneg_left hprod1 hlam_pos.le
        have hprod3 : lam * (κ₀ * √κ₀) ≤ (lam * (κ₀ * √κ₀)) * √lam :=
          le_mul_of_one_le_right (by positivity) hrt_lam
        linarith
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * M₂ / 2)
        (by positivity : 0 < lam * (κ_min * √κ_min)) hden_le
      linarith [show (3 * M₂ / 2) / (lam * (κ_min * √κ_min)) =
        ((3 * M₂ / 2) / (κ_min * √κ_min)) / lam by ring]
    dsimp only [K_err]
    linarith [show (4 * (C₃ / 6) / κ_min ^ 2 + (3 * M₂ / 2) / (κ_min * √κ_min)) / lam =
      (4 * (C₃ / 6) / κ_min ^ 2) / lam + ((3 * M₂ / 2) / (κ_min * √κ_min)) / lam by ring]
  -- Lower bound on Gaussian main signal: `1 / √(lam * κ₀) ≤ 1 / 4 ≤ τ`.
  have hmain_lo : Real.exp (-(1 / 2)) / (√lam * √(7 / 2)) ≤
      (1 / 2) * (∫ t in (-τ)..τ, Real.exp (-(lam * κ₀ / 2) * t ^ 2)) := by
    have hg := gaussian_integral_lower_bound (a := lam * κ₀) (mul_pos hlam_pos hκ₀_pos) hgeo.hτ
    have hinv_le_τ : 1 / √(lam * κ₀) ≤ τ := by
      have h16 : (16 : ℝ) ≤ lam * κ₀ := by
        have := mul_le_mul hlam_ge128 hκ₀_ge hκ_min_pos.le hlam_pos.le
        rw [hκ_min_eq] at this; linarith
      have hrt4 : (4 : ℝ) ≤ √(lam * κ₀) := by
        rw [show (4 : ℝ) = √16 by norm_num]; exact Real.sqrt_le_sqrt h16
      have hinv : 1 / √(lam * κ₀) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hrt4
      exact hinv.trans hτ_ge
    rw [min_eq_right hinv_le_τ] at hg
    have hrt_le : √(lam * κ₀) ≤ √lam * √(7 / 2) := by
      rw [Real.sqrt_mul hlam_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ₀_le) (Real.sqrt_nonneg _)
    have hinv_ge : 1 / (√lam * √(7 / 2)) ≤ 1 / √(lam * κ₀) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos hlam_pos hκ₀_pos)) hrt_le
    have hm := mul_le_mul_of_nonneg_left hinv_ge (Real.exp_pos (-(1 / 2))).le
    linarith [show Real.exp (-(1 / 2)) * (1 / (√lam * √(7 / 2))) =
      Real.exp (-(1 / 2)) / (√lam * √(7 / 2)) by ring,
      show (1 / 2) * (2 * Real.exp (-(1 / 2)) * (1 / √(lam * κ₀))) =
        Real.exp (-(1 / 2)) * (1 / √(lam * κ₀)) by ring]
  -- Compare `K_err / lam < Real.exp (-(1 / 2)) / (√lam * √(7 / 2))` using `lam ≥ lam₀`!
  have hstrict : K_err / lam < Real.exp (-(1 / 2)) / (√lam * √(7 / 2)) := by
    have hrt_big : 2 * √(7 / 2) * Real.exp (1 / 2) * K_err + 1 ≤ √lam := by
      have h1 := Real.sqrt_le_sqrt ((le_max_right _ _).trans hlam_ge)
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hrt_lt : √(7 / 2) * Real.exp (1 / 2) * K_err < √lam := by linarith
    have hmul : K_err * √(7 / 2) < √lam * Real.exp (-(1 / 2)) := by
      have h1 := mul_lt_mul_of_pos_right hrt_lt (Real.exp_pos (-(1 / 2)))
      have h2 : √(7 / 2) * Real.exp (1 / 2) * K_err * Real.exp (-(1 / 2)) = K_err * √(7 / 2) := by
        have he : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
          rw [← Real.exp_add]; norm_num
        rw [show √(7 / 2) * Real.exp (1 / 2) * K_err * Real.exp (-(1 / 2)) =
          K_err * √(7 / 2) * (Real.exp (1 / 2) * Real.exp (-(1 / 2))) by ring, he, mul_one]
      linarith
    rw [div_lt_div_iff₀ hlam_pos (by positivity)]
    have hrt_pos : 0 < √lam := Real.sqrt_pos.2 hlam_pos
    have hstep := mul_lt_mul_of_pos_left hmul hrt_pos
    have h_rhs : √lam * (√lam * Real.exp (-(1 / 2))) = Real.exp (-(1 / 2)) * lam := by
      rw [show √lam * (√lam * Real.exp (-(1 / 2))) = (√lam * √lam) * Real.exp (-(1 / 2)) by ring,
        Real.mul_self_sqrt hlam_pos.le, mul_comm]
    linarith [show √lam * (K_err * √(7 / 2)) = K_err * (√lam * √(7 / 2)) by ring]
  exact ((hsp.trans herr_le).trans_lt hstrict).trans_le hmain_lo

end

end MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D
