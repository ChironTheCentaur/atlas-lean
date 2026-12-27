/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D
public import MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

/-!
# Near-Flat 3D Boundary Rigidity Sub-Eikonal Calibration & Disjoint-Patch Travel-Time Bridge

This module establishes the **exact nonlinear Riemannian distance (`riemDist`, `sInf` over all `C¹`
admissible curves) quadratic Taylor linearization** near the flat Euclidean metric `I₃` on convex
3D domains `Ω = closedBall 0 R_Ω`, together with the **disjoint source/receiver boundary-cap
(`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) travel-time to Sharafutdinov 2-tensor X-ray (`rayTransform2`)
reduction**:

1. **Orthogonal Young Sub-Eikonal Calibration Algebra & General `C¹` `riemDist` Bounds
   (`Section 1`):**
   - `calibration_orthogonal_quad_bound_3D` & `calibration_orthogonal_speed_bound_3D`: for any unit
     direction `θ ∈ R3`, orthogonal gradient correction `w_⊥ ⊥ θ` (`‖w_⊥‖ ≤ M_w ε`), and symmetric
     perturbation `H` (`|uᵀ H v| ≤ ε ‖u‖ ‖v‖`, `0 ≤ ε ≤ 1 / 4`, `M_w ε ≤ 1 / 2`), proves
     `|⟪(1 + q / 2) • θ + w_⊥, v⟫| ≤ (1 + (5 + 9 M_w²) ε²) * riemSpeed (fun _ => 1 + H) y v`
     for every tangent vector `v ∈ ℝ³`, absorbing the transverse `O(ε)` cross term into the
     positive-definite orthogonal speed `(1/2) ‖v_⊥‖²` with purely `O(ε²)` calibration defect!
   - `subEikonal_lower_bound_riemDist_3D`: any `C¹` sub-eikonal calibration `|fderiv ℝ u y v| ≤
     K * riemSpeed g y v` on `Ω` yields `u q - u p ≤ K * riemDist Ω g p q` across the infimum over
     **all** `C¹` `AdmissibleCurve Ω p q γ`.
   - `admissibleCurve_straightChord_of_convex` & `riemDist_le_symmChord_len_3D`: upper bound
     `riemDist Ω g (x - T • θ) (x + T • θ) ≤ riemCurveLen g (fun s => x + s • θ) (-T) T`.
2. **Explicit `C¹` Ray-Primitive Sub-Eikonal Calibration `rayPrimitiveCalib3D` (`Section 2`):**
   - `rayPrimitiveCalib3D`: closed-form fixed-interval `[0, 1]` parametric integral representation
     of `y ↦ ⟪θ, y⟫ + (1 / 2) ∫_{-R_Ω}^{⟪θ, y⟫} θᵀ h(y_⊥ + s θ) θ ds`, proven globally `C¹(ℝ³)` via
     `ContDiff.parametric_integral` with zero geodesic-ODE shooting assumptions.
   - `fderiv_rayPrimitiveCalib3D_along` (`= 1 + (1 / 2) θᵀ h(y) θ`),
     `abs_fderiv_rayPrimitiveCalib3D_perp_le` (`≤ R_Ω L_Q ‖v_⊥‖`), and
     `rayPrimitiveCalib3D_subEikonal_on_ball`: full sub-eikonal speed bound on `closedBall 0 R_Ω`.
   - `rayPrimitiveCalib3D_symmChord_diff_eq`: exact evaluation `2 T + (1 / 2) I₂ h (x, θ)` across
     boundary chords spanning `supp h ⊂ closedBall 0 R_0`.
3. **True `riemDist` (`sInf` over All `C¹` Curves) Two-Metric Quadratic Linearization
   (`Section 3`):**
   - `riemDist_near_flat_quadratic_linearization_3D`: proves
     `|riemDist (closedBall 0 R_Ω) (1 + h) (x - T • θ) (x + T • θ) - 2 T - (1 / 2) I₂ h (x, θ)|
       ≤ C_cal * ε²` directly for true `riemDist`!
   - `riemDist_two_metric_rayTransform2_bridge_3D`: for any two near-flat `C¹` metrics
     `g₁ = 1 + h₁`, `g₂ = 1 + h₂`, travel-time discrepancy `|d_{g₁}(p, q) - d_{g₂}(p, q)| ≤ δ`
     bounds `‖rayTransform2 (realSymTensorToC (h₁ - h₂)) x θ‖ ≤ 2 δ + 4 C_cal ε²`.
4. **Disjoint Antipodal Source/Receiver Boundary Caps `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) & Direction-Cap
   Illumination (`Section 4`):**
   - `bdryCap3D`, `bdryCap3D_disjoint_antipodal`, `chordEndpoints_mem_disjoint_bdryCaps_3D`, and
     `disjoint_patch_riemDist_to_rayTransform2_cap_3D`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real Matrix
open scoped Topology BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

namespace MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D

/-! ## Section 1: Orthogonal Young Sub-Eikonal Calibration Algebra & General `C¹` `riemDist`
    Bounds -/

lemma continuous_finsetSum3D {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma contDiff_finsetSum3D {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Pythagorean identity `‖x + s • θ‖² = ‖x‖² + s²` whenever `‖θ‖ = 1` and `⟪θ, x⟫ = 0`. -/
lemma norm_add_smul_orth_sq {x θ : R3} (hθ : ‖θ‖ = 1) (horth : ⟪θ, x⟫ = 0) (s : ℝ) :
    ‖x + s • θ‖ ^ 2 = ‖x‖ ^ 2 + s ^ 2 := by
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hxθ : ⟪x, θ⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    horth, hxθ, hθ_sq, real_inner_self_eq_norm_sq]
  ring

/-- Orthogonal decomposition `v = ⟪θ, v⟫ • θ + (v - ⟪θ, v⟫ • θ)` satisfies Pythagoras
`‖v‖² = ⟪θ, v⟫² + ‖v - ⟪θ, v⟫ • θ‖²` whenever `‖θ‖ = 1`. -/
lemma norm_sq_orth_decomp_3D {θ v : R3} (hθ : ‖θ‖ = 1) :
    let α := ⟪θ, v⟫
    let v_perp := v - α • θ
    ⟪θ, v_perp⟫ = 0 ∧ ‖v‖ ^ 2 = α ^ 2 + ‖v_perp‖ ^ 2 := by
  intro α v_perp
  have hθ_sq : ⟪θ, θ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have horth : ⟪θ, v_perp⟫ = 0 := by
    dsimp only [v_perp, α]
    rw [inner_sub_right, inner_smul_right, hθ_sq, mul_one, sub_self]
  refine ⟨horth, ?_⟩
  have hv_eq : v = v_perp + α • θ := by dsimp only [v_perp]; abel
  conv_lhs => rw [hv_eq]
  rw [norm_add_smul_orth_sq hθ horth α, add_comm]

/-- Dot product `u.ofLp ⬝ᵥ u.ofLp = ‖u‖²` on `R3`. -/
lemma dotProduct_self_eq_norm_sq_3D (u : R3) :
    dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- **Core Orthogonal Young Sub-Eikonal Calibration Quadratic Inequality in `ℝ³`:**
For `‖θ‖ = 1`, `w_⊥ ⊥ θ` (`‖w_⊥‖ ≤ M_w ε`), symmetric `H` (`|uᵀ H v| ≤ ε ‖u‖ ‖v‖`),
`0 ≤ ε ≤ 1 / 4`, and `M_w ε ≤ 1 / 2`, every vector `v : R3` satisfies
`⟪(1 + q / 2) • θ + w_⊥, v⟫² ≤ (1 + (9 + 18 M_w²) ε²) * (vᵀ (1 + H) v)`
where `q = θᵀ H θ`! -/
theorem calibration_orthogonal_quad_bound_3D {θ w_perp : R3} (hθ : ‖θ‖ = 1)
    (horth_w : ⟪θ, w_perp⟫ = 0) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH_symm : H.IsSymm)
    {ε M_w : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hMw_nn : 0 ≤ M_w) (hMw_le : M_w * ε ≤ 1 / 2)
    (hw_norm : ‖w_perp‖ ≤ M_w * ε)
    (hH_op : ∀ u₁ u₂ : R3, |dotProduct u₁.ofLp (H.mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (v : R3) :
    let q := dotProduct θ.ofLp (H.mulVec θ.ofLp)
    (⟪(1 + q / 2) • θ + w_perp, v⟫) ^ 2 ≤
      (1 + (9 + 18 * M_w ^ 2) * ε ^ 2) *
        dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) := by
  intro q
  set α := ⟪θ, v⟫
  set v_perp := v - α • θ
  have hq_abs : |q| ≤ ε := by
    have h1 := hH_op θ θ
    rwa [hθ, mul_one, mul_one] at h1
  obtain ⟨hq_lo, hq_hi⟩ := abs_le.mp hq_abs
  have hwv_eq : ⟪w_perp, v⟫ = ⟪w_perp, v_perp⟫ := by
    have hv_eq : v = α • θ + v_perp := by dsimp only [v_perp]; abel
    have hwθ : ⟪w_perp, θ⟫ = 0 := by rw [real_inner_comm]; exact horth_w
    conv_lhs => rw [hv_eq]
    rw [inner_add_right, real_inner_smul_right, hwθ, mul_zero, zero_add]
  have hlhs_eq : ⟪(1 + q / 2) • θ + w_perp, v⟫ = α * (1 + q / 2) + ⟪w_perp, v_perp⟫ := by
    rw [inner_add_left, real_inner_smul_left, hwv_eq]
    dsimp only [α]; ring
  have hwv_abs : |⟪w_perp, v_perp⟫| ≤ M_w * ε * ‖v_perp‖ :=
    (abs_real_inner_le_norm w_perp v_perp).trans
      (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg v_perp))
  have h1q2_pos : 0 ≤ 1 + q / 2 := by linarith
  have h1q2_le : 1 + q / 2 ≤ 3 / 2 := by linarith
  have hcross1 : 2 * α * (1 + q / 2) * ⟪w_perp, v_perp⟫ ≤
      9 * M_w ^ 2 * ε ^ 2 * α ^ 2 + (1 / 4 : ℝ) * ‖v_perp‖ ^ 2 := by
    have habs_le : 2 * α * (1 + q / 2) * ⟪w_perp, v_perp⟫ ≤
        2 * |α| * (3 / 2) * (M_w * ε * ‖v_perp‖) := by
      calc 2 * α * (1 + q / 2) * ⟪w_perp, v_perp⟫
          ≤ |2 * α * (1 + q / 2) * ⟪w_perp, v_perp⟫| := le_abs_self _
        _ = 2 * |α| * (1 + q / 2) * |⟪w_perp, v_perp⟫| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg h1q2_pos]
        _ ≤ 2 * |α| * (3 / 2) * (M_w * ε * ‖v_perp‖) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1q2_le (by positivity))
              hwv_abs (abs_nonneg _) (by positivity)
    have hy0 : 0 ≤ (3 * (M_w * ε * |α|) - (1 / 2 : ℝ) * ‖v_perp‖) ^ 2 := sq_nonneg _
    have hy1 : (3 * (M_w * ε * |α|) - (1 / 2 : ℝ) * ‖v_perp‖) ^ 2 =
        9 * M_w ^ 2 * ε ^ 2 * |α| ^ 2 - 2 * |α| * (3 / 2) * (M_w * ε * ‖v_perp‖) +
          (1 / 4 : ℝ) * ‖v_perp‖ ^ 2 := by ring
    rw [hy1, sq_abs] at hy0
    linarith [habs_le, hy0]
  have hwv_sq : ⟪w_perp, v_perp⟫ ^ 2 ≤ (1 / 4 : ℝ) * ‖v_perp‖ ^ 2 := by
    have h1 : ⟪w_perp, v_perp⟫ ^ 2 ≤ (M_w * ε * ‖v_perp‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hwv_abs 2
    have h2 : (M_w * ε) ^ 2 ≤ 1 / 4 := by
      have hm_nn : 0 ≤ M_w * ε := mul_nonneg hMw_nn hε_nn
      calc (M_w * ε) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hm_nn hMw_le 2
        _ = 1 / 4 := by norm_num
    calc ⟪w_perp, v_perp⟫ ^ 2 ≤ (M_w * ε) ^ 2 * ‖v_perp‖ ^ 2 := h1.trans_eq (by ring)
      _ ≤ (1 / 4 : ℝ) * ‖v_perp‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hq_sq : q ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
  have hlhs_bound : (⟪(1 + q / 2) • θ + w_perp, v⟫) ^ 2 ≤
      α ^ 2 * (1 + q + ((1 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2) +
        (1 / 2 : ℝ) * ‖v_perp‖ ^ 2 := by
    rw [hlhs_eq]
    have hexp : (α * (1 + q / 2) + ⟪w_perp, v_perp⟫) ^ 2 =
        α ^ 2 * (1 + q + q ^ 2 / 4) + 2 * α * (1 + q / 2) * ⟪w_perp, v_perp⟫ +
          ⟪w_perp, v_perp⟫ ^ 2 := by ring
    rw [hexp]
    have hq4 : α ^ 2 * (q ^ 2 / 4) ≤ α ^ 2 * ((1 / 4 : ℝ) * ε ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg α)
    linarith
  have hrhs_expand : dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) =
      α ^ 2 * (1 + q) + 2 * α * dotProduct θ.ofLp (H.mulVec v_perp.ofLp) +
        (‖v_perp‖ ^ 2 + dotProduct v_perp.ofLp (H.mulVec v_perp.ofLp)) := by
    have hv_lp : v.ofLp = α • θ.ofLp + v_perp.ofLp := by
      have hv_eq : v = α • θ + v_perp := by dsimp only [v_perp]; abel
      exact congrArg WithLp.ofLp hv_eq
    have hsym_H : dotProduct v_perp.ofLp (H.mulVec θ.ofLp) =
        dotProduct θ.ofLp (H.mulVec v_perp.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_symm.eq, dotProduct_comm]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_self_eq_norm_sq_3D v]
    have hnorm_v : ‖v‖ ^ 2 = α ^ 2 + ‖v_perp‖ ^ 2 :=
      (norm_sq_orth_decomp_3D hθ (v := v)).2
    rw [hnorm_v]
    conv_lhs =>
      rhs
      simp only [hv_lp, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym_H]
    dsimp only [q]
    ring
  have hH_cross : -(4 * ε ^ 2 * α ^ 2 + (1 / 4 : ℝ) * ‖v_perp‖ ^ 2) ≤
      2 * α * dotProduct θ.ofLp (H.mulVec v_perp.ofLp) := by
    have hb := hH_op θ v_perp
    rw [hθ, mul_one] at hb
    have habs : |2 * α * dotProduct θ.ofLp (H.mulVec v_perp.ofLp)| ≤
        2 * |α| * (ε * ‖v_perp‖) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have hy0 : 0 ≤ (2 * (ε * |α|) - (1 / 2 : ℝ) * ‖v_perp‖) ^ 2 := sq_nonneg _
    have hy1 : (2 * (ε * |α|) - (1 / 2 : ℝ) * ‖v_perp‖) ^ 2 =
        4 * ε ^ 2 * |α| ^ 2 - 2 * |α| * (ε * ‖v_perp‖) + (1 / 4 : ℝ) * ‖v_perp‖ ^ 2 := by ring
    rw [hy1, sq_abs] at hy0
    have hlo := (abs_le.mp habs).1
    linarith [hlo, hy0]
  have hH_perp : -((1 / 4 : ℝ) * ‖v_perp‖ ^ 2) ≤
      dotProduct v_perp.ofLp (H.mulVec v_perp.ofLp) := by
    have hb := (abs_le.mp (hH_op v_perp v_perp)).1
    have hle : ε * ‖v_perp‖ * ‖v_perp‖ ≤ (1 / 4 : ℝ) * ‖v_perp‖ ^ 2 := by
      have : ε * ‖v_perp‖ * ‖v_perp‖ = ε * ‖v_perp‖ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hε_le (sq_nonneg _)
    linarith
  have hrhs_ge : α ^ 2 * (1 + q - 4 * ε ^ 2) + (1 / 2 : ℝ) * ‖v_perp‖ ^ 2 ≤
      dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) := by
    rw [hrhs_expand]; linarith
  have hε2 : ε ^ 2 ≤ 1 / 16 := by
    calc ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hε_nn hε_le 2
      _ = 1 / 16 := by norm_num
  have h1q4_ge : (1 / 2 : ℝ) ≤ 1 + q - 4 * ε ^ 2 := by linarith
  have hC_nn : 0 ≤ (9 + 18 * M_w ^ 2) * ε ^ 2 := by positivity
  calc (⟪(1 + q / 2) • θ + w_perp, v⟫) ^ 2
      ≤ α ^ 2 * (1 + q + ((1 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2) +
          (1 / 2 : ℝ) * ‖v_perp‖ ^ 2 := hlhs_bound
    _ ≤ (1 + (9 + 18 * M_w ^ 2) * ε ^ 2) *
          (α ^ 2 * (1 + q - 4 * ε ^ 2) + (1 / 2 : ℝ) * ‖v_perp‖ ^ 2) := by
        have hdiff : (1 + (9 + 18 * M_w ^ 2) * ε ^ 2) *
              (α ^ 2 * (1 + q - 4 * ε ^ 2) + (1 / 2 : ℝ) * ‖v_perp‖ ^ 2) -
            (α ^ 2 * (1 + q + ((1 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2) +
              (1 / 2 : ℝ) * ‖v_perp‖ ^ 2) =
            α ^ 2 * ((9 + 18 * M_w ^ 2) * ε ^ 2 * (1 + q - 4 * ε ^ 2) -
              ((17 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2) +
            ((9 + 18 * M_w ^ 2) * ε ^ 2) * ((1 / 2 : ℝ) * ‖v_perp‖ ^ 2) := by ring
        have hα_coeff : 0 ≤ (9 + 18 * M_w ^ 2) * ε ^ 2 * (1 + q - 4 * ε ^ 2) -
            ((17 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2 := by
          have h1 : (9 + 18 * M_w ^ 2) * ε ^ 2 * (1 / 2 : ℝ) ≤
              (9 + 18 * M_w ^ 2) * ε ^ 2 * (1 + q - 4 * ε ^ 2) :=
            mul_le_mul_of_nonneg_left h1q4_ge hC_nn
          have h2 : (9 + 18 * M_w ^ 2) * ε ^ 2 * (1 / 2 : ℝ) -
              ((17 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2 = (1 / 4 : ℝ) * ε ^ 2 := by ring
          linarith [h1, h2, sq_nonneg ε]
        have hpos_diff : 0 ≤ α ^ 2 * ((9 + 18 * M_w ^ 2) * ε ^ 2 * (1 + q - 4 * ε ^ 2) -
              ((17 / 4 : ℝ) + 9 * M_w ^ 2) * ε ^ 2) +
            ((9 + 18 * M_w ^ 2) * ε ^ 2) * ((1 / 2 : ℝ) * ‖v_perp‖ ^ 2) :=
          add_nonneg (mul_nonneg (sq_nonneg α) hα_coeff) (mul_nonneg hC_nn (by positivity))
        linarith [hdiff, hpos_diff]
    _ ≤ (1 + (9 + 18 * M_w ^ 2) * ε ^ 2) *
          dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) :=
        mul_le_mul_of_nonneg_left hrhs_ge (by linarith)

/-- Square-root sub-eikonal speed bound deduced from `calibration_orthogonal_quad_bound_3D`:
`|⟪(1 + q / 2) • θ + w_⊥, v⟫| ≤ (1 + (5 + 9 M_w²) ε²) * riemSpeed (fun _ => 1 + H) y v`. -/
theorem calibration_orthogonal_speed_bound_3D {θ w_perp : R3} (hθ : ‖θ‖ = 1)
    (horth_w : ⟪θ, w_perp⟫ = 0) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH_symm : H.IsSymm)
    {ε M_w : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hMw_nn : 0 ≤ M_w) (hMw_le : M_w * ε ≤ 1 / 2)
    (hw_norm : ‖w_perp‖ ≤ M_w * ε)
    (hH_op : ∀ u₁ u₂ : R3, |dotProduct u₁.ofLp (H.mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (y v : R3) :
    let q := dotProduct θ.ofLp (H.mulVec θ.ofLp)
    |⟪(1 + q / 2) • θ + w_perp, v⟫| ≤
      (1 + (5 + 9 * M_w ^ 2) * ε ^ 2) *
        riemSpeed (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) + H) y v := by
  intro q
  have hquad := calibration_orthogonal_quad_bound_3D hθ horth_w hH_symm hε_nn hε_le
    hMw_nn hMw_le hw_norm hH_op v
  dsimp only at hquad
  have hfac_le : 1 + (9 + 18 * M_w ^ 2) * ε ^ 2 ≤ (1 + (5 + 9 * M_w ^ 2) * ε ^ 2) ^ 2 := by
    have hfd : (1 + (5 + 9 * M_w ^ 2) * ε ^ 2) ^ 2 - (1 + (9 + 18 * M_w ^ 2) * ε ^ 2) =
        ε ^ 2 + ((5 + 9 * M_w ^ 2) * ε ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ ε ^ 2 + ((5 + 9 * M_w ^ 2) * ε ^ 2) ^ 2 := by positivity
    linarith
  have hdot_nn : 0 ≤ dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) := by
    have h1 : 0 < 1 + (9 + 18 * M_w ^ 2) * ε ^ 2 := by positivity
    have h2 : 0 ≤ (1 + (9 + 18 * M_w ^ 2) * ε ^ 2) *
        dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) :=
      (sq_nonneg _).trans hquad
    exact nonneg_of_mul_nonneg_right h2 h1
  have hquad2 : (⟪(1 + q / 2) • θ + w_perp, v⟫) ^ 2 ≤
      (1 + (5 + 9 * M_w ^ 2) * ε ^ 2) ^ 2 *
        dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + H).mulVec v.ofLp) :=
    hquad.trans (mul_le_mul_of_nonneg_right hfac_le hdot_nn)
  have hroot := Real.sqrt_le_sqrt hquad2
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)] at hroot
  exact hroot

/-- **General `C¹` Sub-Eikonal Calibration Lower Bound on True `riemDist` (`sInf` over All `C¹`
Admissible Curves):**
If `u ∈ C¹(ℝ³)` satisfies `|fderiv ℝ u y v| ≤ K * riemSpeed g y v` on `Ω` (`0 ≤ K`), and
`AdmissibleCurve Ω p q` is nonempty, then `u q - u p ≤ K * riemDist Ω g p q`! -/
theorem subEikonal_lower_bound_riemDist_3D {Ω : Set R3} {g : AnisoMatR 3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j))
    {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {K : ℝ} (hK : 0 ≤ K)
    (hsub : ∀ y ∈ Ω, ∀ v : R3, |fderiv ℝ u y v| ≤ K * riemSpeed g y v)
    {p q : R3} (hne : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ) :
    u q - u p ≤ K * riemDist Ω g p q := by
  have hcurve_ge : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
      u q - u p ≤ K * riemCurveLen g γ 0 1 := fun γ ⟨h0, h1, hmem, hγ⟩ => by
    have hderiv : ∀ t : ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t := fun t =>
      ((hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt)
    have hcont_lhs : Continuous (fun t : ℝ => fderiv ℝ u (γ t) (deriv γ t)) := by
      have h1' : Continuous (fun t : ℝ => (fderiv ℝ u (γ t), deriv γ t)) :=
        ((hu.continuous_fderiv one_ne_zero).comp hγ.continuous).prodMk
          (contDiff_one_iff_deriv.mp hγ).2
      exact isBoundedBilinearMap_apply.continuous.comp h1'
    have hcont_spd : Continuous (fun t : ℝ => riemSpeed g (γ t) (deriv γ t)) := by
      unfold riemSpeed
      refine Real.continuous_sqrt.comp ?_
      have heq : (fun t : ℝ =>
          dotProduct (deriv γ t).ofLp ((g (γ t)).mulVec (deriv γ t).ofLp)) =
          fun t => ∑ i : Fin 3, ∑ j : Fin 3,
            deriv γ t i * (g (γ t) i j * deriv γ t j) := by
        funext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
      refine continuous_finsetSum3D Finset.univ fun i _ =>
        continuous_finsetSum3D Finset.univ fun j _ => ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hd_cont).mul
        (((hg_cont i j).comp hγ.continuous).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hd_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hcont_lhs.intervalIntegrable 0 1)
    simp only [Function.comp_apply, h0, h1] at hftc
    rw [← hftc]
    unfold riemCurveLen
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable 0 1)
      ((continuous_const.mul hcont_spd).intervalIntegrable 0 1)
      fun t ht => (le_abs_self _).trans (hsub (γ t) (hmem t ht) (deriv γ t))
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · obtain ⟨γ₀, hγ₀⟩ := hne
    have h0 := hcurve_ge γ₀ hγ₀
    simpa only [zero_mul] using h0
  · rw [mul_comm K, ← div_le_iff₀ hK_pos]
    unfold riemDist
    obtain ⟨γ₀, hγ₀⟩ := hne
    refine le_csInf ⟨riemCurveLen g γ₀ 0 1, ⟨γ₀, hγ₀, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hK_pos, mul_comm]
    exact hcurve_ge γ hγ

/-- Affine straight-line curve `[0, 1] → R3` joining `p` to `q`. -/
noncomputable def straightChordCurve (p q : R3) (t : ℝ) : R3 :=
  (1 - t) • p + t • q

/-- On any convex domain `Ω` containing `p` and `q`, `straightChordCurve p q` is an
`AdmissibleCurve Ω p q`. -/
theorem admissibleCurve_straightChord_of_convex {Ω : Set R3} (hconv : Convex ℝ Ω)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    AdmissibleCurve Ω p q (straightChordCurve p q) := by
  refine ⟨by simp [straightChordCurve], by simp [straightChordCurve], fun t ht => ?_, ?_⟩
  · exact hconv hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · unfold straightChordCurve
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)

/-- Reparametrizing `s ∈ [-T, T]` to `t ∈ [0, 1]` (`s = -T + 2 T t`, `T > 0`) identifies
`riemCurveLen g (straightChordCurve (x - T • θ) (x + T • θ)) 0 1` with
`riemCurveLen g (fun s => x + s • θ) (-T) T`, yielding the upper bound on `riemDist`! -/
theorem riemDist_le_symmChord_len_3D {Ω : Set R3} (hconv : Convex ℝ Ω)
    (g : AnisoMatR 3) {x θ : R3} {T : ℝ} (hT : 0 < T)
    (hp : x - T • θ ∈ Ω) (hq : x + T • θ ∈ Ω) :
    riemDist Ω g (x - T • θ) (x + T • θ) ≤
      riemCurveLen g (fun s => x + s • θ) (-T) T := by
  set p := x - T • θ
  set q := x + T • θ
  have hadm := admissibleCurve_straightChord_of_convex hconv hp hq
  have hle_inf : riemDist Ω g p q ≤ riemCurveLen g (straightChordCurve p q) 0 1 := by
    unfold riemDist
    exact csInf_le ⟨0, by
      rintro _ ⟨γ, -, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _⟩
      ⟨straightChordCurve p q, hadm, rfl⟩
  refine hle_inf.trans_eq ?_
  unfold riemCurveLen
  have hcurve_eq : ∀ t : ℝ, straightChordCurve p q t = x + (2 * T * t + (-T)) • θ := fun t => by
    dsimp only [straightChordCurve, p, q]
    ext i; simp; ring
  have hderiv_l : ∀ t : ℝ, deriv (straightChordCurve p q) t = (2 * T) • θ := fun t => by
    have hfun : straightChordCurve p q = fun u => x + (2 * T * u + (-T)) • θ := funext hcurve_eq
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ => 2 * T * u + (-T)) (2 * T) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * T)).add_const (-T)
    exact ((h1.smul_const θ).const_add x |>.congr_deriv (by simp)).deriv
  have hderiv_r : ∀ s : ℝ, deriv (fun u : ℝ => x + u • θ) s = θ := fun s =>
    (((hasDerivAt_id s).smul_const θ).const_add x |>.congr_deriv (by simp)).deriv
  have hspd_scale : ∀ z : R3, riemSpeed g z ((2 * T) • θ) = (2 * T) * riemSpeed g z θ := fun z => by
    unfold riemSpeed
    have hq_eq : dotProduct ((2 * T) • θ).ofLp ((g z).mulVec ((2 * T) • θ).ofLp) =
        (2 * T) ^ 2 * dotProduct θ.ofLp ((g z).mulVec θ.ofLp) := by
      change dotProduct ((2 * T) • θ.ofLp) ((g z).mulVec ((2 * T) • θ.ofLp)) = _
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hint_lhs : (∫ t in (0 : ℝ)..1,
      riemSpeed g (straightChordCurve p q t) (deriv (straightChordCurve p q) t)) =
      ∫ t in (0 : ℝ)..1, (2 * T) * riemSpeed g (x + ((2 * T) * t + (-T)) • θ) θ := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hderiv_l t, hcurve_eq t, hspd_scale]
  rw [hint_lhs, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun s : ℝ => riemSpeed g (x + s • θ) θ) (hc := (mul_pos two_pos hT).ne')
    (a := (0 : ℝ)) (b := 1) (d := -T)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomp
  have h2T_eq : 2 * T + -T = T := by ring
  rw [h2T_eq] at hcomp
  have hmul_cancel : (2 * T) * ((2 * T)⁻¹ * ∫ s in (-T)..T, riemSpeed g (x + s • θ) θ) =
      ∫ s in (-T)..T, riemSpeed g (x + s • θ) θ := by
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hT).ne', one_mul]
  rw [hcomp, hmul_cancel]
  exact intervalIntegral.integral_congr fun s _ => by rw [hderiv_r s]

/-! ## Section 2: Explicit `C¹` Ray-Primitive Sub-Eikonal Calibration `rayPrimitiveCalib3D` -/

/-- Directional quadratic trace `Q_{θ,h}(z) := θᵀ h(z) θ`. -/
noncomputable def rayDirQuad (θ : R3) (h : AnisoMatR 3) (z : R3) : ℝ :=
  dotProduct θ.ofLp ((h z).mulVec θ.ofLp)

/-- Parametric ray point `P(θ, R_Ω, y, τ) = y - ⟪θ, y⟫ • θ + (-R_Ω + τ * (⟪θ, y⟫ + R_Ω)) • θ`
interpolating from `y_⊥ - R_Ω θ` (`τ = 0`) to `y` (`τ = 1`). -/
noncomputable def rayParamPoint3D (θ : R3) (R_Ω : ℝ) (y : R3) (τ : ℝ) : R3 :=
  y - ⟪θ, y⟫ • θ + (-R_Ω + τ * (⟪θ, y⟫ + R_Ω)) • θ

/-- **Explicit `C¹(ℝ³)` Ray-Primitive Sub-Eikonal Calibration Potential `u_θ`:**
Defined on the fixed parameter domain `τ ∈ Ioc 0 1` so global `C¹` smoothness holds everywhere on
`ℝ³` via `ContDiff.parametric_integral` without variable integration limits! -/
noncomputable def rayPrimitiveCalib3D (θ : R3) (R_Ω : ℝ) (h : AnisoMatR 3) (y : R3) : ℝ :=
  ⟪θ, y⟫ + (1 / 2 : ℝ) * (⟪θ, y⟫ + R_Ω) *
    ∫ τ in Set.Ioc (0 : ℝ) 1, rayDirQuad θ h (rayParamPoint3D θ R_Ω y τ)

lemma contDiff_rayDirQuad {θ : R3} {h : AnisoMatR 3} {n : ℕ∞}
    (hh : ∀ i j : Fin 3, ContDiff ℝ n (fun z => h z i j)) :
    ContDiff ℝ n (rayDirQuad θ h) := by
  have heq : rayDirQuad θ h =
      fun z : R3 => ∑ i : Fin 3, ∑ j : Fin 3, θ i * h z i j * θ j := by
    funext z; simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [heq]
  exact contDiff_finsetSum3D Finset.univ fun i _ =>
    contDiff_finsetSum3D Finset.univ fun j _ =>
      (contDiff_const.mul (hh i j)).mul contDiff_const

lemma contDiff_rayPrimitiveCalib3D (θ : R3) (R_Ω : ℝ) {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j)) :
    ContDiff ℝ (1 : ℕ∞) (rayPrimitiveCalib3D θ R_Ω h) := by
  unfold rayPrimitiveCalib3D
  have hlin : ContDiff ℝ (1 : ℕ∞) (fun y : R3 => ⟪θ, y⟫) :=
    (innerSL ℝ θ).contDiff
  have hF : ContDiff ℝ (1 : ℕ∞)
      (Function.uncurry fun (y : R3) (τ : ℝ) =>
        rayDirQuad θ h (rayParamPoint3D θ R_Ω y τ)) := by
    have hP : ContDiff ℝ (1 : ℕ∞)
        (fun p : R3 × ℝ => rayParamPoint3D θ R_Ω p.1 p.2) := by
      unfold rayParamPoint3D
      have h1 : ContDiff ℝ (1 : ℕ∞) (fun p : R3 × ℝ => ⟪θ, p.1⟫) :=
        (innerSL ℝ θ).contDiff.comp contDiff_fst
      exact (contDiff_fst.sub (h1.smul contDiff_const)).add
        ((contDiff_const.add (contDiff_snd.mul (h1.add contDiff_const))).smul contDiff_const)
    exact (contDiff_rayDirQuad hh).comp hP
  have hvol : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hint : ContDiff ℝ (1 : ℕ∞)
      (fun y : R3 => ∫ τ in Set.Ioc (0 : ℝ) 1, rayDirQuad θ h (rayParamPoint3D θ R_Ω y τ)) :=
    ContDiff.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self hvol hF
  exact hlin.add ((contDiff_const.mul (hlin.add contDiff_const)).mul hint)

/-- Exact variable-limit interval-integral equivalence for `rayPrimitiveCalib3D`:
for every `y : R3`, `rayPrimitiveCalib3D θ R_Ω h y = ⟪θ, y⟫ + (1/2) ∫ s in (-R_Ω)..⟪θ, y⟫,
rayDirQuad θ h (y - ⟪θ, y⟫ • θ + s • θ)`. -/
theorem rayPrimitiveCalib3D_eq_intervalIntegral {θ : R3} (R_Ω : ℝ) (h : AnisoMatR 3) (y : R3) :
    rayPrimitiveCalib3D θ R_Ω h y =
      ⟪θ, y⟫ + (1 / 2 : ℝ) *
        ∫ s in (-R_Ω)..⟪θ, y⟫, rayDirQuad θ h (y - ⟪θ, y⟫ • θ + s • θ) := by
  unfold rayPrimitiveCalib3D
  rw [mul_assoc]
  congr 2
  set L := ⟪θ, y⟫ + R_Ω
  have hIoc : (∫ τ in Set.Ioc (0 : ℝ) 1, rayDirQuad θ h (rayParamPoint3D θ R_Ω y τ)) =
      ∫ τ in (0 : ℝ)..1, rayDirQuad θ h (y - ⟪θ, y⟫ • θ + (L * τ + (-R_Ω)) • θ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    unfold rayParamPoint3D
    dsimp only [L]
    have : -R_Ω + τ * (⟪θ, y⟫ + R_Ω) = (⟪θ, y⟫ + R_Ω) * τ + (-R_Ω) := by ring
    rw [this]
  rw [hIoc]
  by_cases hL0 : L = 0
  · have htop : ⟪θ, y⟫ = -R_Ω := by dsimp only [L] at hL0; linarith
    rw [hL0, zero_mul, htop, intervalIntegral.integral_same]
  · have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun s : ℝ => rayDirQuad θ h (y - ⟪θ, y⟫ • θ + s • θ))
      (hc := hL0) (a := (0 : ℝ)) (b := 1) (d := -R_Ω)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomp
    have htop : L + -R_Ω = ⟪θ, y⟫ := by dsimp only [L]; ring
    rw [htop] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hL0, one_mul]

/-- Exact directional derivative along `θ` (`‖θ‖ = 1`):
`fderiv ℝ (rayPrimitiveCalib3D θ R_Ω h) y θ = 1 + (1 / 2) * rayDirQuad θ h y`! -/
theorem fderiv_rayPrimitiveCalib3D_along {θ : R3} (hθ : ‖θ‖ = 1) (R_Ω : ℝ)
    {h : AnisoMatR 3} (hh : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j)) (y : R3) :
    fderiv ℝ (rayPrimitiveCalib3D θ R_Ω h) y θ = 1 + (1 / 2 : ℝ) * rayDirQuad θ h y := by
  have hu_cd := contDiff_rayPrimitiveCalib3D θ R_Ω hh
  have hline : HasDerivAt (fun t : ℝ => y + t • θ) θ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add y
  have h1d := (hu_cd.differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  set y_perp := y - ⟪θ, y⟫ • θ
  set s₀ := ⟪θ, y⟫
  have hfun_eq : (rayPrimitiveCalib3D θ R_Ω h ∘ fun t : ℝ => y + t • θ) =
      fun t : ℝ => (s₀ + t) + (1 / 2 : ℝ) •
        ∫ s in (-R_Ω)..(s₀ + t), rayDirQuad θ h (y_perp + s • θ) := by
    funext t
    change rayPrimitiveCalib3D θ R_Ω h (y + t • θ) = _
    rw [rayPrimitiveCalib3D_eq_intervalIntegral, smul_eq_mul]
    have hinner : ⟪θ, y + t • θ⟫ = s₀ + t := by
      rw [inner_add_right, real_inner_smul_right, hθ_sq, mul_one]
    have hperp : (y + t • θ) - ⟪θ, y + t • θ⟫ • θ = y_perp := by
      rw [hinner]; dsimp only [y_perp, s₀]
      ext i; simp; ring
    rw [hperp, hinner]
  have hQ_cont : Continuous (fun s : ℝ => rayDirQuad θ h (y_perp + s • θ)) :=
    (contDiff_rayDirQuad hh).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hftc : HasDerivAt
      (fun u : ℝ => ∫ s in (-R_Ω)..u, rayDirQuad θ h (y_perp + s • θ))
      (rayDirQuad θ h (y_perp + (s₀ + 0) • θ)) (s₀ + 0) :=
    intervalIntegral.integral_hasDerivAt_right
      (hQ_cont.intervalIntegrable (μ := volume) (-R_Ω) (s₀ + 0))
      (hQ_cont.stronglyMeasurableAtFilter volume (𝓝 (s₀ + 0)))
      hQ_cont.continuousAt
  have hc_int := hftc.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add s₀)
  have hy_eq : y_perp + (s₀ + 0) • θ = y := by
    dsimp only [y_perp, s₀]; rw [add_zero]; abel
  rw [hy_eq, one_smul] at hc_int
  have hl := ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_add s₀
  have htot_d := hl.add (hc_int.const_smul (1 / 2 : ℝ))
  rw [hfun_eq] at h1d
  have hval := h1d.unique htot_d
  simpa only [ContinuousLinearMap.id_apply, smul_eq_mul] using hval

/-- Transverse gradient bound perpendicular to `θ`:
if `|fderiv ℝ (rayDirQuad θ h) z w| ≤ L_Q * ‖w‖` everywhere on `ℝ³` and `|⟪θ, y⟫| ≤ R_Ω` (`0 ≤ R_Ω`,
`0 ≤ L_Q`), then every `v_⊥ : R3` with `⟪θ, v_⊥⟫ = 0` satisfies
`|fderiv ℝ (rayPrimitiveCalib3D θ R_Ω h) y v_⊥| ≤ R_Ω * L_Q * ‖v_⊥‖`! -/
theorem abs_fderiv_rayPrimitiveCalib3D_perp_le {θ : R3} {R_Ω L_Q : ℝ}
    (_hR_nn : 0 ≤ R_Ω) (_hLQ_nn : 0 ≤ L_Q)
    {h : AnisoMatR 3} (hh : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hQ_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ L_Q * ‖w‖)
    {y v_perp : R3} (hy : |⟪θ, y⟫| ≤ R_Ω) (horth : ⟪θ, v_perp⟫ = 0) :
    |fderiv ℝ (rayPrimitiveCalib3D θ R_Ω h) y v_perp| ≤ R_Ω * L_Q * ‖v_perp‖ := by
  have hu_cd := contDiff_rayPrimitiveCalib3D θ R_Ω hh
  have hline : HasDerivAt (fun t : ℝ => y + t • v_perp) v_perp 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v_perp).const_add y
  have h1d := (hu_cd.differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  let F : ℝ → ℝ → ℝ := fun t τ => rayDirQuad θ h (rayParamPoint3D θ R_Ω y τ + t • v_perp)
  let F' : ℝ → ℝ → ℝ := fun t τ =>
    fderiv ℝ (rayDirQuad θ h) (rayParamPoint3D θ R_Ω y τ + t • v_perp) v_perp
  have hfun_eq : (rayPrimitiveCalib3D θ R_Ω h ∘ fun t : ℝ => y + t • v_perp) =
      fun t : ℝ => ⟪θ, y⟫ + ((1 / 2 : ℝ) * (⟪θ, y⟫ + R_Ω)) •
        ∫ τ in Set.Ioc (0 : ℝ) 1, F t τ := by
    funext t
    change rayPrimitiveCalib3D θ R_Ω h (y + t • v_perp) = _
    unfold rayPrimitiveCalib3D rayParamPoint3D
    rw [smul_eq_mul]
    have hinn : ⟪θ, y + t • v_perp⟫ = ⟪θ, y⟫ := by
      rw [inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
    rw [hinn]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
    dsimp only [F, rayParamPoint3D]
    congr 1; abel
  have hQ_cd := contDiff_rayDirQuad (θ := θ) hh
  have hP_cont : Continuous (fun τ : ℝ => rayParamPoint3D θ R_Ω y τ) := by
    unfold rayParamPoint3D
    exact continuous_const.add
      ((continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (volume.restrict (Set.Ioc 0 1)) :=
    Eventually.of_forall fun t =>
      (hQ_cd.continuous.comp (hP_cont.add continuous_const)).aestronglyMeasurable
  have hF0_cont : Continuous (F 0) := hQ_cd.continuous.comp (hP_cont.add continuous_const)
  have hF0_int : Integrable (F 0) (volume.restrict (Set.Ioc 0 1)) :=
    (hF0_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'0_cont : Continuous (F' 0) := by
    have hc1 : Continuous (fun τ : ℝ =>
        (fderiv ℝ (rayDirQuad θ h) (rayParamPoint3D θ R_Ω y τ + (0 : ℝ) • v_perp), v_perp)) :=
      ((hQ_cd.continuous_fderiv one_ne_zero).comp
        (hP_cont.add continuous_const)).prodMk continuous_const
    exact isBoundedBilinearMap_apply.continuous.comp hc1
  have hbound_int : Integrable (fun _ : ℝ => L_Q * ‖v_perp‖) (volume.restrict (Set.Ioc 0 1)) := by
    have hvol : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact integrableOn_const (hs := hvol.ne)
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => L_Q * ‖v_perp‖)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int
    hF'0_cont.aestronglyMeasurable
    (Eventually.of_forall fun _τ _t _ => by
      rw [Real.norm_eq_abs]; exact hQ_lip _ v_perp)
    hbound_int
    (Eventually.of_forall fun τ t _ => by
      have hl : HasDerivAt (fun u : ℝ => rayParamPoint3D θ R_Ω y τ + u • v_perp) v_perp t := by
        simpa using ((hasDerivAt_id t).smul_const v_perp).const_add (rayParamPoint3D θ R_Ω y τ)
      exact ((hQ_cd.differentiable one_ne_zero
        (rayParamPoint3D θ R_Ω y τ + t • v_perp)).hasFDerivAt.comp_hasDerivAt t hl))).2
  have htot_d := (hdom.const_smul ((1 / 2 : ℝ) * (⟪θ, y⟫ + R_Ω))).const_add ⟪θ, y⟫
  rw [hfun_eq] at h1d
  have hval := h1d.unique htot_d
  rw [smul_eq_mul] at hval
  rw [hval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy
  have hlen_nn : 0 ≤ ⟪θ, y⟫ + R_Ω := by linarith
  have hlen_le : ⟪θ, y⟫ + R_Ω ≤ 2 * R_Ω := by linarith
  rw [abs_of_nonneg hlen_nn]
  have hint_abs : |∫ τ in Set.Ioc (0 : ℝ) 1, F' 0 τ| ≤ L_Q * ‖v_perp‖ := by
    calc |∫ τ in Set.Ioc (0 : ℝ) 1, F' 0 τ|
        ≤ ∫ τ in Set.Ioc (0 : ℝ) 1, |F' 0 τ| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F' 0)
      _ ≤ ∫ _τ in Set.Ioc (0 : ℝ) 1, (L_Q * ‖v_perp‖) :=
          integral_mono_ae
            ((hF'0_cont.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            hbound_int
            (Eventually.of_forall fun _τ => by simpa [F'] using hQ_lip _ v_perp)
      _ = L_Q * ‖v_perp‖ := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioc]
          simp [smul_eq_mul]
  calc (1 / 2 : ℝ) * (⟪θ, y⟫ + R_Ω) * |∫ τ in Set.Ioc (0 : ℝ) 1, F' 0 τ|
      ≤ (1 / 2 : ℝ) * (2 * R_Ω) * (L_Q * ‖v_perp‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlen_le (by norm_num))
          hint_abs (abs_nonneg _) (by positivity)
    _ = R_Ω * L_Q * ‖v_perp‖ := by ring

/-- **Full Sub-Eikonal Calibration Bound for `rayPrimitiveCalib3D` on `closedBall 0 R_Ω`:**
By Riesz duality on `R3`, decomposing `(toDual ℝ R3).symm (fderiv ℝ u y) = (1 + q / 2) • θ + w_⊥`
yields `⟪θ, w_⊥⟫ = 0` and `‖w_⊥‖ ≤ (R_Ω * L_grad) * ε`, so `calibration_orthogonal_speed_bound_3D`
applies at every `y ∈ closedBall 0 R_Ω` and every tangent vector `v ∈ R3`! -/
theorem rayPrimitiveCalib3D_subEikonal_on_ball {θ : R3} (hθ : ‖θ‖ = 1)
    {R_Ω ε L_grad : ℝ} (hR_nn : 0 ≤ R_Ω) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    {h : AnisoMatR 3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hh_symm : ∀ z : R3, (h z).IsSymm)
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ (L_grad * ε) * ‖w‖)
    {y : R3} (hy : y ∈ Metric.closedBall (0 : R3) R_Ω) (v : R3) :
    |fderiv ℝ (rayPrimitiveCalib3D θ R_Ω h) y v| ≤
      (1 + (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2) *
        riemSpeed (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) y v := by
  set u := rayPrimitiveCalib3D θ R_Ω h
  set g_y : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ u y)
  have hriesz : ∀ w : R3, ⟪g_y, w⟫ = fderiv ℝ u y w := fun w =>
    InnerProductSpace.toDual_symm_apply
  set q := rayDirQuad θ h y
  set w_perp : R3 := g_y - (1 + q / 2) • θ
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have horth_w : ⟪θ, w_perp⟫ = 0 := by
    dsimp only [w_perp]
    rw [inner_sub_right, inner_smul_right, hθ_sq, mul_one, real_inner_comm g_y θ, hriesz θ,
      fderiv_rayPrimitiveCalib3D_along hθ R_Ω hh_cd y]
    dsimp only [q]; ring
  have hy_abs : |⟪θ, y⟫| ≤ R_Ω := by
    have hnorm : ‖y‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    calc |⟪θ, y⟫| ≤ ‖θ‖ * ‖y‖ := abs_real_inner_le_norm θ y
      _ = ‖y‖ := by rw [hθ, one_mul]
      _ ≤ R_Ω := hnorm
  have hw_norm : ‖w_perp‖ ≤ (R_Ω * L_grad) * ε := by
    by_cases hw0 : ‖w_perp‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hsq : ‖w_perp‖ ^ 2 = fderiv ℝ u y w_perp := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => lhs; dsimp only [w_perp]
        rw [inner_sub_left, inner_smul_left, horth_w]
        simp only [conj_trivial, mul_zero, sub_zero, hriesz w_perp]
      have habs := abs_fderiv_rayPrimitiveCalib3D_perp_le hR_nn (mul_nonneg hLg_nn hε_nn)
        hh_cd hQ_lip hy_abs horth_w
      have hle : ‖w_perp‖ ^ 2 ≤ (R_Ω * (L_grad * ε)) * ‖w_perp‖ :=
        (le_abs_self _).trans (by rwa [← hsq] at habs)
      have hmul : ‖w_perp‖ * ‖w_perp‖ ≤ ((R_Ω * L_grad) * ε) * ‖w_perp‖ := by
        simpa only [sq, mul_assoc] using hle
      exact le_of_mul_le_mul_right hmul hw_pos
  have hdecomp : g_y = (1 + q / 2) • θ + w_perp := by dsimp only [w_perp]; abel
  rw [← hriesz v, hdecomp]
  have hspd := calibration_orthogonal_speed_bound_3D hθ horth_w (hh_symm y)
    hε_nn hε_le (mul_nonneg hR_nn hLg_nn) hMw_le hw_norm (hh_op y) y v
  simpa only [riemSpeed, q, rayDirQuad] using hspd

/-- **Exact Evaluation of `rayPrimitiveCalib3D` Across a Symmetric Chord `(x - T • θ, x + T • θ)`:**
When `‖θ‖ = 1`, `⟪θ, x⟫ = 0`, `0 ≤ T`, `‖x‖ + R_0 ≤ T`, and `h` vanishes outside
`closedBall 0 R_0`, the calibration difference equals `2 T + (1 / 2) ∫_{ℝ} θᵀ h(x + s θ) θ ds`! -/
theorem rayPrimitiveCalib3D_symmChord_diff_eq {θ x : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0)
    {R_0 T R_Ω : ℝ} (_hT_nn : 0 ≤ T) (hTR : ‖x‖ + R_0 ≤ T)
    {h : AnisoMatR 3} (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → h z = 0) :
    rayPrimitiveCalib3D θ R_Ω h (x + T • θ) - rayPrimitiveCalib3D θ R_Ω h (x - T • θ) =
      2 * T + (1 / 2 : ℝ) * ∫ s : ℝ, rayDirQuad θ h (x + s • θ) := by
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hinn_p : ⟪θ, x + T • θ⟫ = T := by
    rw [inner_add_right, inner_smul_right, hx_orth, hθ_sq, mul_one, zero_add]
  have hinn_m : ⟪θ, x - T • θ⟫ = -T := by
    rw [inner_sub_right, inner_smul_right, hx_orth, hθ_sq, mul_one, zero_sub]
  have hperp_p : (x + T • θ) - ⟪θ, x + T • θ⟫ • θ = x := by
    rw [hinn_p]; abel
  have hperp_m : (x - T • θ) - ⟪θ, x - T • θ⟫ • θ = x := by
    rw [hinn_m]; ext i; simp
  rw [rayPrimitiveCalib3D_eq_intervalIntegral R_Ω h (x + T • θ),
    rayPrimitiveCalib3D_eq_intervalIntegral R_Ω h (x - T • θ),
    hperp_p, hperp_m, hinn_p, hinn_m]
  have hQ_cont : Continuous (fun s : ℝ => rayDirQuad θ h (x + s • θ)) := by
    have heq : (fun s : ℝ => rayDirQuad θ h (x + s • θ)) =
        fun s : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, θ i * h (x + s • θ) i j * θ j := by
      funext s; simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        (continuous_const.mul ((hh_cont i j).comp
          (continuous_const.add (continuous_id.smul continuous_const)))).mul continuous_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hQ_cont.intervalIntegrable (μ := volume) (-R_Ω) (-T))
    (hQ_cont.intervalIntegrable (μ := volume) (-T) T)
  have hdiff_int : (∫ s in (-R_Ω)..T, rayDirQuad θ h (x + s • θ)) -
      (∫ s in (-R_Ω)..(-T), rayDirQuad θ h (x + s • θ)) =
      ∫ s in (-T)..T, rayDirQuad θ h (x + s • θ) := by linarith [hsplit]
  have hfull_eq : (∫ s : ℝ, rayDirQuad θ h (x + s • θ)) =
      ∫ s in (-T)..T, rayDirQuad θ h (x + s • θ) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with hlt | hgt'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnorm : R_0 < ‖x + s • θ‖ := by
      have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by
        simpa using norm_add_le (x + s • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
      linarith
    simp [rayDirQuad, hsupp _ hnorm]
  rw [hfull_eq]
  linarith [hdiff_int]

/-! ## Section 3: True `riemDist` (`sInf` over All `C¹` Curves) Two-Metric Quadratic
    Linearization -/

/-- **True `riemDist` (`sInf` over All `C¹` Admissible Curves) Near-Flat Quadratic Taylor
Linearization (`g = I₃ + h`):**
On `Ω = closedBall 0 R_Ω`, for any `C¹` symmetric perturbation `h` supported in `closedBall 0 R_0`
with `|uᵀ h(z) v| ≤ ε ‖u‖ ‖v‖`, `|∇(θᵀ h θ)(z) · w| ≤ L_grad ε ‖w‖`, `0 ≤ ε ≤ 1 / 4`, and
`(R_Ω L_grad) ε ≤ 1 / 2`, every symmetric chord `p = x - T • θ, q = x + T • θ ∈ Ω` (`0 < T ≤ R_Ω`,
`‖x‖ + R_0 ≤ T`, `⟪θ, x⟫ = 0`, `‖θ‖ = 1`) satisfies:
`|riemDist Ω (1 + h) p q - 2 T - (1 / 2) ∫_{ℝ} θᵀ h(x + s θ) θ ds|
  ≤ 3 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2`! -/
theorem riemDist_near_flat_quadratic_linearization_3D
    {R_0 R_Ω T ε L_grad : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {h : AnisoMatR 3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hh_symm : ∀ z : R3, (h z).IsSymm)
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ (L_grad * ε) * ‖w‖) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let C_cal := 5 + 9 * (R_Ω * L_grad) ^ 2
    |riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) (x - T • θ) (x + T • θ) -
      2 * T - (1 / 2 : ℝ) * ∫ s : ℝ, rayDirQuad θ h (x + s • θ)| ≤
      3 * R_Ω * C_cal * ε ^ 2 := by
  intro Ω C_cal
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hC_ge5 : (5 : ℝ) ≤ C_cal := by
    dsimp only [C_cal]
    have hnn : 0 ≤ 9 * (R_Ω * L_grad) ^ 2 := by positivity
    linarith
  set p := x - T • θ
  set q := x + T • θ
  set g : AnisoMatR 3 := fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z
  set D := riemDist Ω g p q
  set I_ray := ∫ s : ℝ, rayDirQuad θ h (x + s • θ)
  have hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j) :=
    fun i j => (hh_cd i j).continuous
  -- 1. Upper bound: `D ≤ L_g(straightChord) ≤ 2 T + (1/2) I_ray + (T / 2) ε²`
  have hconv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hD_le_len : D ≤ riemCurveLen g (fun s => x + s • θ) (-T) T :=
    riemDist_le_symmChord_len_3D hconv g hT_pos hp_mem hq_mem
  have hlin_len := nonlinear_chord_len_linearization_3D hh_cont hθ hT_pos.le
    (hε_le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    (fun s _ => by
      have hb := hh_op (x + s • θ) θ θ
      rwa [hθ, mul_one, mul_one] at hb)
  have hfull_eq : I_ray = ∫ s in (-T)..T, dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp) := by
    dsimp only [I_ray, rayDirQuad]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with hlt | hgt'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnorm : R_0 < ‖x + s • θ‖ := by
      have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by
        simpa using norm_add_le (x + s • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
      linarith
    simp [hsupp _ hnorm]
  rw [← hfull_eq] at hlin_len
  have hup1 : D - 2 * T - (1 / 2 : ℝ) * I_ray ≤ (T / 2) * ε ^ 2 := by
    have h1 := (abs_le.mp hlin_len).2
    linarith [hD_le_len, h1]
  have hup : D - 2 * T - (1 / 2 : ℝ) * I_ray ≤ 3 * R_Ω * C_cal * ε ^ 2 := by
    have hT_bound : T / 2 ≤ 3 * R_Ω * C_cal := by nlinarith [hT_le, hR_pos, hC_ge5]
    exact hup1.trans (mul_le_mul_of_nonneg_right hT_bound (sq_nonneg ε))
  -- 2. Lower bound: `(1 + C_cal ε²) D ≥ u_θ(q) - u_θ(p) = 2 T + (1/2) I_ray`
  have hg_cont : ∀ i j : Fin 3, Continuous (fun y => g y i j) := fun i j =>
    continuous_const.add (hh_cont i j)
  have hadm : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ :=
    ⟨straightChordCurve p q, admissibleCurve_straightChord_of_convex hconv hp_mem hq_mem⟩
  have hK_nn : 0 ≤ 1 + C_cal * ε ^ 2 := by positivity
  have hsub_cal := subEikonal_lower_bound_riemDist_3D hg_cont
    (contDiff_rayPrimitiveCalib3D θ R_Ω hh_cd) hK_nn
    (fun y hy v => rayPrimitiveCalib3D_subEikonal_on_ball hθ hR_pos.le hε_nn hε_le
      hLg_nn hMw_le hh_cd hh_symm hh_op hQ_lip hy v)
    hadm
  rw [rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth hT_pos.le hTR hh_cont hsupp] at hsub_cal
  change 2 * T + (1 / 2 : ℝ) * I_ray ≤ (1 + C_cal * ε ^ 2) * D at hsub_cal
  have hI_abs : |(1 / 2 : ℝ) * I_ray| ≤ T * ε := by
    rw [hfull_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hint_le : |∫ s in (-T)..T, dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)| ≤
        2 * T * ε := by
      have huc : Continuous (fun s : ℝ => dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)) := by
        have heq : (fun s : ℝ => dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)) =
            fun s : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, θ i * h (x + s • θ) i j * θ j := by
          funext s; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [heq]
        exact continuous_finsetSum3D Finset.univ fun i _ =>
          continuous_finsetSum3D Finset.univ fun j _ =>
            (continuous_const.mul ((hh_cont i j).comp
              (continuous_const.add (continuous_id.smul continuous_const)))).mul continuous_const
      calc |∫ s in (-T)..T, dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)|
          ≤ ∫ s in (-T)..T, |dotProduct θ.ofLp ((h (x + s • θ)).mulVec θ.ofLp)| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _s in (-T)..T, ε :=
            intervalIntegral.integral_mono_on (by linarith)
              (huc.abs.intervalIntegrable (-T) T) (continuous_const.intervalIntegrable (-T) T)
              (fun s _ => by
                have hb := hh_op (x + s • θ) θ θ
                rwa [hθ, mul_one, mul_one] at hb)
        _ = 2 * T * ε := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hD_upper_3R : D ≤ 3 * R_Ω := by
    have hI_hi := (abs_le.mp hI_abs).2
    have hε2_le : ε ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [hup1, hI_hi, hT_le, hR_pos, hε_le, hε2_le]
  have hlo : -(3 * R_Ω * C_cal * ε ^ 2) ≤ D - 2 * T - (1 / 2 : ℝ) * I_ray := by
    have h1 : 2 * T + (1 / 2 : ℝ) * I_ray - D ≤ (C_cal * ε ^ 2) * D := by linarith [hsub_cal]
    have h2 : (C_cal * ε ^ 2) * D ≤ (C_cal * ε ^ 2) * (3 * R_Ω) :=
      mul_le_mul_of_nonneg_left hD_upper_3R (by positivity)
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Embeds a real matrix-valued 2-tensor field `AnisoMatR 3` into `SymTensor2 3` (`ℂ`-valued). -/
noncomputable def realAnisoToSymTensor2 (f : AnisoMatR 3) : SymTensor2 3 :=
  fun z i j => ((f z i j : ℝ) : ℂ)

lemma rayTransform2_realAniso_eq (f : AnisoMatR 3) (x θ : R3) :
    rayTransform2 (realAnisoToSymTensor2 f) x θ =
      ((∫ s : ℝ, rayDirQuad θ f (x + s • θ) : ℝ) : ℂ) := by
  unfold rayTransform2 realAnisoToSymTensor2 rayDirQuad
  have hint_eq : (fun t : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      ((f (x + t • θ) i j : ℝ) : ℂ) * (θ i : ℂ) * (θ j : ℂ)) =
      fun t : ℝ => ((dotProduct θ.ofLp ((f (x + t • θ)).mulVec θ.ofLp) : ℝ) : ℂ) := by
    funext t
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hint_eq]
  exact integral_ofReal

/-- **Two-Metric True `riemDist` → Sharafutdinov `rayTransform2` Near-Flat Bridge:**
For ANY two near-flat `C¹` symmetric perturbations `h₁, h₂` supported in `closedBall 0 R_0 ⊂
closedBall 0 R_Ω`, travel-time discrepancy `|d_{1+h₁}(p, q) - d_{1+h₂}(p, q)| ≤ δ` along the
symmetric chord `(p, q) = (x - T • θ, x + T • θ)` implies:
`‖rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ‖
  ≤ 2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2`! -/
theorem riemDist_two_metric_rayTransform2_bridge_3D
    {R_0 R_Ω T ε L_grad δ : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hdist : |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) (x - T • θ) (x + T • θ) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) (x - T • θ) (x + T • θ)| ≤ δ) :
    ‖rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ‖ ≤
      2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2 := by
  have hlin1 := riemDist_near_flat_quadratic_linearization_3D hT_pos hT_le hε_nn hε_le
    hLg_nn hMw_le hθ hx_orth hTR hp_mem hq_mem hh₁_cd hh₁_symm hsupp₁ hh₁_op hQ₁_lip
  have hlin2 := riemDist_near_flat_quadratic_linearization_3D hT_pos hT_le hε_nn hε_le
    hLg_nn hMw_le hθ hx_orth hTR hp_mem hq_mem hh₂_cd hh₂_symm hsupp₂ hh₂_op hQ₂_lip
  dsimp only at hlin1 hlin2
  have hint_fn : ∀ (f : AnisoMatR 3),
      (∀ i j : Fin 3, Continuous (fun z => f z i j)) →
      (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable (fun s : ℝ => rayDirQuad θ f (x + s • θ)) volume := fun f hf_c hf_s => by
    have huc : Continuous (fun s : ℝ => rayDirQuad θ f (x + s • θ)) := by
      have heq : (fun s : ℝ => rayDirQuad θ f (x + s • θ)) =
          fun s : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, θ i * f (x + s • θ) i j * θ j := by
        funext s; simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun i _ =>
        continuous_finsetSum3D Finset.univ fun j _ =>
          (continuous_const.mul ((hf_c i j).comp
            (continuous_const.add (continuous_id.smul continuous_const)))).mul continuous_const
    have hind : (fun s : ℝ => rayDirQuad θ f (x + s • θ)) =
        (Set.Icc (-T) T).indicator (fun s : ℝ => rayDirQuad θ f (x + s • θ)) := by
      funext s
      by_cases hs : s ∈ Set.Icc (-T) T
      · simp [hs]
      · rw [Set.indicator_of_notMem hs]
        have hgt : T < |s| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs
          rcases hs with hlt | hgt'
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hnorm : R_0 < ‖x + s • θ‖ := by
          have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by
            simpa using norm_add_le (x + s • θ) (-x)
          rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
          linarith
        simp [rayDirQuad, hf_s _ hnorm]
    rw [hind]
    exact (huc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  have hi1 := hint_fn h₁ (fun i j => (hh₁_cd i j).continuous) hsupp₁
  have hi2 := hint_fn h₂ (fun i j => (hh₂_cd i j).continuous) hsupp₂
  have hsub_int : (∫ s : ℝ, rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ)) =
      (∫ s : ℝ, rayDirQuad θ h₁ (x + s • θ)) - (∫ s : ℝ, rayDirQuad θ h₂ (x + s • θ)) := by
    have hpt : (fun s : ℝ => rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ)) =
        fun s : ℝ => rayDirQuad θ h₁ (x + s • θ) - rayDirQuad θ h₂ (x + s • θ) := by
      funext s
      simp [rayDirQuad, Matrix.sub_mulVec, dotProduct_sub]
    rw [hpt, integral_sub hi1 hi2]
  rw [rayTransform2_realAniso_eq, Complex.norm_real, Real.norm_eq_abs, hsub_int]
  set D₁ := riemDist (Metric.closedBall (0 : R3) R_Ω)
    (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) (x - T • θ) (x + T • θ)
  set D₂ := riemDist (Metric.closedBall (0 : R3) R_Ω)
    (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) (x - T • θ) (x + T • θ)
  set I₁ := ∫ s : ℝ, rayDirQuad θ h₁ (x + s • θ)
  set I₂ := ∫ s : ℝ, rayDirQuad θ h₂ (x + s • θ)
  set E_cal := 3 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2
  obtain ⟨hl1, hu1⟩ := abs_le.mp hlin1
  obtain ⟨hl2, hu2⟩ := abs_le.mp hlin2
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 4: Disjoint Antipodal Source/Receiver Boundary Caps `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`)
    & Direction-Cap Illumination -/

/-- Spherical boundary patch `Γ(R_Ω, u₀, η_cap) := {p ∈ ∂B(0, R_Ω) | ‖p - R_Ω u₀‖ < η_cap}`. -/
def bdryCap3D (R_Ω : ℝ) (u₀ : R3) (η_cap : ℝ) : Set R3 :=
  {p : R3 | ‖p‖ = R_Ω ∧ ‖p - R_Ω • u₀‖ < η_cap}

/-- Antipodal boundary caps `Γ_- = bdryCap3D R_Ω (-θ₀) η_cap` and `Γ_+ = bdryCap3D R_Ω θ₀ η_cap`
are **strictly disjoint** (`Γ_- ∩ Γ_+ = ∅`) whenever `0 < R_Ω`, `‖θ₀‖ = 1`, and `η_cap ≤ R_Ω`! -/
theorem bdryCap3D_disjoint_antipodal {R_Ω η_cap : ℝ} (hR : 0 < R_Ω) (hη_le : η_cap ≤ R_Ω)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1) :
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) := by
  rw [Set.disjoint_left]
  intro p hp_neg hp_pos
  have h1 : ‖p - R_Ω • (-θ₀)‖ < η_cap := hp_neg.2
  have h2 : ‖p - R_Ω • θ₀‖ < η_cap := hp_pos.2
  have h2R : ‖(2 * R_Ω) • θ₀‖ = 2 * R_Ω := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hθ₀, mul_one]
  have hsplit : (2 * R_Ω) • θ₀ = (p - R_Ω • (-θ₀)) - (p - R_Ω • θ₀) := by
    ext i; simp; ring
  have htri : ‖(2 * R_Ω) • θ₀‖ ≤ ‖p - R_Ω • (-θ₀)‖ + ‖p - R_Ω • θ₀‖ := by
    rw [hsplit]; exact norm_sub_le _ _
  linarith

/-- **Chord-Endpoint Illumination into Disjoint Boundary Caps `Γ_- × Γ_+`:**
Whenever `0 < R_0 < R_Ω`, `‖θ₀‖ = 1`, `‖θ‖ = 1`, `⟪θ, x⟫ = 0`, `‖x‖ ≤ R_0`, `‖θ - θ₀‖ < η_dir`,
and `2 * R_0 + R_Ω * η_dir ≤ η_cap`, setting `T := √(R_Ω² - ‖x‖²)` places
`x - T • θ ∈ bdryCap3D R_Ω (-θ₀) η_cap` AND `x + T • θ ∈ bdryCap3D R_Ω θ₀ η_cap`! -/
theorem chordEndpoints_mem_disjoint_bdryCaps_3D
    {R_0 R_Ω η_dir η_cap : ℝ} (hR0_pos : 0 < R_0) (hR0_lt : R_0 < R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap)
    {θ₀ θ x : R3} (_hθ₀ : ‖θ₀‖ = 1) (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0)
    (hx_le : ‖x‖ ≤ R_0) (hdir : ‖θ - θ₀‖ < η_dir) :
    let T := Real.sqrt (R_Ω ^ 2 - ‖x‖ ^ 2)
    0 < T ∧ T ≤ R_Ω ∧ ‖x‖ + R_0 ≤ R_Ω + R_0 ∧
    (x - T • θ) ∈ bdryCap3D R_Ω (-θ₀) η_cap ∧
    (x + T • θ) ∈ bdryCap3D R_Ω θ₀ η_cap := by
  intro T
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
  have hx_sq_le : ‖x‖ ^ 2 ≤ R_0 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
  have hR0_sq_lt : R_0 ^ 2 < R_Ω ^ 2 := by nlinarith
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by linarith)
  have hT_sq : T ^ 2 = R_Ω ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hT_le : T ≤ R_Ω := by
    nlinarith [hT_pos, hR_pos, hT_sq, sq_nonneg ‖x‖]
  have hT_ge : R_Ω - R_0 ≤ T := by
    have h1 : (R_Ω - R_0) ^ 2 ≤ T ^ 2 := by
      rw [hT_sq]
      nlinarith [hR0_pos, hR0_lt, hx_sq_le]
    nlinarith [hT_pos, hR0_lt, h1]
  have hnorm_p : ‖x + T • θ‖ = R_Ω := by
    have hsq : ‖x + T • θ‖ ^ 2 = R_Ω ^ 2 := by
      rw [norm_add_smul_orth_sq hθ hx_orth T]
      linarith [hT_sq]
    nlinarith [norm_nonneg (x + T • θ), hR_pos, hsq]
  have hnorm_m : ‖x - T • θ‖ = R_Ω := by
    have hsq : ‖x - T • θ‖ ^ 2 = R_Ω ^ 2 := by
      have hsub : x - T • θ = x + (-T) • θ := by rw [sub_eq_add_neg, neg_smul]
      rw [hsub, norm_add_smul_orth_sq hθ hx_orth (-T)]
      linarith [hT_sq]
    nlinarith [norm_nonneg (x - T • θ), hR_pos, hsq]
  have hcap_p : ‖(x + T • θ) - R_Ω • θ₀‖ < η_cap := by
    have hrew : (x + T • θ) - R_Ω • θ₀ = x + (T - R_Ω) • θ + R_Ω • (θ - θ₀) := by
      ext i; simp; ring
    rw [hrew]
    calc ‖x + (T - R_Ω) • θ + R_Ω • (θ - θ₀)‖
        ≤ ‖x + (T - R_Ω) • θ‖ + ‖R_Ω • (θ - θ₀)‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖(T - R_Ω) • θ‖ + ‖R_Ω • (θ - θ₀)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖x‖ + (R_Ω - T) + R_Ω * ‖θ - θ₀‖ := by
          rw [norm_smul, norm_smul, hθ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonpos (by linarith), abs_of_pos hR_pos]
          ring
      _ < R_0 + R_0 + R_Ω * η_dir := by
          have hmul : R_Ω * ‖θ - θ₀‖ < R_Ω * η_dir := mul_lt_mul_of_pos_left hdir hR_pos
          linarith
      _ ≤ η_cap := by linarith [hcap_ap]
  have hcap_m : ‖(x - T • θ) - R_Ω • (-θ₀)‖ < η_cap := by
    have hrew : (x - T • θ) - R_Ω • (-θ₀) = x + (R_Ω - T) • θ - R_Ω • (θ - θ₀) := by
      ext i; simp; ring
    rw [hrew]
    calc ‖x + (R_Ω - T) • θ - R_Ω • (θ - θ₀)‖
        ≤ ‖x + (R_Ω - T) • θ‖ + ‖R_Ω • (θ - θ₀)‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖(R_Ω - T) • θ‖ + ‖R_Ω • (θ - θ₀)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖x‖ + (R_Ω - T) + R_Ω * ‖θ - θ₀‖ := by
          rw [norm_smul, norm_smul, hθ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_pos hR_pos]
      _ < R_0 + R_0 + R_Ω * η_dir := by
          have hmul : R_Ω * ‖θ - θ₀‖ < R_Ω * η_dir := mul_lt_mul_of_pos_left hdir hR_pos
          linarith
      _ ≤ η_cap := by linarith [hcap_ap]
  exact ⟨hT_pos, hT_le, by linarith, ⟨hnorm_m, hcap_m⟩, ⟨hnorm_p, hcap_p⟩⟩

/-- **Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) Travel-Time → Direction-Cap `rayTransform2`
Reduction:**
Suppose `2 * R_0 ≤ R_Ω` (so `√(R_Ω² - R_0²) ≥ 2 * R_0` — every chord intersecting `B(0, R_0)` spans
all of `supp hₖ ⊂ B(0, R_0)`!) and `2 * R_0 + R_Ω * η_dir ≤ η_cap ≤ R_Ω`. Then:
1. `Γ_- := bdryCap3D R_Ω (-θ₀) η_cap` and `Γ_+ := bdryCap3D R_Ω θ₀ η_cap` are **disjoint**;
2. Travel-time discrepancy `|riemDist Ω g₁ p q - riemDist Ω g₂ p q| ≤ δ` for `(p, q) ∈ Γ_- × Γ_+`
   implies `‖rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ‖ ≤
   2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2` for **EVERY** direction `θ ∈ S²` in
   the open cap `‖θ - θ₀‖ < η_dir` and **EVERY** transverse offset `x ∈ R3` (`⟪θ, x⟫ = 0`)! -/
theorem disjoint_patch_riemDist_to_rayTransform2_cap_3D
    {R_0 R_Ω η_dir η_cap ε L_grad δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (_hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ) :
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ‖ ≤
        2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2 := by
  have hR0_lt : R_0 < R_Ω := by linarith
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
  refine ⟨bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀, fun θ x hθ hdir hx_orth => ?_⟩
  by_cases hx_le : ‖x‖ ≤ R_0
  · obtain ⟨hT_pos, hT_le, -, hp_cap, hq_cap⟩ :=
      chordEndpoints_mem_disjoint_bdryCaps_3D hR0_pos hR0_lt hcap_ap hθ₀ hθ hx_orth hx_le hdir
    set T := Real.sqrt (R_Ω ^ 2 - ‖x‖ ^ 2)
    have hTR : ‖x‖ + R_0 ≤ T := by
      have hT_sq : T ^ 2 = R_Ω ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt (by
        have : ‖x‖ ^ 2 ≤ R_0 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        nlinarith)
      have h2R0_sq : (2 * R_0) ^ 2 ≤ T ^ 2 := by
        rw [hT_sq]
        have : ‖x‖ ^ 2 ≤ R_0 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        nlinarith [hR0_pos, hR0_core]
      have h2R0_le : 2 * R_0 ≤ T := by nlinarith [hT_pos, hR0_pos, h2R0_sq]
      linarith
    have hp_ball : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
      simp [Metric.mem_closedBall, dist_zero_right, hp_cap.1]
    have hq_ball : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
      simp [Metric.mem_closedBall, dist_zero_right, hq_cap.1]
    exact riemDist_two_metric_rayTransform2_bridge_3D hT_pos hT_le hε_nn hε_le
      hLg_nn hMw_le hθ hx_orth hTR hp_ball hq_ball hh₁_cd hh₂_cd hh₁_symm hh₂_symm
      hsupp₁ hsupp₂ hh₁_op hh₂_op (hQ₁_lip θ · · hθ) (hQ₂_lip θ · · hθ)
      (hpatch_data _ hp_cap _ hq_cap)
  · replace hx_le := not_le.mp hx_le
    have hzero : rayTransform2 (realAnisoToSymTensor2 (fun z => h₁ z - h₂ z)) x θ = 0 := by
      rw [rayTransform2_realAniso_eq]
      have hint0 : (∫ s : ℝ, rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ)) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
        change rayDirQuad θ (fun z => h₁ z - h₂ z) (x + s • θ) = 0
        have hnsq : ‖x‖ ^ 2 ≤ ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx_orth s]
          linarith [sq_nonneg s]
        have hnorm_ge : ‖x‖ ≤ ‖x + s • θ‖ := by
          nlinarith [norm_nonneg x, norm_nonneg (x + s • θ), hnsq]
        have hgt : R_0 < ‖x + s • θ‖ := hx_le.trans_le hnorm_ge
        simp [rayDirQuad, hsupp₁ _ hgt, hsupp₂ _ hgt]
      rw [hint0, Complex.ofReal_zero]
    rw [hzero, norm_zero]
    positivity

end MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
