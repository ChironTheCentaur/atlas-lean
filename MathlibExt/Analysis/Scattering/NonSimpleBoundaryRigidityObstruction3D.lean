/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D

/-!
# Non-Simple 3D Boundary Rigidity Trapping-Shell Obstruction & Sharpness of Near-Flat Simplicity

Rung 6 Capstone of `BDRY-RIGIDITY-3D-PARTIAL`: proves on the **exact same** nonlinear variational
`riemDist` (`sInf` over all `C¹` `AdmissibleCurve`s) and `conformalAniso3D` definitions as Rungs
1–5 that the near-flat / non-trapping hypothesis (`|c_m(z)| ≤ ε`) in
`conformal_disjoint_patch_boundary_rigidity_log_stability_3D` and
`ungauged_disjoint_patch_saintVenant_log_stability_3D` is **strictly necessary**!

Specifically, when the near-flat smallness hypothesis is violated by a smooth high-slowness
spherical barrier shell `{R_0 / 4 ≤ ‖z‖ ≤ R_0 / 2}`, **even full-boundary travel-time data**
`riemDist (closedBall 0 R_Ω) g p q` for **all** `(p, q) ∈ sphere 0 R_Ω × sphere 0 R_Ω` fails to
determine a `C^∞_c(B(0, R_0))` conformal Riemannian metric `g(z) = (1 + c(z)) I₃`:

1. **Explicit `C^∞` 3D Orthogonal-Bend Exterior Bypass Curve (`Section 1`):**
   - `exists_unit_orth_two_3D`: in dimension `d = 3`, for any `p, q ∈ ℝ³` there exists a unit
     vector `e_⊥` (`‖e_⊥‖ = 1`) orthogonal to **both** `p` and `q` (`⟪p, e_⊥⟫ = 0`, `⟪q, e_⊥⟫ = 0`).
   - `exteriorBypassCurve3D p q R_Ω e_⊥`:
     `γ(t) = (1 + 4 t² (1 - t)²)^{-1/2} • ((1 - t) • p + t • q + (2 t (1 - t) R_Ω) • e_⊥)`.
   - `admissible_and_exterior_bypassCurve3D`: for any `p, q ∈ sphere 0 R_Ω` with `3 * R_0 ≤ R_Ω`,
     `γ` is an `AdmissibleCurve (closedBall 0 R_Ω) p q` satisfying `R_0 < ‖γ(t)‖ ≤ R_Ω` for all
     `t ∈ [0, 1]` (via `(1 - 2t)² + 4 t² (1 - t)² = ((1 - 2t)² + 1)² / 4 ≥ 1 / 4`, `1 / 5 > 1 / 9`)
     with explicit Euclidean length `riemCurveLen 1 γ 0 1 ≤ 10 * R_Ω`!
2. **Zero-Stopping-Time Radial Shell Sub-Eikonal Barrier Calibration (`Section 2`):**
   - `radialShellCalib3D R_0`: `C^∞` radial transition vanishing on `‖y‖ ≤ R_0 / 4`, equal to `1`
     on `‖y‖ ≥ R_0 / 2`, with derivative supported in `{R_0 / 4 ≤ ‖y‖ ≤ R_0 / 2}` and bounded by
     `C_rad`.
   - `curve_entering_core_length_lower_bound_3D`: any `C¹` curve `η` starting at `‖η 0‖ ≥ R_0 / 2`
     that enters `‖η t_*‖ < R_0 / 4` across a conformal barrier `1 + c(y) ≥ 1 + M` on
     `{R_0 / 4 ≤ ‖y‖ ≤ R_0 / 2}` satisfies `riemCurveLen ((1 + c) • 1) η 0 1 ≥ √(1 + M) / C_rad`!
3. **Full-Boundary (`∂Ω × ∂Ω`) & Disjoint-Patch (`Γ_- × Γ_+`) Non-Simple Boundary Rigidity
   Counterexample (`Section 3`):**
   - `nonsimple_conformal_full_boundary_rigidity_counterexample_3D`: constructs two distinct
     uniformly positive-definite `C^∞` conformal metrics `g₁ = (1 + c₁) • 1`, `g₂ = (1 + c₂) • 1`
     with `supp c_m ⊂ closedBall 0 R_0`, `0 ≤ c_m(z)` everywhere, `c₁ 0 ≠ c₂ 0`,
     `saintVenantSol3D (conformalAniso3D c₁) 0 ≠ saintVenantSol3D (conformalAniso3D c₂) 0`, and
     `0 < ∫ z : R3, (c₁ z - c₂ z)²`, yet
     **`riemDist (closedBall 0 R_Ω) g₁ p q = riemDist (closedBall 0 R_Ω) g₂ p q` for ALL
     `p ∈ sphere 0 R_Ω` and ALL `q ∈ sphere 0 R_Ω`**!
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real Matrix

open scoped Topology BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D

namespace MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D

/-! ## Section 1: Explicit `C^∞` 3D Orthogonal-Bend Exterior Bypass Curve -/

/-- Explicit 3D cross product on `R3` yielding a vector orthogonal to both `u` and `v`. -/
def crossVec3D (u v : R3) : R3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma inner_crossVec3D_left (u v : R3) : ⟪u, crossVec3D u v⟫ = 0 := by
  rw [inner_R3_eq_sum, Fin.sum_univ_three]
  simp only [crossVec3D, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
  ring

lemma inner_crossVec3D_right (u v : R3) : ⟪v, crossVec3D u v⟫ = 0 := by
  rw [inner_R3_eq_sum, Fin.sum_univ_three]
  simp only [crossVec3D, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
  ring

lemma lagrange_crossVec3D_norm_sq (u v : R3) :
    ‖crossVec3D u v‖ ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_R3_eq_sum (crossVec3D u v), norm_sq_R3_eq_sum u, norm_sq_R3_eq_sum v,
    inner_R3_eq_sum u v]
  simp only [Fin.sum_univ_three, crossVec3D, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
  ring

/-- In dimension `d = 3`, for **any** two vectors `p, q ∈ R3`, there exists a unit vector
`e_⊥ ∈ R3` (`‖e_⊥‖ = 1`) simultaneously orthogonal to both `p` and `q`
(`⟪p, e_⊥⟫ = 0` and `⟪q, e_⊥⟫ = 0`)! -/
lemma exists_unit_orth_two_3D (p q : R3) :
    ∃ e_perp : R3, ‖e_perp‖ = 1 ∧ ⟪p, e_perp⟫ = 0 ∧ ⟪q, e_perp⟫ = 0 := by
  by_cases hcross : crossVec3D p q ≠ 0
  · have hpos : 0 < ‖crossVec3D p q‖ := norm_pos_iff.mpr hcross
    refine ⟨(‖crossVec3D p q‖⁻¹ : ℝ) • crossVec3D p q, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · rw [real_inner_smul_right, inner_crossVec3D_left, mul_zero]
    · rw [real_inner_smul_right, inner_crossVec3D_right, mul_zero]
  · rw [not_ne_iff] at hcross
    by_cases hp : p = 0
    · subst hp
      by_cases hq : q = 0
      · subst hq
        exact ⟨e3 0, e3.orthonormal.1 0, inner_zero_left _, inner_zero_left _⟩
      · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
        have hqu : ‖(‖q‖⁻¹ : ℝ) • q‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos),
            inv_mul_cancel₀ hq_pos.ne']
        obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hqu
        refine ⟨e_perp, he_norm, inner_zero_left _, ?_⟩
        have h1 : ⟪(‖q‖⁻¹ : ℝ) • q, e_perp⟫ = 0 := by
          rwa [real_inner_comm] at he_orth
        rw [real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hq_pos.ne')
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have hpu : ‖(‖p‖⁻¹ : ℝ) • p‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos),
          inv_mul_cancel₀ hp_pos.ne']
      obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hpu
      have hp_orth : ⟪p, e_perp⟫ = 0 := by
        have h1 : ⟪(‖p‖⁻¹ : ℝ) • p, e_perp⟫ = 0 := by rwa [real_inner_comm] at he_orth
        rw [real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hp_pos.ne')
      -- Since crossVec3D p q = 0 and p ≠ 0, q = (⟪p, q⟫ / ‖p‖^2) • p by Lagrange identity:
      have hcol : q = (⟪p, q⟫ / ‖p‖ ^ 2) • p := by
        have hlag := lagrange_crossVec3D_norm_sq p q
        rw [hcross, norm_zero, zero_pow two_ne_zero, zero_add] at hlag
        have hdiff_sq : ‖q - (⟪p, q⟫ / ‖p‖ ^ 2) • p‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, real_inner_comm p q]
          have hp2_ne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 hp_pos.ne'
          field_simp [hp2_ne]
          linarith [hlag]
        have h0 : ‖q - (⟪p, q⟫ / ‖p‖ ^ 2) • p‖ = 0 :=
          sq_eq_zero_iff.mp hdiff_sq
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      refine ⟨e_perp, he_norm, hp_orth, ?_⟩
      rw [hcol, real_inner_smul_left, hp_orth, mul_zero]

/-- Smooth normalization factor `(1 + 4 t² (1 - t)²)^{-1/2}` for the 3D exterior bypass curve. -/
noncomputable def bypassScale3D (t : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * t ^ 2 * (1 - t) ^ 2))⁻¹

/-- Numerator curve `(1 - t) • p + t • q + (2 t (1 - t) R_Ω) • e_⊥` before radial normalization. -/
noncomputable def bypassRawCurve3D (p q e_perp : R3) (R_Ω t : ℝ) : R3 :=
  ((1 - t) • p + t • q) + (2 * t * (1 - t) * R_Ω) • e_perp

/-- **Explicit `C^∞` 3D Orthogonal-Bend Exterior Bypass Curve:**
Connects `p` to `q` on `closedBall 0 R_Ω` while staying strictly at radius `≥ R_Ω / √5 > R_0`
(`3 * R_0 ≤ R_Ω`) for every `t ∈ [0, 1]`! -/
noncomputable def exteriorBypassCurve3D (p q e_perp : R3) (R_Ω t : ℝ) : R3 :=
  bypassScale3D t • bypassRawCurve3D p q e_perp R_Ω t

lemma bypass_quartic_lower_bound (t : ℝ) :
    (1 / 4 : ℝ) ≤ (1 - 2 * t) ^ 2 + 4 * t ^ 2 * (1 - t) ^ 2 := by
  have hid : (1 - 2 * t) ^ 2 + 4 * t ^ 2 * (1 - t) ^ 2 - 1 / 4 =
      ((1 - 2 * t) ^ 2 * ((1 - 2 * t) ^ 2 + 2)) / 4 := by ring
  have hnn : 0 ≤ ((1 - 2 * t) ^ 2 * ((1 - 2 * t) ^ 2 + 2)) / 4 := by positivity
  linarith

lemma contDiff_exteriorBypassCurve3D (p q e_perp : R3) (R_Ω : ℝ) :
    ContDiff ℝ 1 (exteriorBypassCurve3D p q e_perp R_Ω) := by
  have hraw : ContDiff ℝ 1 (bypassRawCurve3D p q e_perp R_Ω) := by
    unfold bypassRawCurve3D
    refine (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).add ?_
    exact (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
      contDiff_const).smul contDiff_const
  have hpoly : ContDiff ℝ 1 (fun t : ℝ => 1 + 4 * t ^ 2 * (1 - t) ^ 2) :=
    contDiff_const.add ((contDiff_const.mul (contDiff_id.pow 2)).mul
      ((contDiff_const.sub contDiff_id).pow 2))
  have hpos : ∀ t : ℝ, 1 + 4 * t ^ 2 * (1 - t) ^ 2 ≠ 0 := fun t => by
    have hnn : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
    linarith
  have hsqrt_ne : ∀ t : ℝ, Real.sqrt (1 + 4 * t ^ 2 * (1 - t) ^ 2) ≠ 0 := fun t => by
    have hnn : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hscale : ContDiff ℝ 1 bypassScale3D := by
    unfold bypassScale3D
    exact (hpoly.sqrt hpos).inv hsqrt_ne
  exact hscale.smul hraw

/-- **Exterior Admissibility & Uniform `10 R_Ω` Length Bound for `exteriorBypassCurve3D`:**
For **any** `p, q ∈ sphere 0 R_Ω` (`3 * R_0 ≤ R_Ω`, `0 < R_0`) and unit `e_⊥` orthogonal to `p, q`,
`γ = exteriorBypassCurve3D p q e_⊥ R_Ω` is an `AdmissibleCurve (closedBall 0 R_Ω) p q`, stays
strictly outside `closedBall 0 R_0` (`∀ t ∈ Icc 0 1, R_0 < ‖γ t‖`), and has Euclidean length
`∫ t in 0..1, ‖deriv γ t‖ ≤ 10 * R_Ω`! -/
theorem admissible_and_exterior_bypassCurve3D {R_0 R_Ω : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    {p q e_perp : R3} (hp : ‖p‖ = R_Ω) (hq : ‖q‖ = R_Ω)
    (he_norm : ‖e_perp‖ = 1) (hp_orth : ⟪p, e_perp⟫ = 0) (hq_orth : ⟪q, e_perp⟫ = 0) :
    let γ := exteriorBypassCurve3D p q e_perp R_Ω
    AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, R_0 < ‖γ t‖) ∧
    (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ≤ 10 * R_Ω := by
  intro γ
  have hR_pos : 0 < R_Ω := by linarith
  let raw : ℝ → R3 := bypassRawCurve3D p q e_perp R_Ω
  have hw_orth : ∀ t : ℝ, ⟪(1 - t) • p + t • q, e_perp⟫ = 0 := fun t => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp_orth, hq_orth]
    ring
  have hraw_sq : ∀ t : ℝ, ‖raw t‖ ^ 2 =
      ‖(1 - t) • p + t • q‖ ^ 2 + (4 * t ^ 2 * (1 - t) ^ 2) * R_Ω ^ 2 := fun t => by
    dsimp only [raw, bypassRawCurve3D]
    rw [norm_add_sq_real, real_inner_smul_right, hw_orth t, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs]
    ring
  have hγ_sq : ∀ t : ℝ, ‖γ t‖ ^ 2 =
      (‖(1 - t) • p + t • q‖ ^ 2 + (4 * t ^ 2 * (1 - t) ^ 2) * R_Ω ^ 2) /
        (1 + 4 * t ^ 2 * (1 - t) ^ 2) := fun t => by
    dsimp only [γ, exteriorBypassCurve3D, bypassScale3D]
    have hden_pos : 0 < 1 + 4 * t ^ 2 * (1 - t) ^ 2 := by
      have : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hden_pos)),
      mul_pow, inv_pow, Real.sq_sqrt hden_pos.le, hraw_sq t, inv_mul_eq_div]
  have hw_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) • p + t • q‖ ≤ R_Ω := fun t ht => by
    calc ‖(1 - t) • p + t • q‖
        ≤ ‖(1 - t) • p‖ + ‖t • q‖ := norm_add_le _ _
      _ = |1 - t| * ‖p‖ + |t| * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - t) * R_Ω + t * R_Ω := by
          rw [abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1, hp, hq]
      _ = R_Ω := by ring
  have hw_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, |1 - 2 * t| * R_Ω ≤ ‖(1 - t) • p + t • q‖ :=
    fun t ht => by
      have h1 : |‖(1 - t) • p‖ - ‖-(t • q)‖| ≤ ‖(1 - t) • p - (-(t • q))‖ :=
        abs_norm_sub_norm_le ((1 - t) • p) (-(t • q))
      have ha1 : ‖(1 - t) • p‖ = (1 - t) * R_Ω := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), hp]
      have ha2 : ‖-(t • q)‖ = t * R_Ω := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hq]
      rw [sub_neg_eq_add, ha1, ha2] at h1
      have hrew : |(1 - t) * R_Ω - t * R_Ω| = |1 - 2 * t| * R_Ω := by
        have : (1 - t) * R_Ω - t * R_Ω = (1 - 2 * t) * R_Ω := by ring
        rw [this, abs_mul, abs_of_pos hR_pos]
      rwa [hrew] at h1
  -- 1. AdmissibleCurve:
  have hγ0 : γ 0 = p := by
    dsimp only [γ, exteriorBypassCurve3D, bypassScale3D, bypassRawCurve3D]
    norm_num
  have hγ1 : γ 1 = q := by
    dsimp only [γ, exteriorBypassCurve3D, bypassScale3D, bypassRawCurve3D]
    norm_num
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : R3) R_Ω := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hden_pos : 0 < 1 + 4 * t ^ 2 * (1 - t) ^ 2 := by
      have : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
      linarith
    have hsq_le : ‖γ t‖ ^ 2 ≤ R_Ω ^ 2 := by
      rw [hγ_sq t, div_le_iff₀ hden_pos]
      have hw2 : ‖(1 - t) • p + t • q‖ ^ 2 ≤ R_Ω ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hw_le t ht) 2
      nlinarith only [hw2]
    nlinarith only [norm_nonneg (γ t), hR_pos, hsq_le]
  -- 2. Exterior lower bound R_0 < ‖γ t‖:
  have hγ_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, R_0 < ‖γ t‖ := fun t ht => by
    have hden_pos : 0 < 1 + 4 * t ^ 2 * (1 - t) ^ 2 := by
      have : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
      linarith
    have h2t_le : 2 * t * (1 - t) ≤ 1 / 2 := by nlinarith only [sq_nonneg (1 - 2 * t)]
    have h2t_nn : 0 ≤ 2 * t * (1 - t) := by
      have := ht.1; have := ht.2; positivity
    have hden_le : 1 + 4 * t ^ 2 * (1 - t) ^ 2 ≤ 5 / 4 := by
      have hsq : (2 * t * (1 - t)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h2t_nn h2t_le 2
      linarith
    have hw2_ge : (1 - 2 * t) ^ 2 * R_Ω ^ 2 ≤ ‖(1 - t) • p + t • q‖ ^ 2 := by
      have htmp := pow_le_pow_left₀ (by positivity) (hw_ge t ht) 2
      rwa [mul_pow, sq_abs] at htmp
    have hnum_ge : (1 / 4 : ℝ) * R_Ω ^ 2 ≤
        ‖(1 - t) • p + t • q‖ ^ 2 + (4 * t ^ 2 * (1 - t) ^ 2) * R_Ω ^ 2 := by
      calc (1 / 4 : ℝ) * R_Ω ^ 2
          ≤ ((1 - 2 * t) ^ 2 + 4 * t ^ 2 * (1 - t) ^ 2) * R_Ω ^ 2 :=
            mul_le_mul_of_nonneg_right (bypass_quartic_lower_bound t) (sq_nonneg R_Ω)
        _ = (1 - 2 * t) ^ 2 * R_Ω ^ 2 + (4 * t ^ 2 * (1 - t) ^ 2) * R_Ω ^ 2 := by ring
        _ ≤ ‖(1 - t) • p + t • q‖ ^ 2 + (4 * t ^ 2 * (1 - t) ^ 2) * R_Ω ^ 2 :=
            add_le_add hw2_ge le_rfl
    have hsq_gt : R_0 ^ 2 < ‖γ t‖ ^ 2 := by
      rw [hγ_sq t, lt_div_iff₀ hden_pos]
      have hR0_sq : 9 * R_0 ^ 2 ≤ R_Ω ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hR0_core 2
        linarith
      nlinarith only [hR0_pos, hR0_sq, hden_le, hnum_ge]
    nlinarith only [norm_nonneg (γ t), hR0_pos, hsq_gt]
  -- 3. Derivative norm bound ‖deriv γ t‖ ≤ 10 * R_Ω on [0, 1]:
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_exteriorBypassCurve3D p q e_perp R_Ω
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ 10 * R_Ω := fun t ht => by
    let P : ℝ → ℝ := fun s => 1 + 4 * s ^ 2 * (1 - s) ^ 2
    have hP_pos : 0 < P t := by
      dsimp only [P]; have : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
      linarith
    have hP_ge1 : 1 ≤ P t := by
      dsimp only [P]; have : 0 ≤ 4 * t ^ 2 * (1 - t) ^ 2 := by positivity
      linarith
    have hsqrt_ge1 : 1 ≤ Real.sqrt (P t) := by
      simpa using Real.sqrt_le_sqrt hP_ge1
    have h1ms : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hP_deriv : HasDerivAt P (8 * t * (1 - t) * (1 - 2 * t)) t := by
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by push_cast; ring)
      have h1mt : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (2 * (1 - t) * (-1)) t :=
        ((hasDerivAt_pow 2 (1 - t)).comp t h1ms).congr_deriv (by push_cast; ring)
      have hmul := ((ht2.const_mul 4).mul h1mt).const_add 1
      exact hmul.congr_deriv (by ring)
    have hsc_deriv : HasDerivAt bypassScale3D
        (-(4 * t * (1 - t) * (1 - 2 * t)) / (Real.sqrt (P t)) ^ 3) t := by
      have hsq := hP_deriv.sqrt hP_pos.ne'
      have hinv := hsq.inv (Real.sqrt_pos.mpr hP_pos).ne'
      have hrt_ne : Real.sqrt (P t) ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
      unfold bypassScale3D
      exact hinv.congr_deriv (by field_simp [hrt_ne]; ring)
    have hraw_deriv : HasDerivAt raw ((q - p) + (2 * (1 - 2 * t) * R_Ω) • e_perp) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • p) ((-1 : ℝ) • p) t :=
        h1ms.smul_const p
      have h2 : HasDerivAt (fun s : ℝ => s • q) ((1 : ℝ) • q) t :=
        (hasDerivAt_id' t).smul_const q
      have hpoly_e : HasDerivAt (fun s : ℝ => 2 * s * (1 - s) * R_Ω)
          (2 * (1 - 2 * t) * R_Ω) t := by
        have ha : HasDerivAt (fun s : ℝ => 2 * s * (1 - s)) (2 * (1 - 2 * t)) t :=
          (((hasDerivAt_id' t).const_mul 2).mul h1ms).congr_deriv (by ring)
        exact (ha.mul_const R_Ω).congr_deriv (by ring)
      have hsum := (h1.add h2).add (hpoly_e.smul_const e_perp)
      unfold raw bypassRawCurve3D
      exact hsum.congr_deriv (by
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hγ_hd : HasDerivAt γ
        ((-(4 * t * (1 - t) * (1 - 2 * t)) / (Real.sqrt (P t)) ^ 3) • raw t +
          bypassScale3D t • ((q - p) + (2 * (1 - 2 * t) * R_Ω) • e_perp)) t :=
      (hsc_deriv.smul hraw_deriv).congr_deriv (add_comm _ _)
    rw [hγ_hd.deriv]
    -- Piece bounds: |4 t (1 - t) (1 - 2 t)| ≤ 1, ‖raw t‖ ≤ 2 R_Ω, ‖q - p‖ ≤ 2 R_Ω:
    have h1m2t_abs : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h4t_le1 : |4 * t * (1 - t) * (1 - 2 * t)| ≤ 1 := by
      have h4t : 4 * t * (1 - t) ≤ 1 := by nlinarith only [sq_nonneg (1 - 2 * t)]
      have h4t_nn : 0 ≤ 4 * t * (1 - t) := by have := ht.1; have := ht.2; positivity
      have hmul : (4 * t * (1 - t)) * |1 - 2 * t| ≤ 1 * 1 :=
        mul_le_mul h4t h1m2t_abs (abs_nonneg _) zero_le_one
      rw [abs_mul, abs_of_nonneg h4t_nn]
      linarith
    have hsc_coeff_le1 : |-(4 * t * (1 - t) * (1 - 2 * t)) / (Real.sqrt (P t)) ^ 3| ≤ 1 := by
      have hden3_pos : 0 < (Real.sqrt (P t)) ^ 3 := pow_pos (Real.sqrt_pos.mpr hP_pos) 3
      have hden_ge1 : (1 : ℝ) ≤ (Real.sqrt (P t)) ^ 3 := one_le_pow₀ hsqrt_ge1
      rw [abs_div, abs_neg, abs_of_pos hden3_pos, div_le_iff₀ hden3_pos, one_mul]
      exact h4t_le1.trans hden_ge1
    have hraw_le : ‖raw t‖ ≤ 2 * R_Ω := by
      dsimp only [raw, bypassRawCurve3D]
      have h2t : |2 * t * (1 - t) * R_Ω| ≤ R_Ω := by
        have h1 : 2 * t * (1 - t) ≤ 1 := by nlinarith only [sq_nonneg (1 - 2 * t)]
        have h0 : 0 ≤ 2 * t * (1 - t) := by have := ht.1; have := ht.2; positivity
        rw [abs_mul, abs_of_nonneg h0, abs_of_pos hR_pos]
        nlinarith only [h1, hR_pos]
      calc ‖((1 - t) • p + t • q) + (2 * t * (1 - t) * R_Ω) • e_perp‖
          ≤ ‖(1 - t) • p + t • q‖ + ‖(2 * t * (1 - t) * R_Ω) • e_perp‖ := norm_add_le _ _
        _ ≤ R_Ω + R_Ω := by
            refine add_le_add (hw_le t ht) ?_
            rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]; exact h2t
        _ = 2 * R_Ω := by ring
    have hsc_le1 : |bypassScale3D t| ≤ 1 := by
      unfold bypassScale3D
      rw [abs_inv, abs_of_pos (Real.sqrt_pos.mpr hP_pos)]
      exact inv_le_one_of_one_le₀ hsqrt_ge1
    have hvel_raw_le : ‖(q - p) + (2 * (1 - 2 * t) * R_Ω) • e_perp‖ ≤ 4 * R_Ω := by
      have hqp : ‖q - p‖ ≤ 2 * R_Ω := by
        calc ‖q - p‖ ≤ ‖q‖ + ‖p‖ := norm_sub_le q p
          _ = 2 * R_Ω := by rw [hp, hq]; ring
      have he_term : ‖(2 * (1 - 2 * t) * R_Ω) • e_perp‖ ≤ 2 * R_Ω := by
        rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hR_pos]
        nlinarith only [h1m2t_abs, hR_pos]
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖(-(4 * t * (1 - t) * (1 - 2 * t)) / (Real.sqrt (P t)) ^ 3) • raw t +
            bypassScale3D t • ((q - p) + (2 * (1 - 2 * t) * R_Ω) • e_perp)‖
        ≤ ‖(-(4 * t * (1 - t) * (1 - 2 * t)) / (Real.sqrt (P t)) ^ 3) • raw t‖ +
            ‖bypassScale3D t • ((q - p) + (2 * (1 - 2 * t) * R_Ω) • e_perp)‖ := norm_add_le _ _
      _ ≤ 1 * (2 * R_Ω) + 1 * (4 * R_Ω) := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hsc_coeff_le1 hraw_le (norm_nonneg _) zero_le_one
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hsc_le1 hvel_raw_le (norm_nonneg _) zero_le_one
      _ ≤ 10 * R_Ω := by linarith
  have hint_le : (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ≤ 10 * R_Ω := by
    have hc : Continuous (fun t : ℝ => ‖deriv γ t‖) :=
      (contDiff_one_iff_deriv.mp hγ_cd).2.norm
    have hconst : (∫ _t in (0 : ℝ)..1, (10 * R_Ω)) = 10 * R_Ω := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
      intervalIntegrable_const fun t ht => hderiv_le t ht
  exact ⟨⟨hγ0, hγ1, hγ_mem, hγ_cd⟩, hγ_ext, hint_le⟩

/-! ## Section 2: Zero-Stopping-Time Radial Shell Sub-Eikonal Barrier Calibration -/

/-- Smooth radial squared norm `∑ k : Fin 3, (z k)² = ‖z‖²` on `R3` (avoiding `sqrt` at `0`). -/
def radialNormSq3D (z : R3) : ℝ :=
  ∑ k : Fin 3, (z k) ^ 2

lemma radialNormSq3D_eq_norm_sq (z : R3) : radialNormSq3D z = ‖z‖ ^ 2 :=
  (norm_sq_R3_eq_sum z).symm

lemma contDiff_radialNormSq3D (m : ℕ) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) radialNormSq3D := by
  unfold radialNormSq3D
  refine contDiff_finsetSum3D Finset.univ fun k _ => ?_
  exact ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff).pow 2

/-- Smooth radial shell calibration vanishing on `‖y‖ ≤ R_0 / 4`, equal to `1` on `‖y‖ ≥ R_0 / 2`,
with `fderiv = 0` outside `{R_0 / 4 ≤ ‖y‖ ≤ R_0 / 2}`. -/
noncomputable def radialShellCalib3D (R_0 : ℝ) (y : R3) : ℝ :=
  Real.smoothTransition ((16 * radialNormSq3D y - R_0 ^ 2) / (3 * R_0 ^ 2))

lemma contDiff_radialShellCalib3D (R_0 : ℝ) (m : ℕ) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (radialShellCalib3D R_0) := by
  unfold radialShellCalib3D
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_radialNormSq3D m)).sub contDiff_const).div_const _)

lemma radialShellCalib3D_eq_zero_of_le {R_0 : ℝ} (hR0 : 0 < R_0) {y : R3}
    (hy : ‖y‖ ≤ R_0 / 4) :
    radialShellCalib3D R_0 y = 0 := by
  unfold radialShellCalib3D
  apply Real.smoothTransition.zero_of_nonpos
  rw [radialNormSq3D_eq_norm_sq, div_nonpos_iff]
  right
  refine ⟨?_, by positivity⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith only [hR0, hsq]

lemma radialShellCalib3D_eq_one_of_ge {R_0 : ℝ} (hR0 : 0 < R_0) {y : R3}
    (hy : R_0 / 2 ≤ ‖y‖) :
    radialShellCalib3D R_0 y = 1 := by
  unfold radialShellCalib3D
  apply Real.smoothTransition.one_of_one_le
  rw [radialNormSq3D_eq_norm_sq, one_le_div (by positivity)]
  have hsq := pow_le_pow_left₀ (by positivity) hy 2
  nlinarith only [hR0, hsq]

lemma fderiv_radialShellCalib3D_eq_zero_of_lt {R_0 : ℝ} (hR0 : 0 < R_0) {y : R3}
    (hy : ‖y‖ < R_0 / 4) :
    fderiv ℝ (radialShellCalib3D R_0) y = 0 := by
  let U : Set R3 := {w : R3 | ‖w‖ < R_0 / 4}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hev : radialShellCalib3D R_0 =ᶠ[𝓝 y] (fun _ : R3 => (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun w hw =>
      radialShellCalib3D_eq_zero_of_le hR0 (le_of_lt hw)
  rw [hev.fderiv_eq]; simp

lemma fderiv_radialShellCalib3D_eq_zero_of_gt {R_0 : ℝ} (hR0 : 0 < R_0) {y : R3}
    (hy : R_0 / 2 < ‖y‖) :
    fderiv ℝ (radialShellCalib3D R_0) y = 0 := by
  let U : Set R3 := {w : R3 | R_0 / 2 < ‖w‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hev : radialShellCalib3D R_0 =ᶠ[𝓝 y] (fun _ : R3 => (1 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun w hw =>
      radialShellCalib3D_eq_one_of_ge hR0 (le_of_lt hw)
  rw [hev.fderiv_eq]; simp

lemma riemSpeed_conformal_eq {c : R3 → ℝ} (hc_nn : ∀ y : R3, 0 ≤ 1 + c y) (y v : R3) :
    riemSpeed (fun z => (1 + c z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) y v =
      Real.sqrt (1 + c y) * ‖v‖ := by
  unfold riemSpeed
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_self_eq_norm_sq_3D, Real.sqrt_mul (hc_nn y), Real.sqrt_sq (norm_nonneg v)]

/-- **Zero-Stopping-Time Radial Shell Sub-Eikonal Barrier Theorem:**
If `‖fderiv ℝ (radialShellCalib3D R_0) y‖ ≤ C_rad` (`0 < C_rad`), `0 ≤ c y` everywhere, and
`M ≤ c y` (`0 ≤ M`) on the barrier shell `{R_0 / 4 ≤ ‖y‖ ≤ R_0 / 2}`, then **every** `C¹` curve
`η : ℝ → R3` starting at `R_0 / 2 ≤ ‖η 0‖` that visits the deep core (`∃ t_* ∈ Icc 0 1,
‖η t_*‖ < R_0 / 4`) satisfies:
`Real.sqrt (1 + M) / C_rad ≤ riemCurveLen (fun z => (1 + c z) • 1) η 0 1`! -/
theorem curve_entering_core_length_lower_bound_3D {R_0 C_rad M : ℝ}
    (hR0 : 0 < R_0) (hC_pos : 0 < C_rad) (hM_nn : 0 ≤ M)
    (hfd_bd : ∀ y : R3, ‖fderiv ℝ (radialShellCalib3D R_0) y‖ ≤ C_rad)
    {c : R3 → ℝ} (hc_cont : Continuous c) (hc_nn : ∀ y : R3, 0 ≤ c y)
    (hc_shell : ∀ y : R3, R_0 / 4 ≤ ‖y‖ → ‖y‖ ≤ R_0 / 2 → M ≤ c y)
    {η : ℝ → R3} (hη_cd : ContDiff ℝ 1 η) (hη0 : R_0 / 2 ≤ ‖η 0‖)
    (henter : ∃ t_star ∈ Set.Icc (0 : ℝ) 1, ‖η t_star‖ < R_0 / 4) :
    Real.sqrt (1 + M) / C_rad ≤
      riemCurveLen (fun z => (1 + c z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) η 0 1 := by
  obtain ⟨t_star, ⟨ht_lo, ht_hi⟩, hη_star⟩ := henter
  let u : R3 → ℝ := radialShellCalib3D R_0
  let g : AnisoMatR 3 := fun z => (1 + c z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hu_cd1 : ContDiff ℝ (1 : ℕ∞) u := contDiff_radialShellCalib3D R_0 1
  have h1p_nn : ∀ y : R3, 0 ≤ 1 + c y := fun y => by linarith [hc_nn y]
  have hrtM_pos : 0 < Real.sqrt (1 + M) := Real.sqrt_pos.mpr (by linarith)
  set K_bar : ℝ := C_rad / Real.sqrt (1 + M)
  have hK_nn : 0 ≤ K_bar := by dsimp only [K_bar]; positivity
  -- Pointwise sub-eikonal bound across R3 without stopping times:
  have hsub_pt : ∀ (y v : R3), -(fderiv ℝ u y v) ≤ K_bar * riemSpeed g y v := fun y v => by
    have hspd_nn : 0 ≤ riemSpeed g y v := by
      rw [riemSpeed_conformal_eq h1p_nn]; positivity
    by_cases hlt : ‖y‖ < R_0 / 4
    · dsimp only [u]
      rw [fderiv_radialShellCalib3D_eq_zero_of_lt hR0 hlt]
      simp only [zero_apply, neg_zero]
      exact mul_nonneg hK_nn hspd_nn
    · by_cases hgt : R_0 / 2 < ‖y‖
      · dsimp only [u]
        rw [fderiv_radialShellCalib3D_eq_zero_of_gt hR0 hgt]
        simp only [zero_apply, neg_zero]
        exact mul_nonneg hK_nn hspd_nn
      · have hge : R_0 / 4 ≤ ‖y‖ := not_lt.mp hlt
        have hle : ‖y‖ ≤ R_0 / 2 := not_lt.mp hgt
        have hMc : 1 + M ≤ 1 + c y := by linarith [hc_shell y hge hle]
        have hrt_le : Real.sqrt (1 + M) ≤ Real.sqrt (1 + c y) := Real.sqrt_le_sqrt hMc
        calc -(fderiv ℝ u y v)
            ≤ |fderiv ℝ u y v| := neg_le_abs _
          _ ≤ ‖fderiv ℝ u y‖ * ‖v‖ := by
              simpa only [Real.norm_eq_abs] using (fderiv ℝ u y).le_opNorm v
          _ ≤ C_rad * ‖v‖ := mul_le_mul_of_nonneg_right (hfd_bd y) (norm_nonneg v)
          _ = K_bar * (Real.sqrt (1 + M) * ‖v‖) := by
              dsimp only [K_bar]; field_simp [hrtM_pos.ne']
          _ ≤ K_bar * (Real.sqrt (1 + c y) * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hrt_le (norm_nonneg v)) hK_nn
          _ = K_bar * riemSpeed g y v := by rw [riemSpeed_conformal_eq h1p_nn]
  -- Apply FTC to -u(η(t)) on [0, t_star]:
  have hderiv_neg_u : ∀ t : ℝ,
      HasDerivAt (fun s => -(u (η s))) (-(fderiv ℝ u (η t) (deriv η t))) t := fun t =>
    (((hu_cd1.differentiable one_ne_zero (η t)).hasFDerivAt.comp_hasDerivAt t
      (hη_cd.differentiable one_ne_zero t).hasDerivAt).neg)
  have hcont_lhs : Continuous (fun t : ℝ => -(fderiv ℝ u (η t) (deriv η t))) := by
    have h1 : Continuous (fun t : ℝ => (fderiv ℝ u (η t), deriv η t)) :=
      ((hu_cd1.continuous_fderiv one_ne_zero).comp hη_cd.continuous).prodMk
        (contDiff_one_iff_deriv.mp hη_cd).2
    exact (isBoundedBilinearMap_apply.continuous.comp h1).neg
  have hcont_spd : Continuous (fun t : ℝ => riemSpeed g (η t) (deriv η t)) := by
    have heq : (fun t : ℝ => riemSpeed g (η t) (deriv η t)) =
        fun t => Real.sqrt (1 + c (η t)) * ‖deriv η t‖ :=
      funext fun t => riemSpeed_conformal_eq h1p_nn (η t) (deriv η t)
    rw [heq]
    exact (Real.continuous_sqrt.comp (continuous_const.add (hc_cont.comp hη_cd.continuous))).mul
      (contDiff_one_iff_deriv.mp hη_cd).2.norm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv_neg_u t) (hcont_lhs.intervalIntegrable 0 t_star)
  have hu0 : u (η 0) = 1 := radialShellCalib3D_eq_one_of_ge hR0 hη0
  have hu_star : u (η t_star) = 0 := radialShellCalib3D_eq_zero_of_le hR0 hη_star.le
  rw [hu_star, hu0] at hftc
  have hftc1 : (∫ t in (0 : ℝ)..t_star, -(fderiv ℝ u (η t) (deriv η t))) = 1 := by
    linarith [hftc]
  have hmono1 : (1 : ℝ) ≤ K_bar * ∫ t in (0 : ℝ)..t_star, riemSpeed g (η t) (deriv η t) := by
    rw [← hftc1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht_lo
      (hcont_lhs.intervalIntegrable 0 t_star)
      ((hcont_spd.const_mul K_bar).intervalIntegrable 0 t_star)
      fun t _ => hsub_pt (η t) (deriv η t)
  have hmono2 : (∫ t in (0 : ℝ)..t_star, riemSpeed g (η t) (deriv η t)) ≤
      ∫ t in (0 : ℝ)..1, riemSpeed g (η t) (deriv η t) :=
    intervalIntegral.integral_mono_interval le_rfl ht_lo ht_hi
      (Eventually.of_forall fun t => by
        dsimp only [g, Pi.zero_apply]; rw [riemSpeed_conformal_eq h1p_nn]; positivity)
      (hcont_spd.intervalIntegrable 0 1)
  have h1_le : (1 : ℝ) ≤ K_bar * riemCurveLen g η 0 1 := by
    unfold riemCurveLen
    exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 hK_nn)
  dsimp only [K_bar] at h1_le
  rw [div_le_iff₀ hC_pos]
  have hmul := mul_le_mul_of_nonneg_left h1_le hrtM_pos.le
  have hsimp : Real.sqrt (1 + M) * ((C_rad / Real.sqrt (1 + M)) * riemCurveLen g η 0 1) =
      riemCurveLen g η 0 1 * C_rad := by
    field_simp [hrtM_pos.ne']
  linarith [hmul, hsimp]

/-! ## Section 3: Full-Boundary (`∂Ω × ∂Ω`) & Disjoint-Patch (`Γ_- × Γ_+`) Non-Simple
    3D Boundary Rigidity Counterexample -/

/-- Smooth high-slowness barrier bump `= 1` on `‖z‖ ≤ R_0 / 2` and `= 0` on `R_0 ≤ ‖z‖`. -/
noncomputable def barrierBump3D (R_0 : ℝ) (z : R3) : ℝ :=
  Real.smoothTransition ((4 * R_0 ^ 2 - 4 * radialNormSq3D z) / (3 * R_0 ^ 2))

lemma contDiff_barrierBump3D (R_0 : ℝ) (m : ℕ) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (barrierBump3D R_0) := by
  unfold barrierBump3D
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_radialNormSq3D m))).div_const _)

lemma barrierBump3D_nonneg (R_0 : ℝ) (z : R3) : 0 ≤ barrierBump3D R_0 z :=
  Real.smoothTransition.nonneg _

lemma barrierBump3D_eq_one_of_le_half {R_0 : ℝ} (hR0 : 0 < R_0) {z : R3}
    (hz : ‖z‖ ≤ R_0 / 2) :
    barrierBump3D R_0 z = 1 := by
  unfold barrierBump3D
  apply Real.smoothTransition.one_of_one_le
  rw [radialNormSq3D_eq_norm_sq, one_le_div (by positivity)]
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  nlinarith only [hR0, hsq]

lemma barrierBump3D_eq_zero_of_ge {R_0 : ℝ} (hR0 : 0 < R_0) {z : R3}
    (hz : R_0 ≤ ‖z‖) :
    barrierBump3D R_0 z = 0 := by
  unfold barrierBump3D
  apply Real.smoothTransition.zero_of_nonpos
  rw [radialNormSq3D_eq_norm_sq, div_nonpos_iff]
  right
  refine ⟨?_, by positivity⟩
  have hsq := pow_le_pow_left₀ (by positivity) hz 2
  nlinarith only [hR0, hsq]

/-- Symmetric trapping-barrier invariance lemma for `riemDist`:
if `c₁, c₂ ≥ 0` vanish outside `closedBall 0 R_0`, satisfy `M ≤ c₂ y` on `{R_0 / 4 ≤ ‖y‖ ≤ R_0 / 2}`
with `10 * R_Ω ≤ Real.sqrt (1 + M) / C_rad`, and agree (`c₁ y = c₂ y`) for all `R_0 / 4 ≤ ‖y‖`,
then `riemDist (closedBall 0 R_Ω) ((1 + c₁) • 1) p q ≤
      riemDist (closedBall 0 R_Ω) ((1 + c₂) • 1) p q` for all `p, q ∈ sphere 0 R_Ω`! -/
lemma riemDist_le_of_agree_outside_trapping_core {R_0 R_Ω C_rad M : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hC_pos : 0 < C_rad) (hM_nn : 0 ≤ M)
    (hfd_bd : ∀ y : R3, ‖fderiv ℝ (radialShellCalib3D R_0) y‖ ≤ C_rad)
    (hbar_gt : 10 * R_Ω ≤ Real.sqrt (1 + M) / C_rad)
    {c₁ c₂ : R3 → ℝ} (_hc₁_cont : Continuous c₁) (hc₂_cont : Continuous c₂)
    (hc₁_nn : ∀ y : R3, 0 ≤ c₁ y) (hc₂_nn : ∀ y : R3, 0 ≤ c₂ y)
    (hsupp₁ : ∀ y : R3, R_0 < ‖y‖ → c₁ y = 0)
    (hc₂_shell : ∀ y : R3, R_0 / 4 ≤ ‖y‖ → ‖y‖ ≤ R_0 / 2 → M ≤ c₂ y)
    (hagree : ∀ y : R3, R_0 / 4 ≤ ‖y‖ → c₁ y = c₂ y)
    {p q : R3} (hp : ‖p‖ = R_Ω) (hq : ‖q‖ = R_Ω) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    riemDist Ω (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q ≤
      riemDist Ω (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q := by
  intro Ω
  let g₁ : AnisoMatR 3 := fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let g₂ : AnisoMatR 3 := fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have h1p₁ : ∀ y : R3, 0 ≤ 1 + c₁ y := fun y => by linarith [hc₁_nn y]
  have h1p₂ : ∀ y : R3, 0 ≤ 1 + c₂ y := fun y => by linarith [hc₂_nn y]
  let S₁ : Set ℝ := (fun γ => riemCurveLen g₁ γ 0 1) '' {γ | AdmissibleCurve Ω p q γ}
  let S₂ : Set ℝ := (fun γ => riemCurveLen g₂ γ 0 1) '' {γ | AdmissibleCurve Ω p q γ}
  have hS₁_bdd : BddBelow S₁ := by
    refine ⟨0, ?_⟩
    rintro L ⟨γ, -, rfl⟩
    unfold riemCurveLen
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ => by
      rw [riemSpeed_conformal_eq h1p₁]; positivity
  -- Construct the exterior bypass curve γ_b avoiding closedBall 0 R_0:
  obtain ⟨e_perp, he_norm, hp_orth, hq_orth⟩ := exists_unit_orth_two_3D p q
  obtain ⟨hγb_adm, hγb_ext, hγb_len⟩ :=
    admissible_and_exterior_bypassCurve3D hR0_pos hR0_core hp hq he_norm hp_orth hq_orth
  let γ_b := exteriorBypassCurve3D p q e_perp R_Ω
  have hS₂_ne : S₂.Nonempty := ⟨riemCurveLen g₂ γ_b 0 1, γ_b, hγb_adm, rfl⟩
  -- Note riemCurveLen g₁ γ_b 0 1 ≤ 10 * R_Ω because c₁ = 0 along γ_b:
  have hγb_g1_le : riemCurveLen g₁ γ_b 0 1 ≤ 10 * R_Ω := by
    have heq : riemCurveLen g₁ γ_b 0 1 = ∫ t in (0 : ℝ)..1, ‖deriv γ_b t‖ := by
      unfold riemCurveLen
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      rw [riemSpeed_conformal_eq h1p₁, hsupp₁ (γ_b t) (hγb_ext t ht'), add_zero,
        Real.sqrt_one, one_mul]
    rw [heq]; exact hγb_len
  have hsInf₁_le_10R : sInf S₁ ≤ 10 * R_Ω :=
    (csInf_le hS₁_bdd ⟨γ_b, hγb_adm, rfl⟩).trans hγb_g1_le
  -- Now compare sInf S₁ against any AdmissibleCurve Ω p q η in S₂:
  unfold riemDist
  change sInf S₁ ≤ sInf S₂
  refine le_csInf hS₂_ne ?_
  rintro L ⟨η, hη_adm, rfl⟩
  by_cases henter : ∃ t_star ∈ Set.Icc (0 : ℝ) 1, ‖η t_star‖ < R_0 / 4
  · -- Curve enters deep core: barrier shell forces riemCurveLen g₂ η 0 1 ≥ 10 * R_Ω ≥ sInf S₁!
    have hη0_ge : R_0 / 2 ≤ ‖η 0‖ := by
      rw [hη_adm.1, hp]; linarith
    have hlow := curve_entering_core_length_lower_bound_3D hR0_pos hC_pos hM_nn hfd_bd
      hc₂_cont hc₂_nn hc₂_shell hη_adm.2.2.2 hη0_ge henter
    exact hsInf₁_le_10R.trans (hbar_gt.trans hlow)
  · -- Curve avoids deep core: g₁ = g₂ along η!
    have henter' : ∀ t_star ∈ Set.Icc (0 : ℝ) 1, R_0 / 4 ≤ ‖η t_star‖ :=
      fun t_star ht => not_lt.mp fun hlt => henter ⟨t_star, ht, hlt⟩
    have hlen_eq : riemCurveLen g₁ η 0 1 = riemCurveLen g₂ η 0 1 := by
      unfold riemCurveLen
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      dsimp only [g₁, g₂]
      rw [riemSpeed_conformal_eq h1p₁, riemSpeed_conformal_eq h1p₂,
        hagree (η t) (henter' t ht')]
    dsimp only
    rw [← hlen_eq]
    exact csInf_le hS₁_bdd ⟨η, hη_adm, rfl⟩

/-- **Headline Non-Simple 3D Boundary Rigidity Full-Boundary Counterexample & Sharpness of
Near-Flat Simplicity:**
For every core radius `0 < R_0` and domain radius `3 * R_0 ≤ R_Ω`, when the near-flat smallness
hypothesis `|c(z)| ≤ ε` of Rungs 1–5 is dropped, there exist two smooth (`C^∞`) compactly
supported (`supp c_m ⊂ closedBall 0 R_0`) non-negative conformal sound-speed profiles `c₁, c₂`
such that:
1. `g₁(z) = (1 + c₁(z)) I₃` and `g₂(z) = (1 + c₂(z)) I₃` are uniformly positive-definite
   (`0 ≤ c₁ z ∧ 0 ≤ c₂ z`) and Euclidean outside `closedBall 0 R_0`,
2. `c₁ 0 ≠ c₂ 0`, `saintVenantSol3D (conformalAniso3D c₁) 0 ≠
   saintVenantSol3D (conformalAniso3D c₂) 0`, and `0 < ∫ z : R3, (c₁ z - c₂ z)²`,
3. Yet **all full-boundary travel times on `sphere 0 R_Ω × sphere 0 R_Ω` (and a fortiori all
   disjoint-patch travel times on `bdryCap3D R_Ω (-θ₀) η_cap × bdryCap3D R_Ω θ₀ η_cap`) are
   IDENTICAL**:
   `∀ p ∈ sphere 0 R_Ω, ∀ q ∈ sphere 0 R_Ω, riemDist Ω g₁ p q = riemDist Ω g₂ p q`! -/
theorem nonsimple_conformal_full_boundary_rigidity_counterexample_3D
    {R_0 R_Ω : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) :
    ∃ c₁ c₂ : R3 → ℝ,
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₁) ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₂) ∧
      (∀ z : R3, 0 ≤ c₁ z ∧ 0 ≤ c₂ z) ∧
      (∀ z : R3, R_0 < ‖z‖ → c₁ z = 0 ∧ c₂ z = 0) ∧
      c₁ 0 ≠ c₂ 0 ∧
      saintVenantSol3D (conformalAniso3D c₁) 0 ≠
        saintVenantSol3D (conformalAniso3D c₂) 0 ∧
      0 < (∫ z : R3, (c₁ z - c₂ z) ^ 2) ∧
      (∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q =
          riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q) := by
  have _hR_pos : 0 < R_Ω := by linarith
  -- Global derivative bound C_rad > 0 on radialShellCalib3D R_0:
  obtain ⟨m_fd, hm_fd⟩ := (isCompact_closedBall (0 : R3) R_0).exists_bound_of_continuousOn
    ((contDiff_radialShellCalib3D R_0 1).continuous_fderiv one_ne_zero).norm.continuousOn
  set C_rad : ℝ := max m_fd 0 + 1
  have hC_pos : 0 < C_rad := by dsimp only [C_rad]; positivity
  have hfd_bd : ∀ y : R3, ‖fderiv ℝ (radialShellCalib3D R_0) y‖ ≤ C_rad := fun y => by
    by_cases hy : ‖y‖ ≤ R_0
    · have h1 := hm_fd y (by rwa [Metric.mem_closedBall, dist_zero_right])
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      dsimp only [C_rad]; linarith [h1, le_max_left m_fd 0]
    · rw [fderiv_radialShellCalib3D_eq_zero_of_gt hR0_pos (by linarith [not_le.mp hy]), norm_zero]
      exact hC_pos.le
  -- Barrier height M := (10 * R_Ω * C_rad)^2 so √(1 + M) / C_rad ≥ 10 * R_Ω:
  set M : ℝ := (10 * R_Ω * C_rad) ^ 2
  have hM_nn : 0 ≤ M := sq_nonneg _
  have hbar_gt : 10 * R_Ω ≤ Real.sqrt (1 + M) / C_rad := by
    rw [le_div_iff₀ hC_pos]
    have hle : M ≤ 1 + M := by linarith
    calc (10 * R_Ω) * C_rad
        = Real.sqrt M := by
          dsimp only [M]; rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (1 + M) := Real.sqrt_le_sqrt hle
  -- Define c₁ (pure barrier) and c₂ (barrier + deep-core perturbation supported in B(0, R_0 / 4)):
  let δ_core : R3 → ℝ := conformalBumpRaw3D (R_0 / 4)
  let c₁ : R3 → ℝ := fun z => M * barrierBump3D R_0 z
  let c₂ : R3 → ℝ := fun z => M * barrierBump3D R_0 z + δ_core z
  have hδ_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) δ_core := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hcut : ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D (R_0 / 4)) := by
      unfold airyCutoff3D
      exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub
          (contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2)).div_const _)
    unfold δ_core conformalBumpRaw3D
    exact (contDiff_const.add ((hproj 1).pow 4)).mul hcut
  have hδ_nn : ∀ z : R3, 0 ≤ δ_core z := fun z => by
    unfold δ_core conformalBumpRaw3D airyCutoff3D
    exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have hδ_zero : ∀ z : R3, R_0 / 4 ≤ ‖z‖ → δ_core z = 0 := fun z hz => by
    have hcut0 : airyCutoff3D (R_0 / 4) z = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right
      refine ⟨?_, by positivity⟩
      have hgt : 3 * (R_0 / 4) / 4 < ‖z‖ := by linarith
      have hsq := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      linarith
    simp [δ_core, conformalBumpRaw3D, hcut0]
  have hδ_0 : δ_core 0 = 1 := by
    have hcut1 : airyCutoff3D (R_0 / 4) 0 = 1 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.one_of_one_le
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, sub_zero]
      rw [one_le_div (by positivity)]
      nlinarith only [hR0_pos]
    simp [δ_core, conformalBumpRaw3D, hcut1]
  have hc₁_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₁ :=
    fun m => contDiff_const.mul (contDiff_barrierBump3D R_0 m)
  have hc₂_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₂ :=
    fun m => (hc₁_cd m).add (hδ_cd m)
  have hSV_diff_ne :
      saintVenantSol3D (conformalAniso3D c₁) 0 ≠
        saintVenantSol3D (conformalAniso3D c₂) 0 := by
    -- Compute trace(D_SV((c₂ - c₁) • I)) 0 = 2 * Δ² δ_core 0 = 48 ≠ 0:
    have hbih_δ0 : lapAnisoScalar3D (lapAnisoScalar3D δ_core) 0 = 24 := by
      let π₁ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
      have hπ1_e : ∀ k : Fin 3, π₁ (e3 k) = if k = 1 then 1 else 0 := fun k => by
        fin_cases k <;> simp [π₁, EuclideanSpace.proj, e3]
      have hd_pow : ∀ (a : ℝ) (n : ℕ) (k : Fin 3) (w : R3),
          dR3 k (fun y : R3 => a * (π₁ y) ^ (n + 1)) w =
            (if k = 1 then a * ((n + 1 : ℕ) : ℝ) else 0) * (π₁ w) ^ n := fun a n k w => by
        have hp : HasFDerivAt (fun y : R3 => (π₁ y) ^ (n + 1))
            ((((n + 1 : ℕ) : ℝ) * (π₁ w) ^ n) • π₁) w := by
          simpa [Nat.add_sub_cancel] using (π₁.hasFDerivAt (x := w)).pow (n + 1)
        have hap : HasFDerivAt (fun y : R3 => a * (π₁ y) ^ (n + 1))
            (a • ((((n + 1 : ℕ) : ℝ) * (π₁ w) ^ n) • π₁)) w := hp.const_smul a
        unfold dR3; rw [hap.fderiv]
        simp only [smul_apply, hπ1_e k, smul_eq_mul]
        split_ifs <;> ring
      let V : Set R3 := Metric.ball (0 : R3) (R_0 / 16)
      have hV : IsOpen V := Metric.isOpen_ball
      have hcut_V : ∀ w ∈ V, airyCutoff3D (R_0 / 4) w = 1 := fun w hw => by
        have hnw : ‖w‖ < R_0 / 16 := by simpa [V, Metric.mem_ball, dist_zero_right] using hw
        unfold airyCutoff3D
        apply Real.smoothTransition.one_of_one_le
        rw [← norm_sq_R3_eq_sum, one_le_div (by positivity)]
        have hsq := pow_le_pow_left₀ (norm_nonneg w) hnw.le 2
        nlinarith only [hR0_pos, hsq]
      have hδ_V : ∀ w ∈ V, δ_core w = 1 + 1 * (π₁ w) ^ 4 := fun w hw => by
        simp [δ_core, conformalBumpRaw3D, hcut_V w hw, π₁, EuclideanSpace.proj]
      have hd1_V : ∀ (k : Fin 3), ∀ w ∈ V,
          dR3 k δ_core w = (if k = 1 then 4 else 0) * (π₁ w) ^ 3 := fun k w hw => by
        have hev : δ_core =ᶠ[𝓝 w] (fun y : R3 => (1 : ℝ) + 1 * (π₁ y) ^ 4) :=
          Filter.eventually_of_mem (hV.mem_nhds hw) hδ_V
        change fderiv ℝ δ_core w (e3 k) = _
        rw [hev.fderiv_eq]
        have hd_add : dR3 k (fun y : R3 => (1 : ℝ) + 1 * (π₁ y) ^ 4) w =
            dR3 k (fun _ => (1 : ℝ)) w + dR3 k (fun y => 1 * (π₁ y) ^ 4) w :=
          dR3_add_apply (contDiff_const.differentiable one_ne_zero)
            ((contDiff_const.mul (π₁.contDiff.pow 4)).differentiable one_ne_zero) k w
        have hd_c0 : dR3 k (fun _ : R3 => (1 : ℝ)) w = 0 := by unfold dR3; simp
        change dR3 k (fun y : R3 => (1 : ℝ) + 1 * (π₁ y) ^ 4) w = _
        rw [hd_add, hd_c0, zero_add]
        have hp := hd_pow 1 3 k w
        push_cast at hp
        split_ifs at hp ⊢ <;> linear_combination hp
      have hlap1_V : ∀ w ∈ V, lapAnisoScalar3D δ_core w = 12 * (π₁ w) ^ 2 := fun w hw => by
        unfold lapAnisoScalar3D; rw [Fin.sum_univ_three]
        have hk : ∀ k : Fin 3, dR3 k (dR3 k δ_core) w =
            (if k = 1 then (if k = 1 then (4 : ℝ) else 0) * 3 else 0) * (π₁ w) ^ 2 := fun k => by
          have hev : dR3 k δ_core =ᶠ[𝓝 w]
              (fun y : R3 => (if k = 1 then (4 : ℝ) else 0) * (π₁ y) ^ 3) :=
            Filter.eventually_of_mem (hV.mem_nhds hw) (hd1_V k)
          change fderiv ℝ (dR3 k δ_core) w (e3 k) = _; rw [hev.fderiv_eq]
          have hp := hd_pow (if k = 1 then 4 else 0) 2 k w
          unfold dR3 at hp; push_cast at hp; linear_combination hp
        rw [hk 0, hk 1, hk 2]; norm_num
      have hd1_lap_V : ∀ (k : Fin 3), ∀ w ∈ V,
          dR3 k (lapAnisoScalar3D δ_core) w = (if k = 1 then 24 else 0) * (π₁ w) ^ 1 :=
        fun k w hw => by
          have hev : lapAnisoScalar3D δ_core =ᶠ[𝓝 w] (fun y : R3 => 12 * (π₁ y) ^ 2) :=
            Filter.eventually_of_mem (hV.mem_nhds hw) hlap1_V
          change fderiv ℝ (lapAnisoScalar3D δ_core) w (e3 k) = _; rw [hev.fderiv_eq]
          have hp := hd_pow 12 1 k w
          unfold dR3 at hp; push_cast at hp
          split_ifs at hp ⊢ <;> linear_combination hp
      have h0V : (0 : R3) ∈ V := Metric.mem_ball_self (by positivity)
      change (∑ k : Fin 3, dR3 k (dR3 k (lapAnisoScalar3D δ_core)) 0) = 24
      rw [Fin.sum_univ_three]
      have hk2 : ∀ k : Fin 3, dR3 k (dR3 k (lapAnisoScalar3D δ_core)) 0 =
          (if k = 1 then (if k = 1 then (24 : ℝ) else 0) * 1 else 0) * (π₁ 0) ^ 0 := fun k => by
        have hev : dR3 k (lapAnisoScalar3D δ_core) =ᶠ[𝓝 (0 : R3)]
            (fun y : R3 => (if k = 1 then (24 : ℝ) else 0) * (π₁ y) ^ 1) :=
          Filter.eventually_of_mem (hV.mem_nhds h0V) (hd1_lap_V k)
        change fderiv ℝ (dR3 k (lapAnisoScalar3D δ_core)) 0 (e3 k) = _; rw [hev.fderiv_eq]
        have hp := hd_pow (if k = 1 then 24 else 0) 0 k 0
        unfold dR3 at hp; push_cast at hp; linear_combination hp
      rw [hk2 0, hk2 1, hk2 2]; simp
    intro hSV_eq
    have hsub_eq : conformalAniso3D δ_core =
        fun y => conformalAniso3D c₂ y - conformalAniso3D c₁ y := by
      funext y
      rw [← conformalAniso3D_sub c₂ c₁ y]
      congr 1; funext w; dsimp only [c₂, c₁]; ring
    have hSV_δ0 : saintVenantSol3D (conformalAniso3D δ_core) 0 = 0 := by
      rw [hsub_eq, saintVenantSol3D_sub (contDiff_conformalAniso3D (hc₂_cd 4))
        (contDiff_conformalAniso3D (hc₁_cd 4)) 0, hSV_eq, sub_self]
    have htr48 := trace_saintVenantSol3D_conformalAniso3D (hδ_cd 4) 0
    rw [hSV_δ0, hbih_δ0] at htr48
    simp only [Matrix.zero_apply, Finset.sum_const_zero] at htr48
    norm_num at htr48
  -- Strict L^2 positivity 0 < ∫ (c₁ z - c₂ z)^2:
  have hL2_pos : 0 < ∫ z : R3, (c₁ z - c₂ z) ^ 2 := by
    have hpt : (fun z : R3 => (c₁ z - c₂ z) ^ 2) = fun z => (δ_core z) ^ 2 :=
      funext fun z => by dsimp only [c₁, c₂]; ring
    rw [hpt]
    have hcs : HasCompactSupport (fun z : R3 => (δ_core z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by simp [hδ_zero z (by linarith [not_le.mp hgt])])
    have hint : Integrable (fun z : R3 => (δ_core z) ^ 2) volume :=
      ((hδ_cd 0).continuous.pow 2).integrable_of_hasCompactSupport hcs
    have hnn : 0 ≤ ∫ z : R3, (δ_core z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hint).mp h0.symm
    have hfun0 := ((hδ_cd 0).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : (δ_core 0) ^ 2 = 0 := congrFun hfun0 0
    rw [hδ_0] at hz0
    norm_num at hz0
  -- Package all properties + full-boundary riemDist equality:
  have hc₁_nn : ∀ z : R3, 0 ≤ c₁ z :=
    fun z => mul_nonneg hM_nn (barrierBump3D_nonneg R_0 z)
  have hc₂_nn : ∀ z : R3, 0 ≤ c₂ z :=
    fun z => add_nonneg (hc₁_nn z) (hδ_nn z)
  have hc₁_supp : ∀ z : R3, R_0 < ‖z‖ → c₁ z = 0 := fun z hz => by
    dsimp only [c₁]; rw [barrierBump3D_eq_zero_of_ge hR0_pos hz.le, mul_zero]
  have hc₂_supp : ∀ z : R3, R_0 < ‖z‖ → c₂ z = 0 := fun z hz => by
    change c₁ z + δ_core z = 0; rw [hc₁_supp z hz, hδ_zero z (by linarith), add_zero]
  have hc₁_shell : ∀ y : R3, R_0 / 4 ≤ ‖y‖ → ‖y‖ ≤ R_0 / 2 → M ≤ c₁ y := fun y _ hy2 => by
    dsimp only [c₁]; rw [barrierBump3D_eq_one_of_le_half hR0_pos hy2, mul_one]
  have hc₂_shell : ∀ y : R3, R_0 / 4 ≤ ‖y‖ → ‖y‖ ≤ R_0 / 2 → M ≤ c₂ y := fun y hy1 hy2 => by
    dsimp only [c₂]; linarith [hc₁_shell y hy1 hy2, hδ_nn y]
  have hagree : ∀ y : R3, R_0 / 4 ≤ ‖y‖ → c₁ y = c₂ y := fun y hy => by
    dsimp only [c₁, c₂]; rw [hδ_zero y hy, add_zero]
  refine ⟨c₁, c₂, hc₁_cd, hc₂_cd, fun z => ⟨hc₁_nn z, hc₂_nn z⟩,
    fun z hz => ⟨hc₁_supp z hz, hc₂_supp z hz⟩, ?_, hSV_diff_ne, hL2_pos, ?_⟩
  · dsimp only [c₁, c₂]; rw [hδ_0]; linarith
  · intro p hp q hq
    have hp_norm : ‖p‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    have hq_norm : ‖q‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    exact le_antisymm
      (riemDist_le_of_agree_outside_trapping_core hR0_pos hR0_core hC_pos hM_nn hfd_bd hbar_gt
        (hc₁_cd 0).continuous (hc₂_cd 0).continuous hc₁_nn hc₂_nn hc₁_supp hc₂_shell hagree
        hp_norm hq_norm)
      (riemDist_le_of_agree_outside_trapping_core hR0_pos hR0_core hC_pos hM_nn hfd_bd hbar_gt
        (hc₂_cd 0).continuous (hc₁_cd 0).continuous hc₂_nn hc₁_nn hc₂_supp hc₁_shell
        (fun y hy => (hagree y hy).symm) hp_norm hq_norm)

/-- **Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) & `1 + conformalAniso3D` Sharpness Corollary:**
Directly mirrors the exact hypotheses and data domain of Rungs 2–4
(`bdryCap3D R_Ω (-θ₀) η_cap × bdryCap3D R_Ω θ₀ η_cap` with `(1 : Matrix (Fin 3) (Fin 3) ℝ) +
conformalAniso3D c_m z`), proving that without the near-flat bound `|c_m(z)| ≤ ε`, zero travel-time
discrepancy (`δ = 0`) on strictly disjoint antipodal patches fails to imply either `c₁ = c₂` or
`saintVenantSol3D (conformalAniso3D c₁) = saintVenantSol3D (conformalAniso3D c₂)`. -/
theorem nonsimple_conformal_disjoint_patch_rigidity_counterexample_3D
    {R_0 R_Ω η_cap : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_le : η_cap ≤ R_Ω) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1) :
    ∃ c₁ c₂ : R3 → ℝ,
      Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₁) ∧
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c₂) ∧
      (∀ z : R3, 0 ≤ c₁ z ∧ 0 ≤ c₂ z) ∧
      (∀ z : R3, R_0 < ‖z‖ → c₁ z = 0 ∧ c₂ z = 0) ∧
      c₁ 0 ≠ c₂ 0 ∧
      saintVenantSol3D (conformalAniso3D c₁) 0 ≠
        saintVenantSol3D (conformalAniso3D c₂) 0 ∧
      0 < (∫ z : R3, (c₁ z - c₂ z) ^ 2) ∧
      (∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
        riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₁ z) p q =
          riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c₂ z) p q) := by
  have hR_pos : 0 < R_Ω := by linarith
  obtain ⟨c₁, c₂, hc₁_cd, hc₂_cd, hnn, hsupp, h0_ne, hSV_ne, hL2_pos, hfull_eq⟩ :=
    nonsimple_conformal_full_boundary_rigidity_counterexample_3D hR0_pos hR0_core
  refine ⟨c₁, c₂, bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀,
    hc₁_cd, hc₂_cd, hnn, hsupp, h0_ne, hSV_ne, hL2_pos, ?_⟩
  intro p hp q hq
  simp_rw [one_add_conformalAniso3D_eq]
  have hp_sph : p ∈ Metric.sphere (0 : R3) R_Ω := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hp.1
  have hq_sph : q ∈ Metric.sphere (0 : R3) R_Ω := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hq.1
  exact hfull_eq p hp_sph q hq_sph

end MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D
