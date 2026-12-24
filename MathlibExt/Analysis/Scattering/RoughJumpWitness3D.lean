/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BackgroundTransfer3D

/-!
# Non-vacuity of the rough-background + jump-inclusion theorem (AH97b witness rung)

A genuinely rough background: `β(x) = 1 + ψ(x) ‖x‖^{1/2} / 4` with `ψ` a smooth bump (`= 1` on
`B(0, 1/2)`, support in `B(0, 1)`). Its weak gradient behaves like `‖x‖^{-1/2}` at the origin,
so `∇β ∈ L³` but `β` is not Lipschitz (`not_lipschitz_betaW`). `betaW_habConductivityW13`: `β`
is a Haberman `W^{1,3}` conductivity.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughJumpWitness3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D

/-! ## Section 1: the rough background -/

/-- The bump `ψ`: `= 1` on `B̄(0, 1/2)`, support `B(0, 1)`. -/
noncomputable def psiW : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `φ(x) = ψ(x) ‖x‖^{1/2} / 4`. -/
noncomputable def phiW (x : R3) : ℝ := psiW x * ‖x‖ ^ (1 / 2 : ℝ) / 4

/-- The rough background `β = 1 + φ`. -/
noncomputable def betaW (x : R3) : ℝ := 1 + phiW x

/-- The smoothed `φ_δ(x) = ψ(x) (‖x‖² + δ)^{1/4} / 4`. -/
noncomputable def phiD (δ : ℝ) (x : R3) : ℝ := psiW x * (‖x‖ ^ 2 + δ) ^ (1 / 4 : ℝ) / 4

/-- The weak gradient of `φ` (and of `β`). -/
noncomputable def dphiW (x : R3) : R3 :=
  (1 / 4 : ℝ) • (‖x‖ ^ (1 / 2 : ℝ) • gradient psiW x +
    (psiW x * (1 / 2) * ‖x‖ ^ (-3 / 2 : ℝ)) • x)

theorem psiW_nonneg (x : R3) : 0 ≤ psiW x := psiW.nonneg

theorem psiW_le_one (x : R3) : psiW x ≤ 1 := psiW.le_one

theorem psiW_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : psiW x = 0 :=
  psiW.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

theorem psiW_eq_one {x : R3} (hx : ‖x‖ ≤ 1 / 2) : psiW x = 1 :=
  psiW.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)

theorem fderiv_psiW_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : fderiv ℝ psiW x = 0 :=
  IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by
    rw [psiW_eq_zero hx]; exact psiW_nonneg y)

theorem gradient_psiW_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : gradient psiW x = 0 := by
  simp [gradient, fderiv_psiW_eq_zero hx]

theorem inner_gradient (f : R3 → ℝ) (x v : R3) : ⟪gradient f x, v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

/-! ### The derivative of the smoothed function -/

theorem phiD_eq (δ : ℝ) :
    phiD δ = fun y => (⇑psiW * fun x : R3 => (‖x‖ ^ 2 + δ) ^ (1 / 4 : ℝ)) y * (1 / 4) := by
  funext y; simp only [phiD, Pi.mul_apply]; ring

theorem contDiff_phiD {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (phiD δ) := by
  have h : ContDiff ℝ 1 fun y : R3 => (‖y‖ ^ 2 + δ) ^ (1 / 4 : ℝ) :=
    (contDiff_norm_sq ℝ |>.add contDiff_const).rpow_const_of_ne fun y => by positivity
  rw [phiD_eq]
  exact (psiW.contDiff.mul h).mul contDiff_const

theorem fderiv_phiD_apply {δ : ℝ} (hδ : 0 < δ) (x v : R3) :
    fderiv ℝ (phiD δ) x v = (1 / 4 : ℝ) * ((‖x‖ ^ 2 + δ) ^ (1 / 4 : ℝ) * fderiv ℝ psiW x v +
      psiW x * (1 / 2) * (‖x‖ ^ 2 + δ) ^ (-3 / 4 : ℝ) * ⟪x, v⟫) := by
  have hpos : 0 < ‖x‖ ^ 2 + δ := by positivity
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const δ
  have h2 := h1.rpow_const (p := 1 / 4) (Or.inl hpos.ne')
  have h3 := ((psiW.contDiff (n := 1)).differentiable (by norm_num) x).hasFDerivAt
  have h4 := (h3.mul h2).mul_const (1 / 4 : ℝ)
  rw [phiD_eq, h4.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num
  ring

/-! ### Pointwise facts -/

theorem rpow_quarter_sq (x : R3) : (‖x‖ ^ 2) ^ (1 / 4 : ℝ) = ‖x‖ ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]; norm_num

theorem rpow_neg_sq (x : R3) : (‖x‖ ^ 2) ^ (-3 / 4 : ℝ) = ‖x‖ ^ (-3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]; norm_num

/-- The smoothing parameter `δ_n = 1/(n+1)`. -/
noncomputable def δn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem δn_pos (n : ℕ) : 0 < δn n := by unfold δn; positivity

theorem δn_le_one (n : ℕ) : δn n ≤ 1 := by
  unfold δn; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem tendsto_δn : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_quarter (x : R3) :
    Tendsto (fun n => (‖x‖ ^ 2 + δn n) ^ (1 / 4 : ℝ)) atTop (𝓝 (‖x‖ ^ (1 / 2 : ℝ))) := by
  have h := ((Real.continuousAt_rpow_const (‖x‖ ^ 2 + 0) (1 / 4 : ℝ)
    (Or.inr (by norm_num))).tendsto).comp (tendsto_const_nhds.add tendsto_δn)
  rw [add_zero, rpow_quarter_sq] at h
  exact h

theorem tendsto_neg_threequarter {x : R3} (hx : x ≠ 0) :
    Tendsto (fun n => (‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ)) atTop (𝓝 (‖x‖ ^ (-3 / 2 : ℝ))) := by
  have hpos : (‖x‖ ^ 2 + 0) ≠ 0 := by rw [add_zero]; positivity
  have h := ((Real.continuousAt_rpow_const (‖x‖ ^ 2 + 0) (-3 / 4 : ℝ)
    (Or.inl hpos)).tendsto).comp (tendsto_const_nhds.add tendsto_δn)
  rw [add_zero, rpow_neg_sq] at h
  exact h

theorem quarter_le_two {x : R3} (hx : ‖x‖ < 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) :
    (‖x‖ ^ 2 + δ) ^ (1 / 4 : ℝ) ≤ 2 := by
  have h1 : ‖x‖ ^ 2 + δ ≤ 2 := by nlinarith [norm_nonneg x]
  calc (‖x‖ ^ 2 + δ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- `(‖x‖² + δ)^{-3/4} |⟨x, v⟩| ≤ ‖x‖^{-1/2} ‖v‖`. -/
theorem neg_threequarter_inner_le (x v : R3) {δ : ℝ} (hδ : 0 < δ) :
    (‖x‖ ^ 2 + δ) ^ (-3 / 4 : ℝ) * |⟪x, v⟫| ≤ ‖x‖ ^ (-1 / 2 : ℝ) * ‖v‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : (‖x‖ ^ 2 + δ) ^ (-3 / 4 : ℝ) ≤ ‖x‖ ^ (-3 / 2 : ℝ) := by
    rw [← rpow_neg_sq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : ‖x‖ ^ (-3 / 2 : ℝ) * ‖x‖ = ‖x‖ ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hn.ne']; norm_num
  calc (‖x‖ ^ 2 + δ) ^ (-3 / 4 : ℝ) * |⟪x, v⟫| ≤ ‖x‖ ^ (-3 / 2 : ℝ) * (‖x‖ * ‖v‖) :=
        mul_le_mul h1 (abs_real_inner_le_norm x v) (abs_nonneg _) (by positivity)
    _ = ‖x‖ ^ (-1 / 2 : ℝ) * ‖v‖ := by rw [← mul_assoc, h2]

theorem inner_dphiW (x v : R3) :
    ⟪dphiW x, v⟫ = (1 / 4 : ℝ) * (‖x‖ ^ (1 / 2 : ℝ) * fderiv ℝ psiW x v +
      psiW x * (1 / 2) * ‖x‖ ^ (-3 / 2 : ℝ) * ⟪x, v⟫) := by
  simp only [dphiW, real_inner_smul_left, inner_add_left, inner_gradient]

theorem continuous_phiW : Continuous phiW :=
  ((psiW.continuous.mul (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))).div_const _)

theorem hasCompactSupport_phiD (δ : ℝ) : HasCompactSupport (phiD δ) :=
  psiW.hasCompactSupport.mono fun y hy => by
    intro h; apply hy; simp [phiD, h]

theorem hasCompactSupport_phiW : HasCompactSupport phiW :=
  psiW.hasCompactSupport.mono fun y hy => by
    intro h; apply hy; simp [phiW, h]

theorem locallyIntegrable_rpow_neg_half :
    LocallyIntegrable (fun x : R3 => ‖x‖ ^ (-1 / 2 : ℝ)) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 / 2) (by simp) (by simp; norm_num)
    (Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]; norm_num
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

/-! ### The weak gradient -/

theorem hasWeakGrad_phiW : HasWeakGrad phiW dphiW := by
  intro g hg hgc v
  have hg1 : Continuous fun x => fderiv ℝ g x v := continuous_fderiv_apply hg v
  have hg1c : HasCompactSupport fun x => fderiv ℝ g x v := hasCompactSupport_fderiv_apply hgc v
  have hgint : Integrable (fun x => fderiv ℝ g x v) volume :=
    hg1.integrable_of_hasCompactSupport hg1c
  have hψ1 : Continuous fun x => fderiv ℝ psiW x v :=
    (psiW.contDiff (n := 1)).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hn : ∀ n, ∫ x, phiD (δn n) x * fderiv ℝ g x v =
      -∫ x, fderiv ℝ (phiD (δn n)) x v * g x := fun n => by
    have := hasWeakGrad_of_C1 (contDiff_phiD (δn_pos n)) (hasCompactSupport_phiD _) g hg hgc v
    simpa only [inner_gradient] using this
  -- the left sides
  have hL : Tendsto (fun n => ∫ x, phiD (δn n) x * fderiv ℝ g x v) atTop
      (𝓝 (∫ x, phiW x * fderiv ℝ g x v)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |fderiv ℝ g x v|)
      (fun n => ((contDiff_phiD (δn_pos n)).continuous.mul hg1).aestronglyMeasurable)
      hgint.abs (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]
      by_cases hx : ‖x‖ < 1
      · have h2 := quarter_le_two hx (δn_pos n).le (δn_le_one n)
        have hq : 0 ≤ (‖x‖ ^ 2 + δn n) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (δn_pos n).le) _
        constructor <;> simp only [phiD] <;>
          nlinarith [psiW_nonneg x, psiW_le_one x, mul_nonneg (psiW_nonneg x) hq]
      · simp [phiD, psiW_eq_zero (not_lt.mp hx)]
    · exact (((tendsto_quarter x).const_mul (psiW x)).div_const 4).mul_const _
  -- the right sides
  have hR : Tendsto (fun n => ∫ x, fderiv ℝ (phiD (δn n)) x v * g x) atTop
      (𝓝 (∫ x, ⟪dphiW x, v⟫ * g x)) := by
    have hB : Integrable (fun x => (1 / 4 : ℝ) * (2 * |fderiv ℝ psiW x v| * |g x| +
        (1 / 2) * ‖v‖ * (‖x‖ ^ (-1 / 2 : ℝ) * |g x|))) volume := by
      have h1 : Integrable (fun x => |fderiv ℝ psiW x v| * |g x|) volume :=
        (hψ1.abs.mul hg.continuous.abs).integrable_of_hasCompactSupport hgc.norm.mul_left
      have h2 : Integrable (fun x => |g x| • ‖x‖ ^ (-1 / 2 : ℝ)) volume :=
        locallyIntegrable_rpow_neg_half.integrable_smul_left_of_hasCompactSupport
          hg.continuous.abs hgc.norm
      refine (((h1.const_mul 2).add (h2.const_mul ((1 / 2) * ‖v‖))).const_mul (1 / 4)).congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, smul_eq_mul]; ring
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ?_) hB (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact (((contDiff_phiD (δn_pos n)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const |>.mul hg.continuous).aestronglyMeasurable
    · rw [fderiv_phiD_apply (δn_pos n), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hq : 0 ≤ (‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ) := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (δn_pos n).le) _
      have hA : (‖x‖ ^ 2 + δn n) ^ (1 / 4 : ℝ) * |fderiv ℝ psiW x v| ≤
          2 * |fderiv ℝ psiW x v| := by
        by_cases hx : ‖x‖ < 1
        · exact mul_le_mul_of_nonneg_right (quarter_le_two hx (δn_pos n).le (δn_le_one n))
            (abs_nonneg _)
        · simp [fderiv_psiW_eq_zero (not_lt.mp hx)]
      have hC : psiW x * (1 / 2) * ((‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ) * |⟪x, v⟫|) ≤
          (1 / 2) * ‖v‖ * ‖x‖ ^ (-1 / 2 : ℝ) := by
        have := neg_threequarter_inner_le x v (δn_pos n)
        have h0 : 0 ≤ (‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ) * |⟪x, v⟫| :=
          mul_nonneg hq (abs_nonneg _)
        nlinarith [psiW_nonneg x, psiW_le_one x, mul_nonneg (psiW_nonneg x) h0]
      have hgx := abs_nonneg (g x)
      calc |(1 / 4 : ℝ) * ((‖x‖ ^ 2 + δn n) ^ (1 / 4 : ℝ) * fderiv ℝ psiW x v +
            psiW x * (1 / 2) * (‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ) * ⟪x, v⟫)| * |g x|
          ≤ (1 / 4 : ℝ) * ((‖x‖ ^ 2 + δn n) ^ (1 / 4 : ℝ) * |fderiv ℝ psiW x v| +
            psiW x * (1 / 2) * ((‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ) * |⟪x, v⟫|)) * |g x| := by
            refine mul_le_mul_of_nonneg_right ?_ hgx
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
              (by norm_num)
            · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (δn_pos n).le) _)]
            · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (psiW_nonneg x),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hq]
              ring_nf; rfl
        _ ≤ (1 / 4 : ℝ) * (2 * |fderiv ℝ psiW x v| * |g x| +
            (1 / 2) * ‖v‖ * (‖x‖ ^ (-1 / 2 : ℝ) * |g x|)) := by
            nlinarith [mul_le_mul_of_nonneg_right hA hgx, mul_le_mul_of_nonneg_right hC hgx]
    · simp only [fderiv_phiD_apply (δn_pos _), inner_dphiW]
      refine Tendsto.mul_const _ (Tendsto.const_mul _ (Tendsto.add
        ((tendsto_quarter x).mul_const _) ?_))
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · exact ((tendsto_neg_threequarter hx).const_mul _).mul_const _
  exact tendsto_nhds_unique (hL.congr hn) hR.neg

theorem hasWeakGrad_betaW : HasWeakGrad betaW dphiW := by
  intro g hg hgc v
  have hg1 : Continuous fun x => fderiv ℝ g x v := continuous_fderiv_apply hg v
  have hg1c : HasCompactSupport fun x => fderiv ℝ g x v := hasCompactSupport_fderiv_apply hgc v
  have h0 := integral_fderiv_apply_eq_zero hg hgc v
  have hφ := hasWeakGrad_phiW g hg hgc v
  have hA : Integrable (fun x => fderiv ℝ g x v) volume := hg1.integrable_of_hasCompactSupport hg1c
  have hB : Integrable (fun x => phiW x * fderiv ℝ g x v) volume :=
    (continuous_phiW.mul hg1).integrable_of_hasCompactSupport hg1c.mul_left
  simp only [betaW, add_mul, one_mul]
  rw [integral_add hA hB, h0, zero_add, hφ]

/-! ### `∇β ∈ L³`, the conductivity bounds, and roughness -/

theorem continuous_gradient_psiW : Continuous (gradient psiW) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
    ((psiW.contDiff (n := 1)).continuous_fderiv (by norm_num))

theorem exists_bound_gradient_psiW : ∃ G, ∀ x, ‖gradient psiW x‖ ≤ G := by
  have hc := (psiW.contDiff (n := 1)).continuous_fderiv (by norm_num)
  obtain ⟨G, hG⟩ := hc.bounded_above_of_compact_support (psiW.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨G, fun x => ?_⟩
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact hG x

theorem measurable_dphiW : Measurable dphiW := by
  have hg := continuous_gradient_psiW.measurable
  have hψ := psiW.continuous.measurable
  unfold dphiW
  fun_prop

theorem dphiW_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : dphiW x = 0 := by
  simp [dphiW, gradient_psiW_eq_zero hx, psiW_eq_zero hx]

theorem dphiW_zero : dphiW 0 = 0 := by simp [dphiW]

theorem norm_dphiW_le {G : ℝ} (hG : ∀ x, ‖gradient psiW x‖ ≤ G) (x : R3) :
    ‖dphiW x‖ ≤ (1 / 4) * (G + 1 / 2) * ‖x‖ ^ (-1 / 2 : ℝ) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [dphiW_zero, norm_zero]; positivity
  by_cases hx1 : 1 ≤ ‖x‖
  · rw [dphiW_eq_zero hx1, norm_zero]; positivity
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hle : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hn (not_le.mp hx1).le (by norm_num)
  have h2 : ‖x‖ ^ (-3 / 2 : ℝ) * ‖x‖ = ‖x‖ ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hn.ne']; norm_num
  have hpos : 0 ≤ ‖x‖ ^ (-1 / 2 : ℝ) := by positivity
  unfold dphiW
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hA : ‖‖x‖ ^ (1 / 2 : ℝ) • gradient psiW x‖ ≤ G * ‖x‖ ^ (-1 / 2 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖x‖ ^ (1 / 2 : ℝ) * ‖gradient psiW x‖ ≤ ‖x‖ ^ (-1 / 2 : ℝ) * G :=
          mul_le_mul hle (hG x) (norm_nonneg _) hpos
      _ = G * ‖x‖ ^ (-1 / 2 : ℝ) := mul_comm _ _
  have hB : ‖(psiW x * (1 / 2) * ‖x‖ ^ (-3 / 2 : ℝ)) • x‖ ≤ (1 / 2) * ‖x‖ ^ (-1 / 2 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := psiW_nonneg x; positivity),
      mul_assoc, h2]
    nlinarith [psiW_le_one x, psiW_nonneg x]
  nlinarith [norm_add_le (‖x‖ ^ (1 / 2 : ℝ) • gradient psiW x)
    ((psiW x * (1 / 2) * ‖x‖ ^ (-3 / 2 : ℝ)) • x)]

theorem memLp_dphiW : MemLp dphiW 3 volume := by
  obtain ⟨G, hG⟩ := exists_bound_gradient_psiW
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set C := (1 / 4) * (G + 1 / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable dphiW volume := measurable_dphiW.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (by norm_num) (by simp)]
  have hball : IntegrableOn (fun x => ‖dphiW x‖ ^ ((3 : ENNReal).toReal)) (ball (0 : R3) 1)
      volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C ^ 3) (α := 3 / 2) (by simp)
      (by simp) (Eventually.of_forall fun x => ?_)
      ((measurable_dphiW.norm.pow_const _).aestronglyMeasurable)
    have h3 : ((3 : ENNReal).toReal) = (3 : ℕ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h3, Real.rpow_natCast]
    have hx := norm_dphiW_le hG x
    have hp : 0 ≤ ‖x‖ ^ (-1 / 2 : ℝ) := by positivity
    calc ‖dphiW x‖ ^ 3 ≤ (C * ‖x‖ ^ (-1 / 2 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hx 3
      _ = C ^ 3 * ‖x‖ ^ (-(3 / 2) : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-1 / 2 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
          norm_num
  refine hball.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [mem_ball_zero_iff, not_lt] at hx
  rw [dphiW_eq_zero hx, norm_zero, Real.zero_rpow (by simp)]

theorem phiW_nonneg (x : R3) : 0 ≤ phiW x := by
  unfold phiW; have := psiW_nonneg x; positivity

theorem phiW_le (x : R3) : phiW x ≤ 1 / 4 := by
  unfold phiW
  by_cases hx : ‖x‖ < 1
  · have h1 : ‖x‖ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx.le (by norm_num)
    have h0 : 0 ≤ ‖x‖ ^ (1 / 2 : ℝ) := by positivity
    nlinarith [psiW_nonneg x, psiW_le_one x, mul_le_mul (psiW_le_one x) h1 h0 zero_le_one]
  · rw [psiW_eq_zero (not_lt.mp hx)]; norm_num

/-- **The rough background is a Haberman `W^{1,3}` conductivity.** -/
theorem betaW_habConductivityW13 : HabConductivityW13 betaW dphiW 1 (5 / 4) 1 where
  meas := (continuous_const.add continuous_phiW).measurable
  meas_grad := measurable_dphiW
  pos := one_pos
  lower := fun x => by unfold betaW; linarith [phiW_nonneg x]
  upper := fun x => by unfold betaW; linarith [phiW_le x]
  out := fun x hx => by simp [betaW, phiW, psiW_eq_zero hx.le]
  out_grad := fun x hx => dphiW_eq_zero hx.le
  grad3 := memLp_dphiW
  weak := hasWeakGrad_betaW

/-- **The background is genuinely rough: it is not Lipschitz.** -/
theorem not_lipschitz_betaW (K : ℝ) : ∃ x y : R3, K * dist x y < |betaW x - betaW y| := by
  set s : ℝ := 1 / (4 * (|K| + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 4 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg K]
  set e : R3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨(s ^ 2) • e, 0, ?_⟩
  have hn : ‖(s ^ 2) • e‖ = s ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hψ : psiW ((s ^ 2) • e) = 1 := psiW_eq_one (by rw [hn]; nlinarith)
  have hsq : (s ^ 2) ^ (1 / 2 : ℝ) = s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
  rw [dist_zero_right, hn]
  have hb0 : betaW 0 = 1 := by simp [betaW, phiW]
  have hbx : betaW ((s ^ 2) • e) = 1 + s / 4 := by
    simp only [betaW, phiW, hψ, hn, hsq, one_mul]
  rw [hbx, hb0, show 1 + s / 4 - 1 = s / 4 by ring, abs_of_pos (by positivity)]
  have hKs : K * s < 1 / 4 := by
    have h1 : K * s ≤ |K| * s := mul_le_mul_of_nonneg_right (le_abs_self K) hs0.le
    have h2 : |K| * s < 1 / 4 := by
      rw [hs, mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg K]
    linarith
  nlinarith

end MathlibExt.Analysis.Scattering.RoughJumpWitness3D
