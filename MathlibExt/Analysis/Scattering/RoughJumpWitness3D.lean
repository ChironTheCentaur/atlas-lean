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

The inclusion is the cap `D = B(0, 9) ∩ {x₀ > 7}` (convex, open, regular, corkscrew at every
boundary point, `closure D` away from `B(0, 3)`), and `γ = β + 1_D` jumps by `≥ 1` across `∂D`.
`rough_jump_calderon_3D_nonvacuous` discharges every hypothesis of the AH97b headline
`rough_jump_calderon_3D` with this data (`L = 20`, `Ω = B(0, 9)`, `R = 1`, `R₁ = 2`, `R₂ = 3`).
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
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.IsakovTopology3D (isPreconnected_shell)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.BackgroundTransfer3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (boxCoordEquiv_inner)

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
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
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
        have hq : 0 ≤ (‖x‖ ^ 2 + δn n) ^ (1 / 4 : ℝ) :=
          Real.rpow_nonneg (add_nonneg (sq_nonneg _) (δn_pos n).le) _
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
      have hq : 0 ≤ (‖x‖ ^ 2 + δn n) ^ (-3 / 4 : ℝ) :=
        Real.rpow_nonneg (add_nonneg (sq_nonneg _) (δn_pos n).le) _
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
            · rw [abs_mul,
                abs_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (δn_pos n).le) _)]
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

/-! ## Section 2: the inclusion and the geometry -/

/-- The inclusion: a cap of the ball `B(0, 9)` cut off by the plane `x₀ = 7`. -/
noncomputable def DW : Set R3 := ball (0 : R3) 9 ∩ {x | 7 < x 0}

/-- The first unit vector. -/
noncomputable def e0 : R3 := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem e0_apply_zero : e0 0 = 1 := by simp [e0]

theorem continuous_coord0 : Continuous fun x : R3 => x 0 :=
  (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous

theorem coord_le_norm (x : R3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

theorem isOpen_DW : IsOpen DW := isOpen_ball.inter (isOpen_lt continuous_const continuous_coord0)

theorem convex_DW : Convex ℝ DW := by
  refine (convex_ball 0 9).inter ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · nlinarith

theorem closure_DW_subset : closure DW ⊆ {x : R3 | 7 ≤ x 0} :=
  closure_minimal (fun x hx => (show (7 : ℝ) ≤ x 0 from le_of_lt hx.2))
    (isClosed_le continuous_const continuous_coord0)

theorem closure_DW_subset_closedBall : closure DW ⊆ closedBall 0 9 :=
  closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall

theorem mem_closure_DW {x : R3} (hx : ‖x‖ < 9) (h7 : 7 ≤ x 0) : x ∈ closure DW := by
  have ht : Tendsto (fun t : ℝ => x + t • e0) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => x + t • e0) (𝓝 0) (𝓝 (x + (0 : ℝ) • e0)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • e0 ∈ ball (0 : R3) 9 :=
    ht.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))
  filter_upwards [hb, self_mem_nhdsWithin] with t h1 h2
  refine ⟨h1, ?_⟩
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, e0_apply_zero, smul_eq_mul,
    mul_one]
  linarith [mem_Ioi.mp h2]

theorem coord_lt_of_not_mem {x : R3} (hx : ‖x‖ < 9) (hD : x ∉ closure DW) : x 0 < 7 := by
  by_contra h; exact hD (mem_closure_DW hx (not_lt.mp h))

/-- A point well inside the cap. -/
theorem ball_subset_DW : ball ((8 : ℝ) • e0) (1 / 2) ⊆ DW := by
  intro y hy
  rw [mem_ball] at hy
  have h1 : ‖y‖ ≤ ‖(8 : ℝ) • e0‖ + dist y ((8 : ℝ) • e0) := by
    have := norm_le_norm_add_norm_sub' y ((8 : ℝ) • e0)
    rwa [dist_eq_norm]
  have h8 : ‖(8 : ℝ) • e0‖ = 8 := by rw [norm_smul, norm_e0]; norm_num
  have h2 := coord_le_norm (y - (8 : ℝ) • e0) 0
  rw [← dist_eq_norm] at h2
  simp only [PiLp.sub_apply, PiLp.smul_apply, e0_apply_zero, smul_eq_mul, mul_one] at h2
  refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
  change 7 < y 0
  linarith [neg_abs_le (y 0 - 8)]

theorem interior_DW : interior DW = DW := isOpen_DW.interior_eq

theorem regular_DW : interior (closure DW) = DW := by
  rw [convex_DW.interior_closure_eq_interior_of_nonempty_interior, interior_DW]
  rw [interior_DW]
  exact ⟨(8 : ℝ) • e0, ball_subset_DW (mem_ball_self (by norm_num))⟩

/-- **Corkscrew for a convex open set** containing `B(z₀, ρ)`, with every closure point at
distance `≤ M` from `z₀`. -/
theorem isCorkscrewAt_of_convex {D : Set R3} (hc : Convex ℝ D) (ho : IsOpen D) {z₀ : R3}
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M) (hball : ball z₀ ρ ⊆ D) {x₀ : R3}
    (hx₀ : x₀ ∈ closure D) (hd : dist z₀ x₀ ≤ M) : IsCorkscrewAt D x₀ (ρ / M) M := by
  refine ⟨div_pos hρ hM, hM, fun s hs hsM => ?_⟩
  set l := s / M with hl
  have hl0 : 0 < l := div_pos hs hM
  have hl1 : l ≤ 1 := (div_le_one hM).mpr hsM
  refine ⟨x₀ + l • (z₀ - x₀), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl0,
      ← dist_eq_norm]
    calc l * dist z₀ x₀ ≤ l * M := mul_le_mul_of_nonneg_left hd hl0.le
      _ = s := by rw [hl]; field_simp
  · intro y hy
    rw [mem_ball] at hy
    have hκ : ρ / M * s = l * ρ := by rw [hl]; ring
    rw [hκ] at hy
    set w := x₀ + l⁻¹ • (y - x₀) with hw
    have hwz : w ∈ D := by
      apply hball
      rw [mem_ball, dist_eq_norm]
      have : w - z₀ = l⁻¹ • (y - (x₀ + l • (z₀ - x₀))) := by
        simp only [hw, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
        abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl0), ← dist_eq_norm]
      calc l⁻¹ * dist y (x₀ + l • (z₀ - x₀)) < l⁻¹ * (l * ρ) :=
            mul_lt_mul_of_pos_left hy (inv_pos.mpr hl0)
        _ = ρ := by field_simp
    have hy' : y = (1 - l) • x₀ + l • w := by
      simp only [hw, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul, sub_smul]
      abel
    rcases hl1.eq_or_lt with h1 | h1
    · rw [hy', h1]; simpa using hwz
    · have hseg := hc.openSegment_closure_interior_subset_interior hx₀
        (by rwa [ho.interior_eq])
      rw [ho.interior_eq] at hseg
      exact hseg ⟨1 - l, l, by linarith, hl0, by ring, hy'.symm⟩

theorem isCorkscrewAt_DW {x₀ : R3} (hx₀ : x₀ ∈ frontier DW) :
    ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt DW x₀ κ r₀ := by
  have hcl : x₀ ∈ closure DW := frontier_subset_closure hx₀
  have hn : ‖x₀‖ ≤ 9 := mem_closedBall_zero_iff.mp (closure_DW_subset_closedBall hcl)
  have hd : dist ((8 : ℝ) • e0) x₀ ≤ 18 := by
    rw [dist_eq_norm]
    calc ‖(8 : ℝ) • e0 - x₀‖ ≤ ‖(8 : ℝ) • e0‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ 18 := by rw [norm_smul, norm_e0]; norm_num; linarith
  exact ⟨1 / 2 / 18, 18, by norm_num, isCorkscrewAt_of_convex convex_DW isOpen_DW
    (by norm_num) (by norm_num) ball_subset_DW hcl hd⟩

theorem disjoint_closure_DW : Disjoint (closure DW) (ball (0 : R3) 3) := by
  refine disjoint_left.mpr fun x hx hb => ?_
  have h1 := closure_DW_subset hx
  have h2 := coord_le_norm x 0
  rw [mem_ball_zero_iff] at hb
  simp only [mem_ofPred_eq] at h1
  linarith [le_abs_self (x 0)]

/-! ### A radial preconnectedness lemma -/

/-- A set containing the shell `r₁ < ‖x‖ < r₂` and closed under radial shrinking down to radius
`r₁` is preconnected. -/
theorem isPreconnected_of_radial {S : Set R3} {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ < r₂)
    (hshell : ball 0 r₂ \ closedBall 0 r₁ ⊆ S)
    (hpos : ∀ y ∈ S, r₁ < ‖y‖)
    (hdown : ∀ y ∈ S, ∀ t : ℝ, t ≤ 1 → r₁ < t * ‖y‖ → t • y ∈ S) : IsPreconnected S := by
  set m := (r₁ + r₂) / 2 with hm
  have hmem : ∀ z : R3, ‖z‖ = m → z ∈ ball (0 : R3) r₂ \ closedBall 0 r₁ := fun z hz =>
    ⟨mem_ball_zero_iff.mpr (by rw [hz]; linarith), fun h => by
      have := mem_closedBall_zero_iff.mp h; rw [hz] at this; linarith⟩
  have hb : ‖m • e0‖ = m := by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine isPreconnected_of_forall (m • e0) fun y hy => ?_
  by_cases hyr : ‖y‖ < r₂
  · refine ⟨_, hshell, hmem _ hb, ⟨mem_ball_zero_iff.mpr hyr, fun h => ?_⟩,
      isPreconnected_shell h0⟩
    linarith [mem_closedBall_zero_iff.mp h, hpos y hy]
  · have hy0 : 0 < ‖y‖ := by linarith
    set t₀ := m / ‖y‖ with ht₀
    have ht₀1 : t₀ ≤ 1 := (div_le_one hy0).mpr (by linarith)
    have hnorm : ‖t₀ • y‖ = m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hy0.le),
        div_mul_cancel₀ _ hy0.ne']
    refine ⟨(ball 0 r₂ \ closedBall 0 r₁) ∪ (fun t : ℝ => t • y) '' Icc t₀ 1,
      union_subset hshell ?_, Or.inl (hmem _ hb), Or.inr ⟨1, ⟨ht₀1, le_rfl⟩, one_smul _ _⟩,
      (isPreconnected_shell h0).union (t₀ • y) (hmem _ hnorm) ⟨t₀, ⟨le_rfl, ht₀1⟩, rfl⟩
        (isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn)⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine hdown y hy t ht2 ?_
    have : t₀ * ‖y‖ = m := by rw [ht₀, div_mul_cancel₀ _ hy0.ne']
    nlinarith


/-! ### Connectivity of the exterior -/

theorem smul_coord_lt {y : R3} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hy : y 0 < 7) :
    (t • y) 0 < 7 := by
  simp only [PiLp.smul_apply, smul_eq_mul]
  rcases le_or_gt 0 (y 0) with h | h
  · nlinarith
  · nlinarith

theorem pos_of_lt_mul {t a : ℝ} (ha : 0 ≤ a) (h : 2 < t * a) : 0 < t := by
  by_contra h'; have h' : t ≤ 0 := not_lt.mp h'; nlinarith

theorem norm_smul_of_pos {y : R3} {t : ℝ} (ht : 0 < t) : ‖t • y‖ = t * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]

theorem not_mem_closure_DW_of_coord {x : R3} (h : x 0 < 7) : x ∉ closure DW := fun hx =>
  absurd (closure_DW_subset hx) (by simp only [mem_ofPred_eq, not_le]; exact h)

theorem isPreconnected_exterior :
    IsPreconnected (ball (0 : R3) 9 \ (closure DW ∪ closedBall 0 2)) := by
  refine isPreconnected_of_radial (r₁ := 2) (r₂ := 3) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rintro x ⟨hx3, hx2⟩
    have hx3' := mem_ball_zero_iff.mp hx3
    refine ⟨mem_ball_zero_iff.mpr (by linarith), fun h => h.elim (fun h => ?_) hx2⟩
    exact disjoint_left.mp disjoint_closure_DW h hx3
  · rintro y ⟨-, hy⟩
    by_contra h; exact hy (Or.inr (mem_closedBall_zero_iff.mpr (not_lt.mp h)))
  · rintro y ⟨hy9, hy⟩ t ht1 ht2
    have hy9' := mem_ball_zero_iff.mp hy9
    have ht0 := pos_of_lt_mul (norm_nonneg y) ht2
    have hn := norm_smul_of_pos (y := y) ht0
    have hy7 : y 0 < 7 := coord_lt_of_not_mem hy9' fun h => hy (Or.inl h)
    refine ⟨mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg y]), fun h => h.elim
      (not_mem_closure_DW_of_coord (smul_coord_lt ht0 ht1 hy7)) fun h => ?_⟩
    have := mem_closedBall_zero_iff.mp h; linarith

/-- The far region `{‖x‖ > 2, x₀ < 7}`: avoids the inclusion and the ball, reaches outside
every box. -/
def WW : Set R3 := {x | 2 < ‖x‖ ∧ x 0 < 7}

theorem isPreconnected_WW : IsPreconnected WW := by
  refine isPreconnected_of_radial (r₁ := 2) (r₂ := 3) (by norm_num) (by norm_num) ?_
    (fun y hy => hy.1) ?_
  · rintro x ⟨hx3, hx2⟩
    have hx3' := mem_ball_zero_iff.mp hx3
    have hx2' : 2 < ‖x‖ := by
      by_contra h; exact hx2 (mem_closedBall_zero_iff.mpr (not_lt.mp h))
    refine ⟨hx2', ?_⟩
    linarith [coord_le_norm x 0, le_abs_self (x 0)]
  · rintro y ⟨-, hy⟩ t ht1 ht2
    have ht0 := pos_of_lt_mul (norm_nonneg y) ht2
    exact ⟨by rw [norm_smul_of_pos ht0]; exact ht2, smul_coord_lt ht0 ht1 hy⟩

theorem WW_subset_compl : WW ⊆ (closure DW ∪ closure DW ∪ closedBall 0 2)ᶜ := by
  rintro x ⟨hx2, hx7⟩ h
  rcases h with (h | h) | h
  · exact not_mem_closure_DW_of_coord hx7 h
  · exact not_mem_closure_DW_of_coord hx7 h
  · have := mem_closedBall_zero_iff.mp h; linarith

/-- The point `p = (5/2) e₀` between the two radii. -/
noncomputable def pW : R3 := (5 / 2 : ℝ) • e0

theorem norm_pW : ‖pW‖ = 5 / 2 := by
  rw [pW, norm_smul, norm_e0]; norm_num

theorem pW_mem_WW : pW ∈ WW := by
  refine ⟨by rw [norm_pW]; norm_num, ?_⟩
  simp [pW, e0_apply_zero]; norm_num

theorem WW_subset_coreRegion : WW ⊆ coreRegion DW DW 2 pW :=
  isPreconnected_WW.subset_connectedComponentIn pW_mem_WW WW_subset_compl

theorem inner_b3 (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem far_not_mem_closedBox3 : (-20 : ℝ) • e0 ∉ closedBox3 20 := by
  rintro ⟨c, hc, he⟩
  have h := boxCoordEquiv_inner b3 c 0
  rw [he, inner_b3] at h
  have := (hc 0 (mem_univ _)).1
  simp only [PiLp.smul_apply, e0_apply_zero, smul_eq_mul] at h
  linarith

theorem coreRegion_witness_nonempty : (coreRegion DW DW 2 pW \ closedBox3 20).Nonempty := by
  refine ⟨(-20 : ℝ) • e0, WW_subset_coreRegion ⟨?_, ?_⟩, far_not_mem_closedBox3⟩
  · rw [norm_smul, norm_e0]; norm_num
  · simp [e0_apply_zero]; norm_num

theorem ball9_subset_box : ball (0 : R3) 9 ⊆ boxSetND b3 20 := by
  intro x hx j
  rw [inner_b3]
  have h1 := mem_ball_zero_iff.mp hx
  have h2 := coord_le_norm x j
  rw [abs_le] at h2
  constructor <;> [linarith; linarith]

/-! ## Section 3: the fused theorem is non-vacuous -/

/-- The conductivity of the witness: the rough background plus a unit jump on the cap. -/
noncomputable def gammaW (x : R3) : ℝ := betaW x + DW.indicator (fun _ => (1 : ℝ)) x

theorem measurable_gammaW : Measurable gammaW :=
  (continuous_const.add continuous_phiW).measurable.add
    (measurable_const.indicator isOpen_DW.measurableSet)

theorem gammaW_bounds (x : R3) : 1 ≤ gammaW x ∧ gammaW x ≤ 3 := by
  have h1 := phiW_nonneg x
  have h2 := phiW_le x
  have h3 : DW.indicator (fun _ => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ DW <;> simp [hx]
  unfold gammaW betaW
  constructor <;> linarith [h3.1, h3.2]

theorem gammaW_eq_betaW {x : R3} (hx : x ∉ DW) : gammaW x = betaW x := by
  simp [gammaW, hx]

theorem gammaW_jump {x : R3} (hx : x ∈ DW) : 1 ≤ 1 * (gammaW x - 1) := by
  have := phiW_nonneg x
  simp only [gammaW, betaW, indicator_of_mem hx]; linarith

theorem elliptic_gammaW : IsMeasurableAnisoElliptic 20 1 3 (isoMat3 gammaW) :=
  isMeasurableAnisoElliptic_isoMat3 measurable_gammaW.aestronglyMeasurable
    (Eventually.of_forall gammaW_bounds)

/-- **The AH97b headline is non-vacuous.** Every hypothesis of `rough_jump_calderon_3D` holds
for the rough, non-Lipschitz `W^{1,3}` background `β = 1 + ψ |x|^{1/2} / 4` (see
`betaW_habConductivityW13`, `not_lipschitz_betaW`) together with the genuine jump inclusion
`D = B(0,9) ∩ {x₀ > 7}` and `γ = β + 1_D`, on `Ω = B(0,9)` inside the cube of side `20`. -/
theorem rough_jump_calderon_3D_nonvacuous : DW = DW ∧ betaW =ᵐ[volume] betaW :=
  rough_jump_calderon_3D (L := 20) (c_min := 1) (C_max := 3) (R₁ := 2) (R₂ := 3)
    (by norm_num) (by norm_num) measurable_gammaW measurable_gammaW gammaW_bounds gammaW_bounds
    elliptic_gammaW elliptic_gammaW betaW_habConductivityW13 betaW_habConductivityW13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Ω := ball 0 9) (p := pW)
    isOpen_ball ball9_subset_box inter_subset_left inter_subset_left
    (ball_subset_ball (by norm_num)) isOpen_DW.measurableSet isOpen_DW.measurableSet
    regular_DW regular_DW disjoint_closure_DW disjoint_closure_DW isPreconnected_exterior
    isPreconnected_exterior (by rw [norm_pW]; norm_num) (by rw [norm_pW]; norm_num)
    (fun _ hx => gammaW_eq_betaW hx) (fun _ hx => gammaW_eq_betaW hx)
    (fun _ _ => ⟨1, one_pos, 1, one_pos, 1, Or.inl rfl, fun _ hx => gammaW_jump hx.1⟩)
    (fun _ _ => ⟨1, one_pos, 1, one_pos, 1, Or.inl rfl, fun _ hx => gammaW_jump hx.1⟩)
    (fun _ hx => isCorkscrewAt_DW hx) (fun _ hx => isCorkscrewAt_DW hx)
    coreRegion_witness_nonempty
    (hasEqualWeakH1MeasurableAnisoDtN_refl (by norm_num) (by norm_num) elliptic_gammaW)

end MathlibExt.Analysis.Scattering.RoughJumpWitness3D
