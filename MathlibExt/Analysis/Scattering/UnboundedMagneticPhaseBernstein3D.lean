/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# MS3d-P0: Bernstein in `L¹` for a dilated Schwartz kernel (kill test of the phase rung)

For a Schwartz kernel `κ` and `N > 0`, `dil N κ z = N³ κ (N z)`. Then:

* `integral_norm_dil`: `∫ ‖dil N κ‖ = ∫ ‖κ‖` (the `L¹` norm does not depend on `N`);
* `fderiv_convK_apply`: a derivative of `convK K f` falls on `K`, for `K` `C¹` with `K`, `DK`
  bounded and `f ∈ L¹`;
* `fderiv_convK_dil_apply` (**Bernstein**): `∂_v (dil N κ ∗ f) = N · (dil N (∂_v κ) ∗ f)`.

So each derivative of `P_{≤N} f` costs exactly one factor `N`, with a kernel whose `L¹` norm is
independent of `N`; iterating gives `∇²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter
open scoped ENNReal LineDeriv SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

theorem convK_eq_sub (K f : R3 → ℂ) (a : R3) : convK K f a = ∫ y, f y • K (a - y) := by
  have h := integral_sub_left_eq_self (fun z => K z * f (a - z)) (volume : Measure R3) a
  simp only [sub_sub_cancel] at h
  rw [convK, ← h]
  congr 1; funext y; rw [smul_eq_mul, mul_comm]

theorem hasFDerivAt_convK {K f : R3 → ℂ} (hK : ContDiff ℝ 1 K) {B0 B1 : ℝ}
    (hK0 : ∀ x, ‖K x‖ ≤ B0) (hK1 : ∀ x, ‖fderiv ℝ K x‖ ≤ B1) (hf : Integrable f) (a : R3) :
    HasFDerivAt (convK K f) (∫ y, f y • fderiv ℝ K (a - y)) a := by
  have he : convK K f = fun x => ∫ y, f y • K (x - y) := funext (convK_eq_sub K f)
  rw [he]
  have hKd : Differentiable ℝ K := hK.differentiable (by norm_num)
  have hKc : Continuous K := hK.continuous
  have hK'c : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by norm_num)
  have hmeas : ∀ x : R3, AEStronglyMeasurable (fun y => f y • K (x - y)) volume := fun x =>
    hf.aestronglyMeasurable.smul
      (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x y => f y • fderiv ℝ K (x - y)) (bound := fun y => B1 * ‖f y‖)
    (s := univ) univ_mem (Eventually.of_forall hmeas) ?_ ?_ ?_ (hf.norm.const_mul B1) ?_
  · refine Integrable.mono' (hf.norm.const_mul B0) (hmeas a) (Eventually.of_forall fun y => ?_)
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hK0 _) (norm_nonneg _)
  · exact hf.aestronglyMeasurable.smul
      (hK'c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y x _ => ?_
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hK1 _) (norm_nonneg _)
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 : HasFDerivAt (fun x => K (x - y)) (fderiv ℝ K (x - y)) x := by
      have := (hKd (x - y)).hasFDerivAt.comp x (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) y)
      rwa [ContinuousLinearMap.comp_id] at this
    exact h1.const_smul (f y)

theorem fderiv_convK_apply {K f : R3 → ℂ} (hK : ContDiff ℝ 1 K) {B0 B1 : ℝ}
    (hK0 : ∀ x, ‖K x‖ ≤ B0) (hK1 : ∀ x, ‖fderiv ℝ K x‖ ≤ B1) (hf : Integrable f) (a v : R3) :
    fderiv ℝ (convK K f) a v = convK (fun z => fderiv ℝ K z v) f a := by
  have hK'c : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by norm_num)
  have hint : Integrable (fun y => f y • fderiv ℝ K (a - y)) := by
    refine Integrable.mono' (hf.norm.const_mul B1)
      (hf.aestronglyMeasurable.smul
        (hK'c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hK1 _) (norm_nonneg _)
  rw [(hasFDerivAt_convK hK hK0 hK1 hf a).fderiv, ContinuousLinearMap.integral_apply hint,
    convK_eq_sub]
  rfl

/-- `dil N κ z = N³ κ (N z)`. -/
def dil (N : ℝ) (κ : R3 → ℂ) (z : R3) : ℂ := (N ^ 3) • κ (N • z)

theorem integral_norm_dil (κ : R3 → ℂ) {N : ℝ} (hN : 0 < N) :
    ∫ z, ‖dil N κ z‖ = ∫ z, ‖κ z‖ := by
  simp only [dil, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hN 3)]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun z => ‖κ z‖) N,
    finrank_euclideanSpace_fin,
    smul_eq_mul, abs_of_pos (inv_pos.2 (pow_pos hN 3)), ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hN 3).ne', one_mul]

theorem hasFDerivAt_dil {κ : R3 → ℂ} (hκ : Differentiable ℝ κ) (N : ℝ) (z : R3) :
    HasFDerivAt (dil N κ)
      ((N ^ 3) • (fderiv ℝ κ (N • z)).comp (N • ContinuousLinearMap.id ℝ R3)) z := by
  have h1 : HasFDerivAt (fun z : R3 => N • z) (N • ContinuousLinearMap.id ℝ R3) z :=
    (hasFDerivAt_id z).const_smul N
  exact ((hκ (N • z)).hasFDerivAt.comp z h1).const_smul (N ^ 3)

theorem fderiv_dil_apply {κ : R3 → ℂ} (hκ : Differentiable ℝ κ) (N : ℝ) (z v : R3) :
    fderiv ℝ (dil N κ) z v = N • dil N (fun x => fderiv ℝ κ x v) z := by
  rw [(hasFDerivAt_dil hκ N z).fderiv]
  simp only [dil, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rw [smul_comm]

theorem norm_fderiv_dil_le {κ : R3 → ℂ} (hκ : Differentiable ℝ κ) {N B : ℝ} (hN : 0 < N)
    (hB : ∀ x, ‖fderiv ℝ κ x‖ ≤ B) (z : R3) : ‖fderiv ℝ (dil N κ) z‖ ≤ N ^ 3 * (B * N) := by
  rw [(hasFDerivAt_dil hκ N z).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hN 3)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hN 3).le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  exact (mul_le_of_le_one_right hN.le ContinuousLinearMap.norm_id_le)

theorem norm_dil_le {κ : R3 → ℂ} {N B : ℝ} (hN : 0 < N) (hB : ∀ x, ‖κ x‖ ≤ B) (z : R3) :
    ‖dil N κ z‖ ≤ N ^ 3 * B := by
  rw [dil, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hN 3)]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_pos hN 3).le

theorem contDiff_dil {κ : R3 → ℂ} (hκ : ContDiff ℝ 1 κ) (N : ℝ) : ContDiff ℝ 1 (dil N κ) :=
  (hκ.comp (contDiff_const_smul N)).const_smul (N ^ 3)

/-- **Bernstein, one derivative.** For a Schwartz kernel `κ`, `N > 0`, `f ∈ L¹`:
`∂_v (dil N κ ∗ f) = N · (dil N (∂_v κ) ∗ f)`. -/
theorem fderiv_convK_dil_apply (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (a v : R3) :
    fderiv ℝ (convK (dil N κ) f) a v = N * convK (dil N ⇑(∂_{v} κ : 𝓢(R3, ℂ))) f a := by
  have hκ1 : ContDiff ℝ 1 (κ : R3 → ℂ) := κ.smooth 1
  have hB0 : ∀ x, ‖κ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 κ := fun x => κ.norm_le_seminorm ℝ x
  have hB1 : ∀ x, ‖fderiv ℝ (κ : R3 → ℂ) x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ R3 ℂ κ) := fun x => by
    rw [← SchwartzMap.fderivCLM_apply ℝ]; exact SchwartzMap.norm_le_seminorm ℝ _ x
  rw [fderiv_convK_apply (contDiff_dil hκ1 N) (norm_dil_le hN hB0)
    (norm_fderiv_dil_le κ.differentiable hN hB1) hf a v]
  simp only [convK]
  rw [← integral_const_mul]
  congr 1; funext z
  rw [fderiv_dil_apply κ.differentiable N z v]
  simp only [dil, SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul]
  push_cast; ring

/-- The Bernstein kernel's `L¹` norm is independent of `N`. -/
theorem integral_norm_dil_lineDeriv (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) (v : R3) :
    ∫ z, ‖dil N ⇑(∂_{v} κ : 𝓢(R3, ℂ)) z‖ = ∫ z, ‖(∂_{v} κ : 𝓢(R3, ℂ)) z‖ :=
  integral_norm_dil _ hN

theorem lintegral_enorm_dil (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) :
    ∫⁻ z, ‖dil N κ z‖ₑ = ENNReal.ofReal (∫ z, ‖κ z‖) := by
  have hi : Integrable (dil N κ) := ((κ.integrable).comp_smul hN.ne').smul (N ^ 3)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, integral_norm_dil _ hN]

theorem slobD_const_mul (σ : ℝ) (c : ℂ) (g : R3 → ℂ) :
    slobD σ (fun a => c * g a) = ‖c‖ₑ ^ (3 : ℝ) * slobD σ g := by
  have hc : ‖c‖ₑ ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
  simp only [slobD, ← mul_sub, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc]
  rw [← lintegral_const_mul' _ _ hc]
  congr 1; funext a; rw [lintegral_const_mul' _ _ hc]

theorem continuous_dil (κ : 𝓢(R3, ℂ)) (N : ℝ) : Continuous (dil N κ) := by
  show Continuous fun z => (N ^ 3 : ℝ) • κ (N • z)
  exact (continuous_const (y := (N ^ 3 : ℝ))).smul (κ.continuous.comp (continuous_const_smul N))

theorem integrable_dil_mul (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (a : R3) : Integrable (fun z => dil N κ z * f (a - z)) :=
  (hf.comp_sub_left a).bdd_mul
    (continuous_dil κ N).aestronglyMeasurable
    (Eventually.of_forall (norm_dil_le hN (fun x => κ.norm_le_seminorm ℝ x)))

theorem measurable_dil (κ : 𝓢(R3, ℂ)) (N : ℝ) : Measurable (dil N κ) :=
  (continuous_dil κ N).measurable

/-- **Bernstein in the Slobodeckij integral.** One derivative of `dil N κ ∗ f` costs `N³` in
`slobD` (i.e. `N` in `slobNorm`), with the `N`-independent constant `‖∂_v κ‖₁³`. -/
theorem slobD_fderiv_convK_dil_le (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) (σ : ℝ) (v : R3) :
    slobD σ (fun a => fderiv ℝ (convK (dil N κ) f) a v) ≤
      ENNReal.ofReal N ^ (3 : ℝ) *
        (ENNReal.ofReal (∫ z, ‖(∂_{v} κ : 𝓢(R3, ℂ)) z‖) ^ (3 : ℝ) * slobD σ f) := by
  have he : (fun a => fderiv ℝ (convK (dil N κ) f) a v) =
      fun a => (N : ℂ) * convK (dil N ⇑(∂_{v} κ : 𝓢(R3, ℂ))) f a :=
    funext fun a => fderiv_convK_dil_apply κ hN hf a v
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
  rw [he, slobD_const_mul, hn, ← lintegral_enorm_dil _ hN]
  exact mul_le_mul' le_rfl (slobD_convK_le (measurable_dil _ N) hfm σ
    (integrable_dil_mul _ hN hf))

/-- **Bernstein in `L³`.** -/
theorem lintegral_fderiv_convK_dil_le (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) (v : R3) :
    ∫⁻ a, ‖fderiv ℝ (convK (dil N κ) f) a v‖ₑ ^ (3 : ℝ) ≤
      ENNReal.ofReal N ^ (3 : ℝ) *
        (ENNReal.ofReal (∫ z, ‖(∂_{v} κ : 𝓢(R3, ℂ)) z‖) ^ (3 : ℝ) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) := by
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
  simp only [fderiv_convK_dil_apply κ hN hf, eNorm_mul, hn,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
    ← lintegral_enorm_dil _ hN]
  exact mul_le_mul' le_rfl (lintegral_convK_rpow_le (measurable_dil _ N) hfm)

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
