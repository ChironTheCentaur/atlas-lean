/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
public import MathlibExt.Analysis.Scattering.WeakGradZeroR3
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Gradients of the mollified family (RC1 rung R3c, part 3b-2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2 / (3.5): for `h` with weak
gradient `a` (`HasWeakGrad h a`, `a ∈ L²`) and `H_T = ρ_T ⋆ h`:

* `fderiv_molH_apply`: `∂_e H_T = ρ_T ⋆ ⟪a, e⟫` (the derivative moves onto `h` weakly);
* `tendsto_integral_sq_fderiv_molH_sub`: `‖∂_e H_T - ⟪a, e⟫‖₂ → 0`;
* `ae_inner_eq_zero_of_far`: `⟪a, e⟫ = 0` a.e. where `‖x‖ > R + 1` if `h = 0` off `B_R`;
* `ae_tendsto_molH`: `H_T → h` a.e. (Lebesgue differentiation);
* `abs_molH_le`: `|H_T| ≤ B` when `|h| ≤ B`;
* `fderiv_molChi_apply`, `coefR_exp`, `coefG_exp`, `coefV_exp`: with `γ = e^{2h}` and
  `χ_T = e^{-H_T}`, `r_T = e^{2(h - H_T)} - 1`, `G_{T,m} = e^{2(h - H_T)} ∂_m H_T` and
  `V_T = e^{2(h - H_T)} ∑ₘ (∂_m H_T)²` (the chain rule `G_T + ½∇r_T = a_T ∇h` of the paper).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12MollifiedGrad3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ContDiff

open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the derivative of `H_T` -/

lemma hasFDerivAt_comp_sub_left {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (x t : R3) :
    HasFDerivAt (fun s => u (x - s)) (-(fderiv ℝ u (x - t))) t := by
  have h := ((hu.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  refine h.congr_fderiv ?_
  ext1 v
  simp

open ContinuousLinearMap in
/-- `∂_e (ρ_T ⋆ h) = (∂_e ρ_T) ⋆ h`. -/
theorem fderiv_molH_eq_kernel (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) (x e : R3) :
    fderiv ℝ (molH T h) x e = ∫ t, fderiv ℝ (molKer T) t e * h (x - t) := by
  have hk1 : ContDiff ℝ 1 (molKer T) := contDiff_molKer T
  have hd := (hasCompactSupport_molKer T).hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk1 hh x
  rw [molH, hd.fderiv]
  have hex := ((hasCompactSupport_molKer T).fderiv ℝ).convolutionExists_left
    ((lsmul ℝ ℝ).precompL R3) (hk1.continuous_fderiv one_ne_zero) hh x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

/-- **The derivative moves onto `h` weakly**: `∂_e H_T = ρ_T ⋆ ⟪a, e⟫`. -/
theorem fderiv_molH_apply (T : ℝ) {h : R3 → ℝ} {a : R3 → R3} (hh : LocallyIntegrable h)
    (hw : HasWeakGrad h a) (x e : R3) :
    fderiv ℝ (molH T h) x e = molH T (fun y => inner ℝ (a y) e) x := by
  rw [fderiv_molH_eq_kernel T hh, molH_apply]
  -- the test function `y ↦ ρ_T (x - y)`
  set g : R3 → ℝ := fun y => molKer T (x - y) with hg
  have hgs : ContDiff ℝ ∞ g := (contDiff_molKer T).comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall x (molEps T)) fun y hy => ?_
    apply molKer_eq_zero_of_le
    rw [mem_closedBall, not_le] at hy
    rw [← dist_eq_norm, dist_comm]
    exact hy.le
  have hgd : ∀ y, fderiv ℝ g y e = -fderiv ℝ (molKer T) (x - y) e := by
    intro y
    rw [(hasFDerivAt_comp_sub_left (contDiff_molKer T) x y).fderiv]
    rfl
  have hwg := hw g hgs hgc e
  simp only [hgd, mul_neg, integral_neg, neg_inj] at hwg
  -- change variables `t = x - y` on both sides
  have e1 : ∫ t, fderiv ℝ (molKer T) t e * h (x - t) =
      ∫ y, fderiv ℝ (molKer T) (x - y) e * h y := by
    rw [← integral_sub_left_eq_self (fun t => fderiv ℝ (molKer T) t e * h (x - t)) volume x]
    simp only [sub_sub_cancel]
  have e2 : ∫ t, molKer T t * inner ℝ (a (x - t)) e =
      ∫ y, molKer T (x - y) * inner ℝ (a y) e := by
    rw [← integral_sub_left_eq_self (fun t => molKer T t * inner ℝ (a (x - t)) e) volume x]
    simp only [sub_sub_cancel]
  rw [e1, e2]
  calc ∫ y, fderiv ℝ (molKer T) (x - y) e * h y
      = ∫ y, h y * fderiv ℝ (molKer T) (x - y) e := by simp only [mul_comm]
    _ = ∫ y, inner ℝ (a y) e * g y := hwg
    _ = ∫ y, molKer T (x - y) * inner ℝ (a y) e := by simp only [hg, mul_comm]

/-- **`L²` convergence of the gradient**: `‖∂_e H_T - ⟪a, e⟫‖₂ → 0`. -/
theorem tendsto_integral_sq_fderiv_molH_sub {h : R3 → ℝ} {a : R3 → R3}
    (hh : LocallyIntegrable h) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (e : R3) :
    Tendsto (fun T => ∫ x, ‖fderiv ℝ (molH T h) x e - inner ℝ (a x) e‖ ^ 2) atTop (𝓝 0) := by
  simp only [fderiv_molH_apply _ hh hw]
  exact tendsto_integral_sq_molH_sub (ha.inner_const e)

/-- **The weak gradient vanishes off the support**: `⟪a, e⟫ = 0` a.e. on `‖x‖ > R + 1`. -/
theorem ae_inner_eq_zero_of_far {h : R3 → ℝ} {a : R3 → R3} {R : ℝ}
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hh : LocallyIntegrable h) (hw : HasWeakGrad h a)
    (ha : MemLp a 2 volume) (e : R3) :
    ∀ᵐ x, R + 1 < ‖x‖ → inner ℝ (a x) e = 0 := by
  set S : Set R3 := {x | R + 1 < ‖x‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  set f : R3 → ℝ := fun y => inner ℝ (a y) e
  have hf2 : MemLp f 2 volume := ha.inner_const e
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) := hf2.norm.integrable_sq
  -- `∫_S f² ≤ ∫ (∂_e H_T - f)²` for every `T`
  have hle : ∀ T, ∫ x in S, ‖f x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ (molH T h) x e - f x‖ ^ 2 := by
    intro T
    have hz : ∀ x ∈ S, ‖f x‖ ^ 2 = ‖fderiv ℝ (molH T h) x e - f x‖ ^ 2 := by
      intro x hx
      have hx' : R + molEps T < ‖x‖ := by
        have : molEps T ≤ 1 := by
          unfold molEps
          exact inv_le_one_of_one_le₀ (le_max_right T 1)
        exact lt_of_le_of_lt (by linarith) hx
      have h0 : fderiv ℝ (molH T h) x = 0 := by
        rw [(molH_eventually_zero_of_far T hR hx').fderiv_eq]
        exact fderiv_const_apply 0
      rw [h0, zero_apply, zero_sub, norm_neg]
    have hint : Integrable (fun x => ‖fderiv ℝ (molH T h) x e - f x‖ ^ 2) := by
      simp only [fderiv_molH_apply T hh hw]
      exact (((memLp_molH_and_integral_sq_le T hf2).1).sub hf2).norm.integrable_sq
    rw [setIntegral_congr_fun hS hz]
    exact setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  have h0 : ∫ x in S, ‖f x‖ ^ 2 ≤ 0 :=
    ge_of_tendsto (tendsto_integral_sq_fderiv_molH_sub hh hw ha e) (Eventually.of_forall hle)
  have heq : ∫ x in S, ‖f x‖ ^ 2 = 0 :=
    le_antisymm h0 (setIntegral_nonneg hS fun _ _ => sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hfi.integrableOn).mp heq
  rw [EventuallyEq, ae_restrict_iff' hS] at hae
  filter_upwards [hae] with x hx hxS
  have := hx hxS
  simpa [f] using this

/-! ## Section 2: pointwise behaviour of `H_T` -/

/-- **`H_T → h` almost everywhere** (Lebesgue differentiation, `rOut = 2 rIn`). -/
theorem ae_tendsto_molH {h : R3 → ℝ} (hh : LocallyIntegrable h) :
    ∀ᵐ x, Tendsto (fun T => molH T h x) atTop (𝓝 (h x)) := by
  have hr : Tendsto (fun T => (molBump T).rOut) atTop (𝓝 0) := tendsto_molEps
  have hK : ∀ᶠ T in atTop, (molBump T).rOut ≤ 2 * (molBump T).rIn :=
    Eventually.of_forall fun T => by
      change molEps T ≤ 2 * (molEps T / 2)
      linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hK hh

/-- `|H_T| ≤ B` when `|h| ≤ B`. -/
theorem abs_molH_le (T : ℝ) {h : R3 → ℝ} {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : R3) :
    |molH T h x| ≤ B := by
  rw [molH_apply, ← Real.norm_eq_abs]
  calc ‖∫ y, molKer T y * h (x - y)‖ ≤ ∫ y, molKer T y * B := by
        refine norm_integral_le_of_norm_le ((integrable_molKer T).mul_const B)
          (Eventually.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (molKer_nonneg T y), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (molKer_nonneg T y)
    _ = B := by rw [integral_mul_const, integral_molKer, one_mul]

/-! ## Section 3: the coefficients at `γ = e^{2h}` -/

theorem fderiv_molChi_apply (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) (x v : R3) :
    fderiv ℝ (molChi T h) x v = -(molChi T h x * fderiv ℝ (molH T h) x v) := by
  have hd : HasFDerivAt (molH T h) (fderiv ℝ (molH T h) x) x :=
    ((contDiff_molH T hh (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have he := hd.neg.exp
  rw [show molChi T h = fun y => Real.exp ((-molH T h) y) from rfl, he.fderiv]
  simp

theorem exp_mul_molChi_sq (T : ℝ) (h : R3 → ℝ) (x : R3) :
    Real.exp (2 * h x) * molChi T h x ^ 2 = Real.exp (2 * (h x - molH T h x)) := by
  rw [molChi, sq, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- `r_T = e^{2(h - H_T)} - 1`. -/
theorem coefR_exp (T : ℝ) (h : R3 → ℝ) (x : R3) :
    coefR (fun y => Real.exp (2 * h y)) (molChi T h) x =
      ((Real.exp (2 * (h x - molH T h x)) - 1 : ℝ) : ℂ) := by
  rw [coefR, exp_mul_molChi_sq]

/-- `G_{T,m} = e^{2(h - H_T)} ∂_m H_T`. -/
theorem coefG_exp (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) (m : Fin 3) (x : R3) :
    coefG (fun y => Real.exp (2 * h y)) (molChi T h) m x =
      ((Real.exp (2 * (h x - molH T h x)) * fderiv ℝ (molH T h) x (unitE m) : ℝ) : ℂ) := by
  rw [coefG, fderiv_molChi_apply T hh, ← exp_mul_molChi_sq]
  congr 1
  ring

/-- `V_T = e^{2(h - H_T)} ∑ₘ (∂_m H_T)²`. -/
theorem coefV_exp (T : ℝ) {h : R3 → ℝ} (hh : LocallyIntegrable h) (x : R3) :
    coefV (fun y => Real.exp (2 * h y)) (molChi T h) x =
      ((Real.exp (2 * (h x - molH T h x)) *
        ∑ m, (fderiv ℝ (molH T h) x (unitE m)) ^ 2 : ℝ) : ℂ) := by
  rw [coefV, ← exp_mul_molChi_sq]
  congr 1
  simp only [fderiv_molChi_apply T hh, neg_sq, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
