/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.MomentBounds
public import MathlibExt.GameTheory.MFGUniqueness.Energy

/-!
# The whole-space heat semigroup: derivative bounds (rung V2a)

`Pₜ f = initTerm f · t` (`InitialTerm.lean`), the heat convolution `∫ f(y) Γ_d(x - y, t) dy` on
`Fin d → ℝ` (sup norm). Rung V2 of `U4_SCOPE.md` (Step C, Duhamel identification) needs:

* `integral_abs_heat1'_le`: `∫ |∂ₐΓ₁(a, t)| da ≤ 1/√(2t)` (from the second moment `2t` and
  `2√(2t)|a| ≤ a² + 2t`);
* `integral_abs_heat1_shift_le`: `∫ |Γ₁(a + δ, t) - Γ₁(a, t)| da ≤ |δ|/√(2t)` (FTC + Fubini);
* `integral_abs_heatD_shift_le`: the same for `Γ_d` shifted along a coordinate (only one factor
  moves, `abs_heatD_shift_eq`);
* `abs_initTerm_shift_le`: `|Pₜ f(x + δ eₖ) - Pₜ f(x)| ≤ M |δ|/√(2t)` for measurable `|f| ≤ M`;
* `abs_pderiv_initTerm_le`: **`|∂ₖ Pₜ f| ≤ M/√(2t)`**;
* `initTerm_add_right`, `initTerm_sub`: translation invariance and linearity;
* `abs_pderiv_pderiv_initTerm_le`: **`|∂ₗ∂ₖ Pₜ f| ≤ L/√(2t)` for `L`-Lipschitz bounded `f`**, by
  the translation trick `∂ₖPₜf(a + δeₗ) - ∂ₖPₜf(a) = ∂ₖPₜ(f(· + δeₗ) - f)(a)` and the gradient
  bound with `M = L|δ|` (no kernel second derivatives, no cancellation integral).

Both singular bounds are integrable in `t` near `0`, which is what the Duhamel term needs.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped Interval ContDiff
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness


theorem abs_heat1'_le {t : ℝ} (ht : 0 < t) (a : ℝ) :
    |heat1' a t| ≤ (heat1 a t * a ^ 2 + 2 * t * heat1 a t) / (4 * t * √(2 * t)) := by
  have hc : 0 < √(2 * t) := Real.sqrt_pos.2 (by positivity)
  have hcc : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hg := heat1_nonneg' ht a
  have key : 2 * √(2 * t) * |a| ≤ a ^ 2 + 2 * t := by
    nlinarith [sq_nonneg (|a| - √(2 * t)), sq_abs a]
  unfold heat1'
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t), abs_of_nonneg hg,
    le_div_iff₀ (by positivity)]
  have : |a| / (2 * t) * heat1 a t * (4 * t * √(2 * t)) = (2 * √(2 * t) * |a|) * heat1 a t := by
    field_simp; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right key hg]

theorem integrable_heat1' {t : ℝ} (ht : 0 < t) : Integrable (fun a => heat1' a t) := by
  refine ((((integrable_sq_mul_heat1 ht).add ((integrable_heat1 ht).const_mul (2 * t))).div_const
    (4 * t * √(2 * t)))).mono' ?_ (ae_of_all _ fun a => ?_)
  · exact (((continuous_id.div_const (2 * t)).neg).mul (continuous_heat1 t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_heat1'_le ht a

/-- `∫ |∂ₐΓ₁(a, t)| da ≤ 1 / √(2t)`. -/
theorem integral_abs_heat1'_le {t : ℝ} (ht : 0 < t) :
    ∫ a, |heat1' a t| ≤ 1 / √(2 * t) := by
  have hc : 0 < √(2 * t) := Real.sqrt_pos.2 (by positivity)
  have hI : Integrable (fun a => (heat1 a t * a ^ 2 + 2 * t * heat1 a t) / (4 * t * √(2 * t))) :=
    ((integrable_sq_mul_heat1 ht).add ((integrable_heat1 ht).const_mul (2 * t))).div_const _
  calc ∫ a, |heat1' a t|
      ≤ ∫ a, (heat1 a t * a ^ 2 + 2 * t * heat1 a t) / (4 * t * √(2 * t)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hI
          (ae_of_all _ fun a => abs_heat1'_le ht a)
    _ = 1 / √(2 * t) := by
        rw [integral_div, integral_add (integrable_sq_mul_heat1 ht)
          ((integrable_heat1 ht).const_mul _), integral_const_mul, integral_sq_mul_heat1 ht,
          integral_heat1 ht]
        have hcc : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
        field_simp
        nlinarith [hcc]


theorem continuous_heat1' (t : ℝ) : Continuous (fun a => heat1' a t) :=
  ((continuous_id.div_const (2 * t)).neg).mul (continuous_heat1 t)

/-- Pointwise: `|Γ₁(a + δ) - Γ₁(a)| ≤ ∫_{Ι 0 δ} |∂Γ₁(a + s)| ds`. -/
theorem abs_heat1_shift_le (t a δ : ℝ) :
    |heat1 (a + δ) t - heat1 a t| ≤ ∫ s in Ι 0 δ, |heat1' (a + s) t| := by
  have hF : ∫ s in (0 : ℝ)..δ, heat1' (a + s) t = heat1 (a + δ) t - heat1 a t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := δ)
      (f := fun s => heat1 (a + s) t) (f' := fun s => heat1' (a + s) t)
      (fun s _ => (hasDerivAt_heat1_space' (a + s) t).comp_const_add a s)
      (((continuous_heat1' t).comp (continuous_const.add continuous_id)).intervalIntegrable
        (μ := volume) 0 δ)
    simpa using this
  rw [← hF, ← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Real.norm_eq_abs]

/-- `∫ |Γ₁(a + δ, t) - Γ₁(a, t)| da ≤ |δ| / √(2t)`. -/
theorem integral_abs_heat1_shift_le {t : ℝ} (ht : 0 < t) (δ : ℝ) :
    ∫ a, |heat1 (a + δ) t - heat1 a t| ≤ |δ| / √(2 * t) := by
  set g : ℝ × ℝ → ℝ := fun p => |heat1' (p.1 + p.2) t| with hg
  have hgc : Continuous g := (continuous_abs.comp ((continuous_heat1' t).comp
    (continuous_fst.add continuous_snd)))
  have hslice : ∀ s, ∫ a, |heat1' (a + s) t| = ∫ a, |heat1' a t| := fun s =>
    integral_add_right_eq_self (fun a => |heat1' a t|) s
  have hint : Integrable g (volume.prod (volume.restrict (Ι 0 δ))) := by
    rw [integrable_prod_iff' hgc.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact ((integrable_heat1' ht).abs).comp_add_right s
    · simp only [hg, Real.norm_eq_abs, abs_abs, hslice]
      have : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) δ)) := by
        rw [isFiniteMeasure_restrict]; simp [Real.volume_uIoc]
      exact integrable_const _
  calc ∫ a, |heat1 (a + δ) t - heat1 a t|
      ≤ ∫ a, ∫ s in Ι 0 δ, |heat1' (a + s) t| :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint.integral_prod_left
          (ae_of_all _ fun a => abs_heat1_shift_le t a δ)
    _ = ∫ s in Ι 0 δ, ∫ a, |heat1' (a + s) t| := integral_integral_swap (f := fun a s => g (a, s)) hint
    _ = ∫ s in Ι 0 δ, ∫ a, |heat1' a t| := by simp_rw [hslice]
    _ = |δ| * ∫ a, |heat1' a t| := by
        rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, Real.volume_uIoc,
          ENNReal.toReal_ofReal (abs_nonneg _), sub_zero]
    _ ≤ |δ| * (1 / √(2 * t)) := mul_le_mul_of_nonneg_left (integral_abs_heat1'_le ht) (abs_nonneg _)
    _ = |δ| / √(2 * t) := by ring


variable {d : ℕ}

/-- Shifting `Γ_d` along coordinate `k` only changes the `k`-th factor. -/
theorem abs_heatD_shift_eq {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) (k : Fin d) (δ : ℝ) :
    |heatD (z + δ • Pi.single k 1) t - heatD z t| =
      ∏ j, (if j = k then |heat1 (z j + δ) t - heat1 (z j) t| else heat1 (z j) t) := by
  classical
  unfold heatD
  have hk := Finset.mem_univ k
  rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ (fun j => heat1 (z j) t) hk,
    ← Finset.mul_prod_erase _ _ hk]
  have hrest : ∏ j ∈ Finset.univ.erase k, heat1 ((z + δ • (Pi.single k 1 : Fin d → ℝ)) j) t =
      ∏ j ∈ Finset.univ.erase k, heat1 (z j) t := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ k := Finset.ne_of_mem_erase hj
    simp [this]
  have hrest' : ∏ j ∈ Finset.univ.erase k,
      (if j = k then |heat1 (z j + δ) t - heat1 (z j) t| else heat1 (z j) t) =
      ∏ j ∈ Finset.univ.erase k, heat1 (z j) t :=
    Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [hrest, hrest', ← sub_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun j _ => heat1_nonneg' ht _)]
  simp

theorem integrable_abs_heatD_shift {t : ℝ} (ht : 0 < t) (k : Fin d) (δ : ℝ) :
    Integrable (fun z : Fin d → ℝ => |heatD (z + δ • Pi.single k 1) t - heatD z t|) := by
  classical
  simp_rw [abs_heatD_shift_eq ht]
  refine Integrable.fintype_prod
    (f := fun j a => if j = k then |heat1 (a + δ) t - heat1 a t| else heat1 a t) fun j => ?_
  by_cases hj : j = k
  · simpa [hj] using (((integrable_heat1 ht).comp_add_right δ).sub (integrable_heat1 ht)).abs
  · simpa [hj] using integrable_heat1 ht

/-- `∫ |Γ_d(z + δ eₖ, t) - Γ_d(z, t)| dz ≤ |δ| / √(2t)`. -/
theorem integral_abs_heatD_shift_le {t : ℝ} (ht : 0 < t) (k : Fin d) (δ : ℝ) :
    ∫ z : Fin d → ℝ, |heatD (z + δ • Pi.single k 1) t - heatD z t| ≤ |δ| / √(2 * t) := by
  classical
  simp_rw [abs_heatD_shift_eq ht]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j a => if j = k then |heat1 (a + δ) t - heat1 a t| else heat1 a t)]
  rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj, integral_heat1 ht])
    (fun h => absurd (Finset.mem_univ k) h)]
  simpa using integral_abs_heat1_shift_le ht δ

/-- Coordinate-shift bound for the heat semigroup `Pₜ f = initTerm f · t`:
`|Pₜ f(x + δ eₖ) - Pₜ f(x)| ≤ M |δ| / √(2t)` for `|f| ≤ M`. -/
theorem abs_initTerm_shift_le {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) (k : Fin d) (δ : ℝ) :
    |initTerm f (x + δ • Pi.single k 1) t - initTerm f x t| ≤ M * (|δ| / √(2 * t)) := by
  have hb : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), ‖f y‖ ≤ M :=
    ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hM y
  have hI1 := (integrable_heatD ht (x + δ • Pi.single k 1)).bdd_mul hf hb
  have hI2 := (integrable_heatD ht x).bdd_mul hf hb
  have hφ := integrable_abs_heatD_shift (d := d) ht k δ
  rw [initTerm_eq_integral_heatD _ ht, initTerm_eq_integral_heatD _ ht, ← integral_sub hI1 hI2]
  have hshift : ∀ y, x + δ • Pi.single k 1 - y = (x - y) + δ • Pi.single k 1 := fun y => by abel
  calc |∫ y, (f y * heatD (x + δ • Pi.single k 1 - y) t - f y * heatD (x - y) t)|
      ≤ ∫ y, |f y * heatD (x + δ • Pi.single k 1 - y) t - f y * heatD (x - y) t| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |heatD ((x - y) + δ • Pi.single k 1) t - heatD (x - y) t| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((hφ.comp_sub_left x).const_mul M) (ae_of_all _ fun y => ?_)
        simp only
        rw [← mul_sub, abs_mul, hshift]
        exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    _ = M * ∫ z, |heatD (z + δ • Pi.single k 1) t - heatD z t| := by
        have h := integral_sub_left_eq_self
          (fun z : Fin d → ℝ => |heatD (z + δ • Pi.single k 1) t - heatD z t|)
          (volume : Measure (Fin d → ℝ)) x
        rw [integral_const_mul, h]
    _ ≤ M * (|δ| / √(2 * t)) :=
        mul_le_mul_of_nonneg_left (integral_abs_heatD_shift_le ht k δ)
          ((abs_nonneg _).trans (hM x))


lemma norm_smul_single_le (k : Fin d) (δ : ℝ) : ‖δ • (Pi.single k 1 : Fin d → ℝ)‖ ≤ |δ| := by
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- A function whose coordinate line is `c`-Lipschitz has `|∂ₖ g| ≤ c` there. -/
theorem abs_pderiv_le_of_shift {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (k : Fin d)
    (hg : DifferentiableAt ℝ g x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a δ, |g (a + δ • Pi.single k 1) - g a| ≤ c * |δ|) : |pderiv k g x| ≤ c := by
  rw [pderiv_eq_deriv_line k hg, ← Real.norm_eq_abs]
  have hlip : LipschitzWith (Real.toNNReal c) (fun r : ℝ => g (x + r • Pi.single k 1)) := by
    refine LipschitzWith.of_dist_le_mul fun r r' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
    have := h (x + r' • Pi.single k 1) (r - r')
    rwa [add_assoc, ← add_smul, add_sub_cancel] at this
  have := norm_deriv_le_of_lipschitz (x₀ := (0 : ℝ)) hlip
  rwa [Real.coe_toNNReal _ hc] at this

section Bounded

variable {f : (Fin d → ℝ) → ℝ} (hc : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
include hc hM

/-- **Gradient bound for the heat semigroup**: `|∂ₖ Pₜ f| ≤ M / √(2t)` for `|f| ≤ M`. -/
theorem abs_pderiv_initTerm_le {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) (k : Fin d) :
    |pderiv k (fun y => initTerm f y t) x| ≤ M / √(2 * t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  refine abs_pderiv_le_of_shift k
    ((initTerm_contDiff_space hc hM ht).differentiable (by simp) x) (by positivity) fun a δ => ?_
  have := abs_initTerm_shift_le hc.aestronglyMeasurable hM ht a k δ
  calc _ ≤ M * (|δ| / √(2 * t)) := this
    _ = M / √(2 * t) * |δ| := by ring

omit hc hM in
/-- Translation commutes with the heat semigroup. -/
theorem initTerm_add_right {t : ℝ} (ht : 0 < t) (y c : Fin d → ℝ) :
    initTerm f (y + c) t = initTerm (fun w => f (w + c)) y t := by
  rw [initTerm_eq_integral_heatD _ ht, initTerm_eq_integral_heatD _ ht]
  have h := integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
    (fun w => f w * heatD (y + c - w) t) c
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  congr 2
  abel

/-- Linearity of the heat semigroup (difference). -/
theorem initTerm_sub {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) {N : ℝ} (hN : ∀ y, |g y| ≤ N)
    {t : ℝ} (ht : 0 < t) (y : Fin d → ℝ) :
    initTerm (fun w => f w - g w) y t = initTerm f y t - initTerm g y t := by
  rw [initTerm_eq_integral_heatD _ ht, initTerm_eq_integral_heatD _ ht,
    initTerm_eq_integral_heatD _ ht, ← integral_sub]
  · simp_rw [sub_mul]
  · exact (integrable_heatD ht y).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hM w)
  · exact (integrable_heatD ht y).bdd_mul hg.aestronglyMeasurable
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hN w)

/-- **Second-derivative bound for Lipschitz data** (cancellation by translation):
if `f` is `L`-Lipschitz then `|∂ₗ ∂ₖ Pₜ f| ≤ L / √(2t)`. -/
theorem abs_pderiv_pderiv_initTerm_le {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y y', |f y - f y'| ≤ L * ‖y - y'‖) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ)
    (k l : Fin d) :
    |pderiv l (pderiv k (fun y => initTerm f y t)) x| ≤ L / √(2 * t) := by
  have hP : ContDiff ℝ ∞ (fun y => initTerm f y t) := initTerm_contDiff_space hc hM ht
  have hPd : Differentiable ℝ (fun y => initTerm f y t) := hP.differentiable (by simp)
  have hQ : ContDiff ℝ 1 (pderiv k (fun y => initTerm f y t)) :=
    contDiff_pderiv (n := 1) k (hP.of_le (by simp))
  refine abs_pderiv_le_of_shift l (hQ.differentiable one_ne_zero x) (by positivity) fun a δ => ?_
  set c : Fin d → ℝ := δ • Pi.single l 1 with hcdef
  set g : (Fin d → ℝ) → ℝ := fun w => f (w + c) - f w with hgdef
  have hfc : Continuous fun w => f (w + c) := hc.comp (continuous_id.add continuous_const)
  have hgc : Continuous g := hfc.sub hc
  have hgb : ∀ w, |g w| ≤ L * |δ| := fun w => by
    have := hL (w + c) w
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_smul_single_le l δ) hL0)
  have hfcb : ∀ w, |f (w + c)| ≤ M := fun w => hM _
  -- `Q(a + c) - Q(a) = ∂ₖ Pₜ g (a)`
  have hshift : pderiv k (fun y => initTerm f y t) (a + c) =
      pderiv k (fun y => initTerm (fun w => f (w + c)) y t) a := by
    have : (fun y => initTerm (fun w => f (w + c)) y t) = fun y => initTerm f (y + c) t := by
      funext y; rw [initTerm_add_right ht]
    rw [this]
    unfold pderiv
    rw [fderiv_comp_add_right (f := fun y => initTerm f y t)]
  have hsub : pderiv k (fun y => initTerm (fun w => f (w + c)) y t) a -
      pderiv k (fun y => initTerm f y t) a = pderiv k (fun y => initTerm g y t) a := by
    have hfd : Differentiable ℝ (fun y => initTerm (fun w => f (w + c)) y t) :=
      (initTerm_contDiff_space hfc hfcb ht).differentiable (by simp)
    rw [← pderiv_sub' k (hfd a) (hPd a)]
    congr 1
    funext y
    exact (initTerm_sub hfc hfcb hc hM ht y).symm
  rw [hshift, hsub]
  have := abs_pderiv_initTerm_le hgc hgb ht a k
  calc _ ≤ L * |δ| / √(2 * t) := this
    _ = L / √(2 * t) * |δ| := by ring

end Bounded

end MathlibExt.GameTheory.MFGUniqueness
