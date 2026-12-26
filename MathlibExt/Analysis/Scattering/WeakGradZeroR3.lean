/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zero weak gradient in one direction forces an integrable function to vanish (AH93 piece)

For Haberman's `W^{1,3}` Calderón theorem (AH93): once `∇ log γ₁ = ∇ log γ₂` a.e. and
`γ₁ = γ₂ = 1` outside a ball, `γ₁ = γ₂` a.e. The analytic content is: an integrable function
on `ℝⁿ` whose weak derivative in one nonzero direction `v` vanishes is `0` a.e.

Proof by translation: for a test function `g`, `t ↦ ∫ f(x) g(x - t v)` has derivative
`-∫ f ∂_v g(· - t v) = 0`, so it is constant; it tends to `0` as `t → ∞` (dominated
convergence, the support of `g(· - t v)` escapes every ball). So `∫ f g = 0` for every test `g`.

## Main results

* `HasWeakGrad f a`: `∫ f ∂_v g = -∫ ⟨a, v⟩ g` for all smooth compactly supported `g`, all `v`.
* `ae_eq_zero_of_weakDeriv_zero`: integrable, weak `∂_v f = 0` for one `v ≠ 0` ⇒ `f = 0` a.e.
* `ae_eq_of_hasWeakGrad`: two integrable functions with a.e. equal weak gradients are a.e.
  equal.
* `ae_eq_exp_of_hasWeakGrad`: the conductivity form, `γ_i = exp (2 f_i)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakGradZeroR3

open MeasureTheory Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `a` is a weak gradient of `f`, tested against smooth compactly supported real functions. -/
def HasWeakGrad (f : E → ℝ) (a : E → E) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ v : E,
    ∫ x, f x * fderiv ℝ g x v = -∫ x, inner ℝ (a x) v * g x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The translated test function `x ↦ g (x - t v)`. -/
theorem contDiff_translate {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (w : E) :
    ContDiff ℝ ∞ fun x => g (x - w) :=
  hg.comp (contDiff_id.sub contDiff_const)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_translate {g : E → ℝ} (hg : HasCompactSupport g) (w : E) :
    HasCompactSupport fun x => g (x - w) :=
  hg.comp_homeomorph (Homeomorph.subRight w)

/-- **Zero weak derivative in one direction.** -/
theorem ae_eq_zero_of_weakDeriv_zero {f : E → ℝ} (hf : Integrable f) {v : E} (hv : v ≠ 0)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, f x * fderiv ℝ g x v = 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable ?_
  intro g hg hgs
  -- bounds on g and its derivative
  obtain ⟨Cg, hCg⟩ := hg.continuous.bounded_above_of_compact_support hgs
  have hdg : Continuous (fderiv ℝ g) := ContDiff.continuous_fderiv (𝕜 := ℝ) hg (by simp)
  obtain ⟨Cd, hCd⟩ := hdg.bounded_above_of_compact_support (hgs.fderiv (𝕜 := ℝ))
  set F : ℝ → ℝ := fun t => ∫ x, f x * g (x - t • v) with hF
  -- derivative of F
  have hderiv : ∀ t : ℝ, HasDerivAt F (∫ x, f x * fderiv ℝ g (x - t • v) (-v)) t := by
    intro t
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (s : ℝ) x => f x * g (x - s • v))
      (F' := fun (s : ℝ) x => f x * fderiv ℝ g (x - s • v) (-v))
      (bound := fun x => ‖f x‖ * (Cd * ‖v‖)) (x₀ := t) (s := Set.univ) Filter.univ_mem
      ?_ ?_ ?_ ?_ ?_ ?_
    · exact key.2
    · refine Eventually.of_forall fun s => ?_
      exact hf.aestronglyMeasurable.mul
        ((hg.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    · refine hf.mul_bdd (c := Cg) ?_ ?_
      · exact (hg.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      · exact Eventually.of_forall fun x => hCg _
    · refine hf.aestronglyMeasurable.mul ?_
      exact ((hdg.comp (continuous_id.sub continuous_const)).clm_apply
        continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun x s _ => ?_
      rw [norm_mul]
      gcongr
      calc ‖fderiv ℝ g (x - s • v) (-v)‖ ≤ ‖fderiv ℝ g (x - s • v)‖ * ‖-v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cd * ‖v‖ := by rw [norm_neg]; gcongr; exact hCd _
    · exact (hf.norm.mul_const _)
    · refine Eventually.of_forall fun x s _ => ?_
      have hin : HasDerivAt (fun r : ℝ => x - r • v) (-v) s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_sub x
      have hgd : HasFDerivAt g (fderiv ℝ g (x - s • v)) (x - s • v) :=
        (hg.differentiable (by simp) _).hasFDerivAt
      exact (hgd.comp_hasDerivAt s hin).const_mul (f x)
  -- the derivative vanishes by the hypothesis applied to the translate
  have hzero : ∀ t : ℝ, ∫ x, f x * fderiv ℝ g (x - t • v) (-v) = 0 := by
    intro t
    have := h _ (contDiff_translate hg (t • v)) (hasCompactSupport_translate hgs (t • v))
    simp only [fderiv_comp_sub] at this
    simp only [map_neg, mul_neg, integral_neg, this, neg_zero]
  have hconst : ∀ t, F t = F 0 := by
    intro t
    refine is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => by rw [(hderiv s).deriv, hzero]) t 0
  -- F t → 0 as t → ∞
  obtain ⟨R, hR⟩ : ∃ R, tsupport g ⊆ closedBall 0 R :=
    hgs.isCompact.isBounded.subset_closedBall 0
  have hlim : Tendsto F atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun (t : ℝ) x => f x * g (x - t • v)) (f := fun _ => (0 : ℝ))
      (l := atTop) (bound := fun x => ‖f x‖ * Cg) ?_ ?_ ?_ ?_
    · simpa using this
    · refine Eventually.of_forall fun s => ?_
      exact hf.aestronglyMeasurable.mul
        ((hg.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
      rw [norm_mul]
      gcongr
      exact hCg _
    · exact hf.norm.mul_const _
    · refine Eventually.of_forall fun x => ?_
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hev : ∀ᶠ t : ℝ in atTop, g (x - t • v) = 0 := by
        filter_upwards [eventually_gt_atTop (max 0 ((R + ‖x‖) / ‖v‖))] with t ht'
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht'
        have ht : (R + ‖x‖) / ‖v‖ < t := lt_of_le_of_lt (le_max_right _ _) ht'
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have h1 := hR hmem
        rw [mem_closedBall, dist_zero_right] at h1
        have h2 : t * ‖v‖ ≤ ‖x - t • v‖ + ‖x‖ := by
          have := norm_sub_norm_le (t • v) x
          rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev] at this
          linarith
        have h3 : R + ‖x‖ < t * ‖v‖ := by rwa [div_lt_iff₀ hvpos] at ht
        linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with t ht
      rw [ht, mul_zero]
  have hF0 : F 0 = 0 := by
    have hc : Tendsto F atTop (𝓝 (F 0)) := tendsto_const_nhds.congr (fun t => (hconst t).symm)
    exact tendsto_nhds_unique hc hlim
  have : F 0 = ∫ x, g x • f x := by
    simp only [hF, zero_smul, sub_zero, smul_eq_mul]
    congr 1
    funext x
    ring
  rw [← this, hF0]

/-- Two integrable functions with a.e. equal weak gradients are a.e. equal (`ℝⁿ`, `n ≥ 1`). -/
theorem ae_eq_of_hasWeakGrad [Nontrivial E] {f₁ f₂ : E → ℝ} {a₁ a₂ : E → E}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (h₁ : HasWeakGrad f₁ a₁) (h₂ : HasWeakGrad f₂ a₂) (ha : a₁ =ᵐ[volume] a₂) :
    f₁ =ᵐ[volume] f₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hd := ae_eq_zero_of_weakDeriv_zero (hf₁.sub hf₂) hv ?_
  · filter_upwards [hd] with x hx
    simpa [sub_eq_zero] using hx
  intro g hg hgs
  have e₁ := h₁ g hg hgs v
  have e₂ := h₂ g hg hgs v
  obtain ⟨Cd, hCd⟩ :=
    (ContDiff.continuous_fderiv (𝕜 := ℝ) hg (by simp)).bounded_above_of_compact_support
      (hgs.fderiv (𝕜 := ℝ))
  have hmeas : Continuous fun x => fderiv ℝ g x v :=
    (ContDiff.continuous_fderiv (𝕜 := ℝ) hg (by simp)).clm_apply continuous_const
  have i₁ : Integrable fun x => f₁ x * fderiv ℝ g x v :=
    hf₁.mul_bdd (c := Cd * ‖v‖) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x =>
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hCd x))
  have i₂ : Integrable fun x => f₂ x * fderiv ℝ g x v :=
    hf₂.mul_bdd (c := Cd * ‖v‖) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x =>
        (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hCd x))
  have hsame : ∫ x, inner ℝ (a₁ x) v * g x = ∫ x, inner ℝ (a₂ x) v * g x := by
    refine integral_congr_ae ?_
    filter_upwards [ha] with x hx
    rw [hx]
  have hsub : ∫ x, (f₁ - f₂) x * fderiv ℝ g x v =
      (∫ x, f₁ x * fderiv ℝ g x v) - ∫ x, f₂ x * fderiv ℝ g x v := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub i₁ i₂
  rw [hsub, e₁, e₂, hsame, sub_self]

/-- **The `hlog` piece of AH93.** With `γ_i = exp (2 f_i)` (`f_i = ½ log γ_i`, integrable since
`γ_i = 1` outside a ball) and weak gradients `a_i`, `a₁ = a₂` a.e. gives `γ₁ = γ₂` a.e. -/
theorem ae_eq_exp_of_hasWeakGrad [Nontrivial E] {f₁ f₂ : E → ℝ} {a₁ a₂ : E → E}
    {γ₁ γ₂ : E → ℝ} (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x))
    (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (h₁ : HasWeakGrad f₁ a₁) (h₂ : HasWeakGrad f₂ a₂) :
    a₁ =ᵐ[volume] a₂ → γ₁ =ᵐ[volume] γ₂ := by
  intro ha
  filter_upwards [ae_eq_of_hasWeakGrad hf₁ hf₂ h₁ h₂ ha] with x hx
  rw [hγ₁, hγ₂, hx]

end MathlibExt.Analysis.Scattering.WeakGradZeroR3
