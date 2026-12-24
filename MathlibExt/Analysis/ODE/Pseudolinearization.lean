/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Stefanov–Uhlmann pseudolinearization identity for two flows

For two flows `Φ₁, Φ₂ : ℝ → E → E` of vector fields `V₁, V₂` on a Banach space `E`, with `Φ₁`
jointly `C¹`, the difference of the time-`T` maps is an integral of the difference of the fields,
transported by the derivative of `Φ₁`:

  `Φ₂ T z - Φ₁ T z = ∫₀ᵀ D_x Φ₁ (T - s) (Φ₂ s z) · (V₂ - V₁) (Φ₂ s z) ds`.

Proof: `F s = Φ₁ (T - s) (Φ₂ s z)` runs from `Φ₁ T z` to `Φ₂ T z`, and the group law gives
`∂ₜ Φ₁ (t, x) = D_x Φ₁ (t, x) · V₁ x`, so `F' s = D_x Φ₁ (T - s, Φ₂ s z) · (V₂ - V₁)`.

This is the identity of Stefanov–Uhlmann (Math. Res. Lett. 1998; see also
Paternain–Salo–Uhlmann, *Geometric inverse problems*, §11) that turns EQUAL LENS DATA of two
geodesic flows (same exit phase point at the same time) into the vanishing of a weighted ray
transform of the difference of the two metrics (`integral_eq_zero_of_flow_eq`). It needs no
gauge, no simplicity and no curvature condition. Nothing here is specific to metrics.

## Main results
* `fderiv_time_eq_fderiv_space`: `D Φ₁ (t, x) (1, 0) = D Φ₁ (t, x) (0, V₁ x)`.
* `flow_sub_eq_integral`: the identity above, with the joint derivative of `(t, x) ↦ Φ₁ t x`.
* `flow_sub_eq_integral_fderiv`: the same with `fderiv ℝ (Φ₁ (T - s))`.
* `integral_eq_zero_of_flow_eq`: equal time-`T` maps at `z` ⇒ the transported integral is `0`.
-/

@[expose] public section

open MeasureTheory intervalIntegral

namespace Pseudolinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The joint map `(t, x) ↦ Φ t x`. -/
def jointFlow (Φ : ℝ → E → E) (p : ℝ × E) : E := Φ p.1 p.2

variable {Φ₁ Φ₂ : ℝ → E → E} {V₁ V₂ : E → E}

/-- For a `C¹` flow of `V₁`, the time derivative is the space derivative applied to `V₁`:
`D Φ₁ (t, x) (1, 0) = D Φ₁ (t, x) (0, V₁ x)` (both equal `V₁ (Φ₁ t x)`). -/
theorem fderiv_time_eq_fderiv_space
    (h₁ : ∀ t x, HasDerivAt (fun t => Φ₁ t x) (V₁ (Φ₁ t x)) t)
    (h0₁ : ∀ x, Φ₁ 0 x = x) (hadd₁ : ∀ s t x, Φ₁ (s + t) x = Φ₁ s (Φ₁ t x))
    (hC : ContDiff ℝ 1 (jointFlow Φ₁)) (t : ℝ) (x : E) :
    fderiv ℝ (jointFlow Φ₁) (t, x) (1, 0) = fderiv ℝ (jointFlow Φ₁) (t, x) (0, V₁ x) := by
  have hD : HasFDerivAt (jointFlow Φ₁) (fderiv ℝ (jointFlow Φ₁) (t, x)) (t, x) :=
    (hC.differentiable one_ne_zero _).hasFDerivAt
  -- time direction
  have ht : HasDerivAt (fun t' => Φ₁ t' x) (fderiv ℝ (jointFlow Φ₁) (t, x) (1, 0)) t := by
    have hl : HasDerivAt (fun t' : ℝ => ((t', x) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact hD.comp_hasDerivAt t hl
  -- space direction along the flow line of `V₁` through `x`
  have hs : HasDerivAt (fun ε => Φ₁ t (Φ₁ ε x)) (fderiv ℝ (jointFlow Φ₁) (t, x) (0, V₁ x)) 0 := by
    have hl : HasDerivAt (fun ε : ℝ => ((t, Φ₁ ε x) : ℝ × E)) ((0 : ℝ), V₁ x) 0 := by
      have := h₁ 0 x
      rw [h0₁] at this
      exact (hasDerivAt_const (0 : ℝ) t).prodMk this
    have hD' : HasFDerivAt (jointFlow Φ₁) (fderiv ℝ (jointFlow Φ₁) (t, x)) (t, Φ₁ 0 x) := by
      rw [h0₁]; exact hD
    exact hD'.comp_hasDerivAt (x := (0 : ℝ)) hl
  have hs' : HasDerivAt (fun ε => Φ₁ (t + ε) x) (V₁ (Φ₁ t x)) 0 := by
    exact HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact h₁ t x)
  have e1 := ht.unique (h₁ t x)
  have e2 : fderiv ℝ (jointFlow Φ₁) (t, x) (0, V₁ x) = V₁ (Φ₁ t x) := by
    refine hs.unique ?_
    simpa [hadd₁] using hs'
  rw [e1, e2]

/-- **Pseudolinearization identity** (Stefanov–Uhlmann). `Φ₁` is a jointly `C¹` flow of the
continuous field `V₁`; `Φ₂` is any family of solutions of `ẏ = V₂ y` with `Φ₂ 0 z = z`. -/
theorem flow_sub_eq_integral [CompleteSpace E]
    (h₁ : ∀ t x, HasDerivAt (fun t => Φ₁ t x) (V₁ (Φ₁ t x)) t)
    (h0₁ : ∀ x, Φ₁ 0 x = x) (hadd₁ : ∀ s t x, Φ₁ (s + t) x = Φ₁ s (Φ₁ t x))
    (hC : ContDiff ℝ 1 (jointFlow Φ₁)) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (z : E) (h₂ : ∀ t, HasDerivAt (fun t => Φ₂ t z) (V₂ (Φ₂ t z)) t) (h0₂ : Φ₂ 0 z = z)
    (T : ℝ) :
    Φ₂ T z - Φ₁ T z = ∫ s in (0 : ℝ)..T,
      fderiv ℝ (jointFlow Φ₁) (T - s, Φ₂ s z) (0, V₂ (Φ₂ s z) - V₁ (Φ₂ s z)) := by
  set D := fderiv ℝ (jointFlow Φ₁)
  have hDc : Continuous D := hC.continuous_fderiv one_ne_zero
  have hc₂ : Continuous fun s => Φ₂ s z :=
    continuous_iff_continuousAt.2 fun s => (h₂ s).continuousAt
  set F : ℝ → E := fun s => jointFlow Φ₁ (T - s, Φ₂ s z)
  have hF : ∀ s, HasDerivAt F (D (T - s, Φ₂ s z) (0, V₂ (Φ₂ s z) - V₁ (Φ₂ s z))) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => ((T - s, Φ₂ s z) : ℝ × E)) ((-1 : ℝ), V₂ (Φ₂ s z)) s :=
      ((hasDerivAt_id s).const_sub T).prodMk (h₂ s)
    have hD : HasFDerivAt (jointFlow Φ₁) (D (T - s, Φ₂ s z)) (T - s, Φ₂ s z) :=
      (hC.differentiable one_ne_zero _).hasFDerivAt
    have h0 := hD.comp_hasDerivAt s hl
    have h : HasDerivAt F (D (T - s, Φ₂ s z) ((-1 : ℝ), V₂ (Φ₂ s z))) s := h0
    have key := fderiv_time_eq_fderiv_space h₁ h0₁ hadd₁ hC (T - s) (Φ₂ s z)
    refine h.congr_deriv ?_
    have : (((-1 : ℝ), V₂ (Φ₂ s z)) : ℝ × E)
        = ((0 : ℝ), V₂ (Φ₂ s z) - V₁ (Φ₂ s z)) + ((0 : ℝ), V₁ (Φ₂ s z)) - ((1 : ℝ), (0 : E)) := by
      ext <;> simp
    rw [this, map_sub, map_add, key]
    simp [D]
  have hint : Continuous fun s => D (T - s, Φ₂ s z) (0, V₂ (Φ₂ s z) - V₁ (Φ₂ s z)) := by
    refine (hDc.comp ((continuous_const.sub continuous_id).prodMk hc₂)).clm_apply ?_
    exact continuous_const.prodMk ((hV₂.comp hc₂).sub (hV₁.comp hc₂))
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hint.intervalIntegrable _ _)]
  simp [F, jointFlow, h0₁, h0₂]

/-- The joint derivative in a pure space direction is the derivative of the time-`t` map. -/
theorem fderiv_jointFlow_space (hC : ContDiff ℝ 1 (jointFlow Φ₁)) (t : ℝ) (x v : E) :
    fderiv ℝ (jointFlow Φ₁) (t, x) (0, v) = fderiv ℝ (Φ₁ t) x v := by
  have hD : HasFDerivAt (jointFlow Φ₁) (fderiv ℝ (jointFlow Φ₁) (t, x)) (t, x) :=
    (hC.differentiable one_ne_zero _).hasFDerivAt
  have hl : HasFDerivAt (fun y : E => ((t, y) : ℝ × E))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h := hD.comp x hl
  rw [show Φ₁ t = jointFlow Φ₁ ∘ fun y : E => ((t, y) : ℝ × E) from rfl, h.fderiv]
  simp

/-- The identity with the derivative of the time-`(T - s)` map of `Φ₁`. -/
theorem flow_sub_eq_integral_fderiv [CompleteSpace E]
    (h₁ : ∀ t x, HasDerivAt (fun t => Φ₁ t x) (V₁ (Φ₁ t x)) t)
    (h0₁ : ∀ x, Φ₁ 0 x = x) (hadd₁ : ∀ s t x, Φ₁ (s + t) x = Φ₁ s (Φ₁ t x))
    (hC : ContDiff ℝ 1 (jointFlow Φ₁)) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (z : E) (h₂ : ∀ t, HasDerivAt (fun t => Φ₂ t z) (V₂ (Φ₂ t z)) t) (h0₂ : Φ₂ 0 z = z)
    (T : ℝ) :
    Φ₂ T z - Φ₁ T z = ∫ s in (0 : ℝ)..T,
      fderiv ℝ (Φ₁ (T - s)) (Φ₂ s z) (V₂ (Φ₂ s z) - V₁ (Φ₂ s z)) := by
  rw [flow_sub_eq_integral h₁ h0₁ hadd₁ hC hV₁ hV₂ z h₂ h0₂ T]
  simp_rw [fderiv_jointFlow_space hC]

/-- **Equal lens data ⇒ the transported field difference integrates to zero.** If the two flows
send `z` to the same point at time `T`, the weighted integral of `V₂ - V₁` along the `Φ₂`
trajectory vanishes. -/
theorem integral_eq_zero_of_flow_eq [CompleteSpace E]
    (h₁ : ∀ t x, HasDerivAt (fun t => Φ₁ t x) (V₁ (Φ₁ t x)) t)
    (h0₁ : ∀ x, Φ₁ 0 x = x) (hadd₁ : ∀ s t x, Φ₁ (s + t) x = Φ₁ s (Φ₁ t x))
    (hC : ContDiff ℝ 1 (jointFlow Φ₁)) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (z : E) (h₂ : ∀ t, HasDerivAt (fun t => Φ₂ t z) (V₂ (Φ₂ t z)) t) (h0₂ : Φ₂ 0 z = z)
    {T : ℝ} (hT : Φ₁ T z = Φ₂ T z) :
    ∫ s in (0 : ℝ)..T, fderiv ℝ (Φ₁ (T - s)) (Φ₂ s z) (V₂ (Φ₂ s z) - V₁ (Φ₂ s z)) = 0 := by
  rw [← flow_sub_eq_integral_fderiv h₁ h0₁ hadd₁ hC hV₁ hV₂ z h₂ h0₂ T, hT, sub_self]

end Pseudolinearization
