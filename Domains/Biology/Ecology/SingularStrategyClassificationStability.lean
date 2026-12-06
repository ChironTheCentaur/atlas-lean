/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.NhdsWithin
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest

/-!
# ESS-stability and invasion potential of singular strategies

Proves `uninvadable_of_syy_neg_and_invadable_of_syy_pos` (Geritz et al. 1998, eq. (5)) and
`invades_nearby_residents` (Geritz et al. 1998, eq. (9)) from the strict second-derivative test
(`MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest`) and the vanishing of `s` on the
diagonal.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.SingularStrategyClassificationWanted

open Filter Topology

private lemma exists_radius_of_isStrictLocalMin {f : ℝ → ℝ} {xs : ℝ}
    (hf : IsStrictLocalMin f xs) (h0 : f xs = 0) :
    ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → 0 < f y := by
  have hev : ∀ᶠ y in 𝓝[≠] xs, f xs < f y := hf
  rw [h0] at hev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
  have hne : y ≠ xs := by
    intro h
    rw [h, sub_self, abs_zero] at hy0
    exact lt_irrefl 0 hy0
  exact hball (by rwa [Real.dist_eq]) hne

private lemma exists_radius_of_isStrictLocalMax {f : ℝ → ℝ} {xs : ℝ}
    (hf : IsStrictLocalMax f xs) (h0 : f xs = 0) :
    ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → f y < 0 := by
  have hev : ∀ᶠ y in 𝓝[≠] xs, f y < f xs := hf
  rw [h0] at hev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
  have hne : y ≠ xs := by
    intro h
    rw [h, sub_self, abs_zero] at hy0
    exact lt_irrefl 0 hy0
  exact hball (by rwa [Real.dist_eq]) hne

/-- **ESS-stability** (Geritz et al. 1998, eq. (5)). For an invasion fitness `s` with singular
strategy `x*`: if `s_yy < 0` at `(x*, x*)`, there is `δ > 0` with `s x* y < 0` for every mutant
`y` with `0 < |y - x*| < δ`; if `s_yy > 0`, there is `δ > 0` with `s x* y > 0` for every such
`y`.

Source: Geritz et al. (1998), eq. (5). -/
public theorem uninvadable_of_syy_neg_and_invadable_of_syy_pos {s : ℝ → ℝ → ℝ} {xs : ℝ}
    (h : IsSingular s xs) :
    (syy s xs xs < 0 → ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → s xs y < 0) ∧
      (0 < syy s xs xs → ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → 0 < s xs y) := by
  have hcont : ContinuousAt (fun y => s xs y) xs :=
    (h.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · exact exists_radius_of_isStrictLocalMax
      (isStrictLocalMax_of_deriv_deriv_neg hneg h.gradient_eq_zero hcont) (h.diag xs)
  · exact exists_radius_of_isStrictLocalMin
      (isStrictLocalMin_of_deriv_deriv_pos hpos h.gradient_eq_zero hcont) (h.diag xs)

/-- **Invasion potential** (Geritz et al. 1998, eq. (9)). For an invasion fitness `s` with
singular strategy `x*`: if `s_xx > 0` at `(x*, x*)`, there is `δ > 0` such that `x*` invades
every resident `x` with `0 < |x - x*| < δ`: `s x x* > 0`.

Source: Geritz et al. (1998), eq. (9). -/
public theorem invades_nearby_residents {s : ℝ → ℝ → ℝ} {xs : ℝ}
    (h : IsSingular s xs) (hxx : 0 < sxx s xs xs) :
    ∃ δ > 0, ∀ x, 0 < |x - xs| → |x - xs| < δ → 0 < s x xs := by
  have hcont : ContinuousAt (fun x => s x xs) xs :=
    (h.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) :=
    h.contDiff.differentiable (by simp) (xs, xs)
  have hdiag_deriv : HasDerivAt (fun x : ℝ => s x x)
      (fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (1, 1)) xs :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, x)) xs
      ((hasDerivAt_id xs).prodMk (hasDerivAt_id xs))
  have hdiag_zero : fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (1, 1) = 0 := by
    have hconst : (fun x : ℝ => s x x) = fun _ => 0 := funext h.diag
    have h0 : HasDerivAt (fun x : ℝ => s x x) 0 xs := by
      rw [hconst]
      exact hasDerivAt_const xs (0 : ℝ)
    exact hdiag_deriv.unique h0
  have hfst : HasDerivAt (fun x : ℝ => s x xs)
      (fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (1, 0)) xs :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, xs)) xs
      ((hasDerivAt_id xs).prodMk (hasDerivAt_const xs xs))
  have hsnd : HasDerivAt (fun y : ℝ => s xs y)
      (fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (0, 1)) xs :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (xs, y)) xs
      ((hasDerivAt_const xs xs).prodMk (hasDerivAt_id xs))
  have hsnd_zero : fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (0, 1) = 0 := by
    rw [← hsnd.deriv]
    exact h.gradient_eq_zero
  have hfst_zero : deriv (fun x : ℝ => s x xs) xs = 0 := by
    rw [hfst.deriv]
    have e11 : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by ext <;> simp
    rw [e11, map_add] at hdiag_zero
    linarith
  exact exists_radius_of_isStrictLocalMin
    (isStrictLocalMin_of_deriv_deriv_pos hxx hfst_zero hcont) (h.diag xs)

end WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
