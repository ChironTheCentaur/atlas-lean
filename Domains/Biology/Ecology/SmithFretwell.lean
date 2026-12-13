/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Smith–Fretwell optimal offspring size

A parent with reproductive budget `R > 0` makes `N = R / s` offspring of size (investment) `s`,
with offspring fitness `f(s)` and parental fitness `W(s) = (R / s) f(s)`.

## Main statements

* `isMaxOn_iff_div`: an interior size `s* > 0` maximizes parental fitness `W` iff it maximizes
  `f(s) / s`, independently of the budget `R > 0`.
* `deriv_eq_div_of_isMaxOn`: at any interior maximizer `s* > 0` where `f` is differentiable,
  `f'(s*) = f(s*) / s*` (tangency of a line through the origin).

## References

* C. C. Smith and S. D. Fretwell, "The optimal balance between size and number of offspring",
  Am. Nat. 108 (1974) 499–506, doi:10.1086/282929.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.SmithFretwellWanted

/-- **Parental fitness.** The parental fitness `W(s) = (R / s) f(s)` with budget `R` and offspring
fitness `f`. -/
noncomputable def parentalFitness (R : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := R / s * f s

/-- **The optimal size does not depend on the budget.** Let `R > 0` and let `f : ℝ → ℝ` be any
function. A size `s* > 0` maximizes parental fitness
`W(s) = (R / s) f(s)` over all `s > 0` if and only if it maximizes `f(s) / s` over all `s > 0`.

Source: Smith and Fretwell (1974). -/
public theorem isMaxOn_iff_div (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (ss : ℝ) (hss : 0 < ss) :
    (∀ s : ℝ, 0 < s → parentalFitness R f s ≤ parentalFitness R f ss) ↔
      ∀ s : ℝ, 0 < s → f s / s ≤ f ss / ss := by
  have _ := hss
  have hrewrite : ∀ s : ℝ, parentalFitness R f s = R * (f s / s) := fun s => by
    simp only [parentalFitness, div_eq_mul_inv]
    ring
  simp_rw [hrewrite, mul_le_mul_iff_of_pos_left hR]

/-- **The Smith–Fretwell tangency condition.** Let `R > 0` and let `f : ℝ → ℝ` be any function. If
`s* > 0` maximizes parental fitness `W(s) = (R / s) f(s)` over all `s > 0`, and `f` is
differentiable at `s*`, then `f'(s*) = f(s*) / s*`.

Source: Smith and Fretwell (1974). -/
public theorem deriv_eq_div_of_isMaxOn (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (ss : ℝ)
    (hss : 0 < ss) (hmax : ∀ s : ℝ, 0 < s → parentalFitness R f s ≤ parentalFitness R f ss)
    (hf : DifferentiableAt ℝ f ss) :
    deriv f ss = f ss / ss := by
  have hmax_div : IsMaxOn (fun s => f s / s) (Set.Ioi 0) ss := fun s hs =>
    (isMaxOn_iff_div R hR f ss hss).mp hmax s hs
  have hloc : IsLocalMax (fun s => f s / s) ss :=
    hmax_div.isLocalMax (Ioi_mem_nhds hss)
  have hderiv : HasDerivAt (fun s => f s / s) ((deriv f ss * ss - f ss * 1) / ss ^ 2) ss :=
    hf.hasDerivAt.fun_div (hasDerivAt_id' ss) hss.ne'
  have hzero : (deriv f ss * ss - f ss * 1) / ss ^ 2 = 0 :=
    hloc.hasDerivAt_eq_zero hderiv
  have hnum : deriv f ss * ss - f ss * 1 = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hss.ne')
  exact (eq_div_iff hss.ne').mpr (by linarith)

end WantedExt.Biology.Ecology.SmithFretwellWanted
