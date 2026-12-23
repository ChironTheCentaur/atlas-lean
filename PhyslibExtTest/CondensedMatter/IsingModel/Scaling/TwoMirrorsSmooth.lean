/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsSmooth
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsSmooth`

* Necessity control: on `E = ℂ`, `v_P = 1` and `v_Q(u) = exp (4iu)` are smooth, `v_P` has the
  `x + y` Gram form, and the mixed term is `exp (4iu)` (`c₄ = 1`); only the Gram form of `v_Q`
  fails (`gram_expFour` in the `TwoMirrors` tests). So `hGQ` cannot be dropped.
* Even Taylor bound on `cosh`: `2 · d^{2j}/(2j)! ≤ 2 cosh d`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TwoMirrorsSmooth

open Complex StatMech.Ising.Scaling.TwoMirrors
open scoped Nat ContDiff

/-- Control: smoothness of both vectors. -/
example : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℂ)) ∧ ContDiff ℝ ∞ (fun u : ℝ => exp (4 * I * u)) :=
  ⟨contDiff_const, (contDiff_const.mul ofRealCLM.contDiff).cexp⟩

/-- Control: `v_P = 1` has the `x + y` Gram form. -/
example : ∀ x y : ℝ, |x| < 1 → |y| < 1 →
    inner ℂ ((fun _ : ℝ => (1 : ℂ)) x) ((fun _ : ℝ => (1 : ℂ)) y) = (fun _ : ℝ => (1 : ℂ)) (x + y) :=
  fun _ _ _ _ => by simp

/-- Control: the mixed term is `exp (4iu)`, i.e. `c₄ = 1`, `c₋₄ = 0`. -/
example (u : ℝ) : inner ℂ ((fun _ : ℝ => (1 : ℂ)) (-u))
    ((ContinuousLinearMap.id ℂ ℂ) ((fun u : ℝ => exp (4 * I * u)) u)) =
    1 * exp (4 * I * u) + 0 * exp (-4 * I * u) := by
  simp

/-- The even Taylor bound on `cosh` (all even derivatives are `cosh ≥ 0`). -/
example (d : ℝ) (hd : 0 < d) (j : ℕ) :
    2 * (iteratedDeriv (2 * j) Real.cosh 0 * d ^ (2 * j) / ((2 * j)! : ℝ)) ≤
      Real.cosh d + Real.cosh (-d) :=
  even_taylor_bound Real.contDiff_cosh hd (fun i t _ => by
    rw [Real.iteratedDeriv_even_cosh]; exact (Real.cosh_pos t).le) j

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.two_mirror_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_mirror_of_smooth

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.even_taylor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms even_taylor_bound

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.inner_iteratedDeriv_of_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms inner_iteratedDeriv_of_gram

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TwoMirrorsSmooth
