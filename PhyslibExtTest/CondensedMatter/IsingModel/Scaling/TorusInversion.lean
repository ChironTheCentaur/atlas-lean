/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusInversion
public import Mathlib

/-!
# Tests for `Scaling.TorusInversion`

* Control for the exponent `2` in `summable_weight1`: `∑ (1+|n|)⁻¹` diverges.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TorusInversion

open StatMech.Ising.Scaling.TorusInversion

/-- Control: with exponent `1` the weight is not summable (harmonic series over `ℤ`). -/
example : ¬ Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 1)⁻¹) := by
  intro h
  have h2 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 1) := by
    refine Summable.of_norm_bounded (h.mul_left 2) (fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast this
      rw [pow_one, pow_one, norm_div, norm_one, Real.norm_eq_abs, one_div]
      rw [show 2 * (1 + |(n : ℝ)|)⁻¹ = (((1 + |(n : ℝ)|)) / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
  exact absurd (Real.summable_one_div_int_pow.1 h2) (lt_irrefl 1)

/--
info: 'StatMech.Ising.Scaling.TorusInversion.hasSum_torusCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_torusCoeff

/--
info: 'StatMech.Ising.Scaling.TorusInversion.hasSum_torusCoeff_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_torusCoeff_of_contDiff

/--
info: 'StatMech.Ising.Scaling.TorusInversion.summable_prodWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_prodWeight

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TorusInversion
