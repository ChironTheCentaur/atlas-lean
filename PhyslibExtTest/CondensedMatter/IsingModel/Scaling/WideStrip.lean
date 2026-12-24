/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WideStripSmooth
public import Mathlib

/-!
# Tests for `Scaling.WideStrip` and `Scaling.WideStripSmooth`

Necessity controls (each backs a FALSE-statement plant of the gate):
* `|t| ≤ |y|` in `abs_div_stripN_lt`: `ρ = 1`, `y = 0`, `t = 1` gives `|1 / 1| = 1 ≥ 1/8`.
* `C ≤ C'` in `taylorBound_mono`: the constant sequence `1` has Taylor bound `1` but not `0`.
* the constant `4` in `factorial_le_four_pow`: at `n = 1, j = 0`, `2! = 2 > 1`.
* the sign in `conj_I_mul_ofReal`: `conj (i · 1) ≠ i · 1`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WideStrip

open StatMech.Ising.Scaling.WideStrip StatMech.Ising.Scaling.TwoMirrors
open scoped Nat

/-- Control: without `|t| ≤ |y|` the step bound fails. -/
example : ¬ |(1 : ℝ) / stripN 1 0| < 1 / 8 := by
  simp [stripN]; norm_num

/-- Control: a Taylor bound does not pass to a smaller constant. -/
example : TaylorBound 1 1 (fun _ : ℕ => (1 : ℂ)) ∧ ¬ TaylorBound 0 1 (fun _ : ℕ => (1 : ℂ)) := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · simp only [norm_one, one_mul, one_pow, div_one]; exact_mod_cast k.factorial_pos
  · have := h 0; norm_num at this

/-- Control: the factor `4 ^ (n + 1)` cannot be dropped. -/
example : ¬ (((1 + 1 + 0)! : ℕ) : ℝ) ≤ 1 ^ (1 + 1) * 2 ^ 0 * ((0 ! : ℕ) : ℝ) * ((1 ! : ℕ) : ℝ) := by
  norm_num [Nat.factorial]

/-- Control: an imaginary step is not self-conjugate. -/
example : (starRingEnd ℂ) (Complex.I * ((1 : ℝ) : ℂ)) ≠ Complex.I * ((1 : ℝ) : ℂ) := by
  simp [Complex.ext_iff]; norm_num

/--
info: 'StatMech.Ising.Scaling.WideStrip.tshift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tshift_add

/--
info: 'StatMech.Ising.Scaling.WideStrip.iterate_tshift_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iterate_tshift_comm

/--
info: 'StatMech.Ising.Scaling.WideStrip.iterate_tshift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iterate_tshift_add

/--
info: 'StatMech.Ising.Scaling.WideStrip.iterate_tshift_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iterate_tshift_indep

/--
info: 'StatMech.Ising.Scaling.WideStrip.StripData.gData_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StripData.gData_add

/--
info: 'StatMech.Ising.Scaling.WideStrip.differentiableAt_tshift_series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiableAt_tshift_series

/--
info: 'StatMech.Ising.Scaling.WideStrip.StripData.differentiableOn_stripExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StripData.differentiableOn_stripExt

/--
info: 'StatMech.Ising.Scaling.WideStrip.stripExt_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripExt_ofReal

/--
info: 'StatMech.Ising.Scaling.WideStrip.StripData.norm_stripExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StripData.norm_stripExt

/--
info: 'StatMech.Ising.Scaling.WideStrip.taylorBound_of_gram_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms taylorBound_of_gram_explicit

/--
info: 'StatMech.Ising.Scaling.WideStrip.taylorBound_of_gram_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms taylorBound_of_gram_add_le

/--
info: 'StatMech.Ising.Scaling.WideStrip.iteratedDeriv_eq_tshift_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iteratedDeriv_eq_tshift_of_le

/--
info: 'StatMech.Ising.Scaling.WideStrip.iteratedDeriv_eq_tshift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iteratedDeriv_eq_tshift

/--
info: 'StatMech.Ising.Scaling.WideStrip.stripData_of_gram_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripData_of_gram_lt

/--
info: 'StatMech.Ising.Scaling.WideStrip.lem_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lem_wide
/--
info: 'StatMech.Ising.Scaling.WideStrip.lem_wide_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lem_wide_closed

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WideStrip
