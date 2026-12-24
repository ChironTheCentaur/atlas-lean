/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawPolar
public import Mathlib

/-!
# Tests for `Scaling.TruncatedEvenLawPolar`

* The tail gain at `K₄ = 0` is `0`, and it is positive for `K₄ > 0`.
* `polarConst` at `r = 2` is below `r = 4`.
* Axiom audit of the lemmas and the headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawPolar

open StatMech.Ising.Scaling.TruncatedEvenLawPolar StatMech.Ising.Scaling.Law.Polar

example (N L : ℕ) (hN : 1 ≤ N) : tailGain 0 N L = 0 := by
  have : (0 : ℝ) < 1 / (2 * N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  rw [tailGain, zero_div, Real.zero_rpow this.ne']

example (N L : ℕ) : 0 < tailGain 1 N L := tailGain_pos one_pos N L

example (d A : ℕ) : polarConst d A 2 1 ≤ polarConst d A 4 1 :=
  polarConst_mono_r d A zero_le_one (by norm_num)

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.chainProd_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.chainProd_norm_le

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.norm_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.norm_tail_le

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.aestronglyMeasurable_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.aestronglyMeasurable_tail

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.norm_tail_le_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.norm_tail_le_indicator

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.chainProd_tail_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.chainProd_tail_eq_prod

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.polarConst_mono_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.polarConst_mono_r

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.polar_of_lawPolarData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.polar_of_lawPolarData

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.tendsto_tailGain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.tendsto_tailGain

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.polarTail_of_lawPolarData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.polarTail_of_lawPolarData

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawPolar.eq_two_of_lawPolar_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawPolar.eq_two_of_lawPolar_qiu

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawPolar
