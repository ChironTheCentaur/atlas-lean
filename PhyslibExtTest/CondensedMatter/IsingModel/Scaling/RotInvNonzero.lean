/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvNonzero
public import Mathlib

/-!
# Tests for `Scaling.RotInvNonzero`

Axiom audit of 3 declarations (standard axioms only), and a consequence: the rotated moment is
positive too.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvNonzero

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.supportedIn_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.supportedIn_rot

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_nonzero

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_nonzero_of_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_nonzero_of_spread

open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer in
/-- For every orthogonal matrix the rotated two-point moment is positive, along the chosen spread
scales. -/
example : letI : MomentScales 3 := spreadScales (by norm_num)
    ∃ t : Fin 2 → (Fin 3 → ℝ) → ℝ, (∀ i, Continuous (t i)) ∧
    (∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') ∧
    ∀ O : Matrix (Fin 3) (Fin 3) ℝ, IsOrth O →
      0 < isingMoment (by norm_num : 2 < 3) 2 (fun _ => 18)
        fun i z => t i (O.transpose.mulVec z) := by
  obtain ⟨-, t, hc, hs, -, hpos, hO⟩ :=
    StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_nonzero
  exact ⟨t, hc, hs, fun O h => lt_of_lt_of_eq hpos (hO O h).2.symm⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvNonzero
