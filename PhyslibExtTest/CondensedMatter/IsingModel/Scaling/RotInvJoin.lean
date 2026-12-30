/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvJoin
public import Mathlib

/-!
# Tests for `Scaling.RotInvJoin`

Axiom audit of 2 declarations (standard axioms only), and the headline with `MomentRotInv` unfolded.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvJoin

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pinnedEq_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pinnedEq_ising

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_holds

open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer in
/-- The headline, written out. -/
example [MomentScales 3] (k : ℕ) (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : IsOrth O) (A A' : Fin k → ℕ)
    (hA : ∀ i, 1 ≤ A i) (hA' : ∀ i, 1 ≤ A' i) (t : Fin k → (Fin 3 → ℝ) → ℝ)
    (hc : ∀ i, Continuous (t i))
    (hs : ∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y')
    (h1 : ∀ i, SupportedIn (A i : ℝ) (t i))
    (h2 : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) :
    isingMoment (by norm_num : 2 < 3) k A' (fun i z => t i (O.transpose.mulVec z)) =
      isingMoment (by norm_num : 2 < 3) k A t :=
  StatMech.Ising.Scaling.Law.TwoSep.momentRotInv_ising3_holds k O hO A A' hA hA' t hc hs h1 h2

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvJoin
