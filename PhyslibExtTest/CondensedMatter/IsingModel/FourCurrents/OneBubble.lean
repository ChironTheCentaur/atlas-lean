/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.OneBubble
public import Mathlib

/-!
# Tests for `FourCurrents.OneBubble`

Axiom audit (standard axioms only) and a use of the inequality.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.OneBubble

/--
info: 'StatMech.Ising.FourCurrents.hasSum_meetCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.hasSum_meetCount

/--
info: 'StatMech.Ising.FourCurrents.hasSum_visitPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.hasSum_visitPairs

/--
info: 'StatMech.Ising.FourCurrents.one_bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.FourCurrents.one_bubble

open StatMech.Ising.FourCurrents StatMech.Ising.Triviality in
/-- Negativity of the truncated four-point function, when the right factor is positive. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} {J : Sym2 V → ℝ} (hβ : 0 ≤ β) (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {x : Colour → V}
    (hx : Function.Injective x)
    (h : 0 < treePairs G β J x (fun _ => 1) + treePairs G β J (flip x) fun _ => 1) :
    ursell4 G β J (x (false, false)) (x (true, false)) (x (false, true)) (x (true, true)) ≤ 0 := by
  have h1 := (sq_nonneg _).trans (one_bubble G hβ hJ hx (b := fun _ => 1) fun _ => zero_le_one)
  linarith [nonneg_of_mul_nonneg_left h1 h]

end PhyslibExtTest.CondensedMatter.IsingModel.FourCurrents.OneBubble
