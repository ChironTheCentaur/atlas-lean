/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent

/-! Tests for `ContinuumOSDeriv` and `ContinuumOSTangent` (rung M4b): strong continuity and the
derivative law of the tangential group of `ℤ³`'s continuum limit, and the axiom audit of the
headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.MirrorSum

/-- Strong continuity holds for every vector of the coordinate-mirror OS space, unconditionally. -/
example [StatMech.Ising.Scaling.MomentScales 3]
    (w : isingSum false) : Continuous fun y : ℝ => isingSumUi y false w :=
  continuous_isingSumUi_apply false w

/-- The derivative law in the diagonal frame of `ℤ³` (normal `e₀ - e₁`, tangent `e₀ + e₁`). -/
example [StatMech.Ising.Scaling.MomentScales 3]
    {k B : ℕ} {f g : Fin k → (Fin 3 → ℝ) → ℝ} (hf : ∀ j, GoodT _ B (f j))
    (hg : ∀ j, GoodT _ B (g j))
    (hfg : ∀ j z (s : ℝ), HasDerivAt (fun s : ℝ => f j (z + s • diagF3.m))
      (g j (z + s • diagF3.m)) s) (y₀ : ℝ) :
    HasDerivAt (fun y => isingU diagF3 y (hvec (CMono.of f (GoodT.tests hf))))
      (isingU diagF3 y₀ (-∑ i, hvec (CMono.of _ (GoodT.tests (GoodT.update hf i (hg i)))))) y₀ :=
  hasDerivAt_isingU_hvec diagF3 hf hg hfg y₀

/-- Necessity control: with the opposite sign the derivative law is false for a nonzero derivative
term, since a vector equal to its own negative is zero. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} {D : E}
    (h1 : HasDerivAt u D 0) (h2 : HasDerivAt u (-D) 0) : D = 0 := by
  have := h1.unique h2
  have h : (2 : ℝ) • D = 0 := by rw [two_smul]; nth_rw 2 [this]; exact add_neg_cancel D
  simpa using h

/--
info: 'StatMech.Ising.Scaling.Transfer.hvec_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hvec_slot

/--
info: 'StatMech.Ising.Scaling.Transfer.norm_hvec_mix_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_hvec_mix_sub_le

/--
info: 'StatMech.Ising.Scaling.Transfer.GoodT.diffQuot_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GoodT.diffQuot_modulus

/--
info: 'StatMech.Ising.Scaling.Transfer.tanU_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tanU_tendsto

/--
info: 'StatMech.Ising.Scaling.Transfer.continuous_tanU_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_tanU_apply

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_tanU_hvec_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_tanU_hvec_zero

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_tanU_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_tanU_hvec

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_isingU_hvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_isingU_hvec

/--
info: 'StatMech.Ising.Scaling.Transfer.isingSum_inputs'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingSum_inputs'

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent
