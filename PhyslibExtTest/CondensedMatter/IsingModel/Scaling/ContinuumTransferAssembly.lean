/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferAssembly

/-! Tests for `ContinuumTransferAssembly`: the `ℤ³` instance of the assembled continuum moment
field, two of its fields used directly, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferAssembly

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer

/-- The critical `ℤ³` limit moments form a continuum moment field. -/
example [MomentScales 3] : ContinuumMomentField 3 (isingMoment (d := 3) (by norm_num)) :=
  isingMoment_continuumMomentField (by norm_num)

/-- The two-point limit moment on `ℤ³` is invariant under swapping the first two coordinates. -/
example [MomentScales 3] {A : Fin 2 → ℕ} (hA : ∀ i, 1 ≤ A i) {f : Fin 2 → (Fin 3 → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    isingMoment (d := 3) (by norm_num) 2 A
        (fun i => f i ∘ signedPermR (Equiv.swap 0 1) (fun _ => 1)) =
      isingMoment (d := 3) (by norm_num) 2 A f :=
  (isingMoment_continuumMomentField (d := 3) (by norm_num)).signedPerm 2 A f _ _ hf hA

/--
info: 'StatMech.Ising.Scaling.Transfer.isingMoment_continuumMomentField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isingMoment_continuumMomentField

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.continuumMomentField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.continuumMomentField

/--
info: 'StatMech.Ising.Scaling.Transfer.isMomentLimit_isingMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isMomentLimit_isingMoment

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferAssembly
