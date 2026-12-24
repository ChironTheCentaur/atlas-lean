/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkBand
public import Mathlib

/-!
# Tests for `Scaling.SepShrinkBand`

Axiom audit of the headlines (standard axioms only), and a check that `extConst_pinned` and
`extBand_pinned` fill the `extConst` and `extBand` fields of `PinnedInputs` (#1202) as stated.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkBand

open StatMech.Ising.Scaling.SepExtension

/--
info: 'StatMech.Ising.Scaling.SepExtension.evenQr_shift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQr_shift_eq_zero

/--
info: 'StatMech.Ising.Scaling.SepExtension.integral_evenShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_evenShift

/--
info: 'StatMech.Ising.Scaling.SepExtension.evenShift_eq_zero_of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenShift_eq_zero_of_base

/--
info: 'StatMech.Ising.Scaling.SepExtension.isOpen_evenU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isOpen_evenU

/--
info: 'StatMech.Ising.Scaling.SepExtension.evenU_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenU_nonempty

/--
info: 'StatMech.Ising.Scaling.SepExtension.evenShift_on_evenU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenShift_on_evenU

/--
info: 'StatMech.Ising.Scaling.SepExtension.extBand_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extBand_pinned

open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.SepDensity in
/-- The two theorems have exactly the types of the pinned fields: replace them in any
`PinnedInputs`. -/
example {d : ℕ} [StatMech.Ising.Scaling.MomentScales d]
    (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity hd n (S n))
    (han : ∀ n, AnalyticOnNhd ℝ (S n) (sepSet d n)) {i j : Fin d} (hij : i ≠ j)
    (hB : EvenQBounded hij S) (A : PinnedInputs hd S hij) : PinnedInputs hd S hij :=
  { A with extConst := extConst_pinned hd S hS han hij,
           extBand := extBand_pinned hd S hS han hij hB }

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkBand
