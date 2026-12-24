/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenQBound
public import Mathlib

/-!
# Tests for `Scaling.EvenQBound`

Axiom audit of the headlines (standard axioms only), and the pinned shape of the conclusion
(`EvenQBounded` of AngularPinned, unchanged).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenQBound

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.twoConfig_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoConfig_sep

/--
info: 'StatMech.Ising.Scaling.AngularInduction.sep_twoPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sep_twoPoint

/--
info: 'StatMech.Ising.Scaling.AngularInduction.evenQr_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQr_bounded

/--
info: 'StatMech.Ising.Scaling.AngularInduction.evenQBounded_of_sepUniformBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQBounded_of_sepUniformBound

/-- The conclusion is `EvenQBounded` exactly as AngularPinned states it. -/
example {d : ℕ} {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) :
    EvenQBounded hij S ↔
      ∀ m (c : TwoConfig d m i j) (θ : ℝ), ∃ C : ℝ, ∀ r > 0, ‖evenQr hij S m c r θ‖ ≤ C :=
  Iff.rfl

/-- The input is the order-0 diameter-independent bound, as pinned. -/
example {d : ℕ} (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) :
    SepUniformBound S ↔ ∀ n (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ x : Fin n → Fin d → ℝ,
      (∀ a b, a ≠ b → δ ≤ dist (x a) (x b)) → |S n x| ≤ C :=
  Iff.rfl

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenQBound
