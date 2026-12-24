/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.DingSongSun
public import Mathlib

/-!
# Tests for `DingSongSun`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.DingSongSun

/--
info: 'StatMech.Ising.DingSongSun.expJ_spin_add_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.DingSongSun.expJ_spin_add_sub_le

/--
info: 'StatMech.Ising.DingSongSun.cov_le_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.DingSongSun.cov_le_zero_field

/--
info: 'StatMech.Ising.DingSongSun.expJ_spin_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.DingSongSun.expJ_spin_mul_sq_le

open StatMech.Ising StatMech.Sharpness

/-- One edge with the signed field `(1, -1)`. -/
example : expJ {s((0 : Fin 2), 1)} (fun _ => 1) ![1, -1] (fun s => spin s 0 * spin s 1) -
    expJ {s((0 : Fin 2), 1)} (fun _ => 1) ![1, -1] (fun s => spin s 0) *
      expJ {s((0 : Fin 2), 1)} (fun _ => 1) ![1, -1] (fun s => spin s 1) ≤
    expJ {s((0 : Fin 2), 1)} (fun _ => 1) 0 (fun s => spin s 0 * spin s 1) :=
  DingSongSun.cov_le_zero_field _ _ (fun _ _ => zero_le_one) _ 0 1

/-- At `g = 0` the main inequality is an equality, so its constant is sharp. -/
example {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (h : V → ℝ) (o : V) :
    expJ E J (0 + h) (fun s => spin s o) - expJ E J (0 - h) (fun s => spin s o) =
      expJ E J h (fun s => spin s o) - expJ E J (-h) (fun s => spin s o) := by
  rw [zero_add, zero_sub]

end PhyslibExtTest.CondensedMatter.IsingModel.DingSongSun
