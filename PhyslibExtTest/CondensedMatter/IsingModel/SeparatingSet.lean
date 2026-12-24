/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.SeparatingSet
public import Mathlib

/-!
# Tests for `SeparatingSet`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.SeparatingSet

/--
info: 'StatMech.Ising.SeparatingSet.exists_prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.SeparatingSet.exists_prediction

/--
info: 'StatMech.Ising.SeparatingSet.exists_two_mul_spinCov_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.SeparatingSet.exists_two_mul_spinCov_le_div

/--
info: 'StatMech.Ising.SeparatingSet.two_mul_spinCov_le_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.SeparatingSet.two_mul_spinCov_le_of_forall

/--
info: 'StatMech.Ising.SeparatingSet.site_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.SeparatingSet.site_lower_bound

open StatMech.Ising.SeparatingSet

/-- The path `0 - 1 - 2` with the middle vertex as separating set. -/
example (E : Finset (Sym2 (Fin 3))) (hE : E = {s(0, 1), s(1, 2)}) (K : ℝ) (hK : 0 ≤ K) :
    ∃ b : Fin 3 → ℝ, b ≠ 0 ∧ (∀ x ∉ ({1} : Finset (Fin 3)), b x = 0) ∧
      2 * spinCov E (fun _ => K) (Pi.single 0 1) (Pi.single 2 1) ≤
        spinCov E (fun _ => K) b (Pi.single 0 1 + Pi.single 2 1) ^ 2 /
          spinCov E (fun _ => K) b b := by
  refine exists_two_mul_spinCov_le_div (by subst hE; decide) (fun _ _ => hK) (by simp) {0} ?_
    (fun x => ?_) (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
  · subst hE
    have : ∀ x y : Fin 3, s(x, y) ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) →
        x ∉ ({1} : Finset (Fin 3)) → y ∉ ({1} : Finset (Fin 3)) → (x = 0 ↔ y = 0) := by decide
    exact this
  · by_cases h : x = 0 <;> simp [h]
  · by_cases h : x = 2 <;> simp [h]
  · exact Pi.single_eq_of_ne hx _
  · rw [Set.mem_singleton_iff] at hx
    subst hx; simp

end PhyslibExtTest.CondensedMatter.IsingModel.SeparatingSet
