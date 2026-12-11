/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ComplexDetailedBalance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! Tests for symmetry of balanced fluxes with the cycle property.

* The two-vertex flux `F 0 1 = F 1 0 = 1` is balanced and has no cycle of length `≥ 3`, so
  `flux_symm` applies (non-vacuity of the hypotheses).
* The cycle extraction on `Fin 3` with `R a b := b = a + 1` (the walk `n ↦ n mod 3`) returns a
  cycle of length at least three. -/

namespace MathlibExtTest.Biology.Dynamics.ComplexDetailedBalance

open MathlibExt.Biology.Dynamics.ComplexDetailedBalance

/-- A flux on two vertices with value `1` off the diagonal and `0` on it. -/
def twoFlux : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1

/-- **Non-vacuity witness.** The hypotheses of `flux_symm` hold for `twoFlux`: it is balanced,
has symmetric support, and the cycle condition is vacuous on two vertices. -/
theorem twoFlux_symm : ∀ i j, twoFlux i j = twoFlux j i :=
  flux_symm twoFlux
    (fun i j => by unfold twoFlux; split_ifs <;> norm_num)
    (fun i j h => by simpa [twoFlux, eq_comm] using h)
    (fun i => by fin_cases i <;> simp [twoFlux, Fin.sum_univ_two])
    (fun m v hv _ => absurd (Fintype.card_le_of_injective v hv) (by simp))

/-- Cycle extraction on the 3-cycle `0 → 1 → 2 → 0`. -/
example : ∃ (m : ℕ) (v : Fin (m + 3) → Fin 3), Function.Injective v ∧
    ∀ i, v (i + 1) = v i + 1 :=
  exists_injective_cycle (fun a b : Fin 3 => b = a + 1)
    (fun a h => by fin_cases a <;> simp_all)
    (fun a b h h' => by subst h; fin_cases a <;> simp_all)
    (fun n => Fin.ofNat 3 n) (fun n => by ext; simp [Fin.val_add, Nat.add_mod])

end MathlibExtTest.Biology.Dynamics.ComplexDetailedBalance
