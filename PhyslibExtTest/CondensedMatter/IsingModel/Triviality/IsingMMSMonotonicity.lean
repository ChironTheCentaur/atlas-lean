/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity`

* Finite MMS with edges across the plane, and the `½ ⟨s_a s_b⟩` identity.
* Bond planes: step-one monotonicity `G(x + e_i) ≤ G(x)` for `x_i ≥ 0`.
* Shell ordering `G(n, …, n) ≤ G(x) ≤ G(n e_{i₀})`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity

open StatMech StatMech.Ising StatMech.Ising.Triviality StatMech.Lattice

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : MMSCrossReflection G) (β h : ℝ) (a b : V) :
    isingExpectation G β h (fun σ => spin σ a * spin σ b) -
        isingExpectation G β h (fun σ => spin σ a * spin σ (R.ρ b)) =
      (1 / 2) * isingExpectation G β h (fun σ => R.sDiff σ a * R.sDiff σ b) :=
  R.expect_sub_eq_half β h a b

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : MMSCrossReflection G) (β : ℝ) (hβ : 0 ≤ β) (a b : V) (ha : R.ht a ≤ 0)
    (hb : R.ht b ≤ 0) :
    0 ≤ isingExpectation G β 0 (fun σ => R.sDiff σ a * R.sDiff σ b) :=
  R.expect_sDiff_nonneg β hβ ha hb

example (β : ℝ) (hβ : 0 ≤ β) (x : Site 4) (i : Fin 4) (hx : 0 ≤ x i) :
    freePhysTwoPoint 4 β (Function.update x i (x i + 1)) ≤ freePhysTwoPoint 4 β x :=
  freePhysTwoPoint_update_succ_le hβ x i hx

/-- Step one along the axis in `d = 3`: `G((k + 1) e₀) ≤ G(k e₀)` (the base had only `k + 2`). -/
example (β : ℝ) (hβ : 0 ≤ β) (k : ℤ) (hk : 0 ≤ k) :
    freePhysTwoPoint 3 β ![k + 1, 0, 0] ≤ freePhysTwoPoint 3 β ![k, 0, 0] := by
  have h := freePhysTwoPoint_update_succ_le hβ ![k, 0, 0] 0 (by simpa using hk)
  have he : Function.update ![k, 0, 0] (0 : Fin 3) (k + 1) = ![k + 1, 0, 0] := by
    funext j; fin_cases j <;> simp
  simpa [he] using h

example (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (x : Site 4) (hx : ∀ k, |x k| ≤ n) (i : Fin 4)
    (hi : |x i| = n) :
    freePhysTwoPoint 4 β (fun _ => (n : ℤ)) ≤ freePhysTwoPoint 4 β x ∧
      freePhysTwoPoint 4 β x ≤ freePhysTwoPoint 4 β (Pi.single 0 (n : ℤ)) :=
  freePhysTwoPoint_shell hβ n x hx i hi 0

example (β : ℝ) (hβ : 0 ≤ β) {x y : Site 4} (h : ∀ k, |x k| ≤ |y k|) :
    freePhysTwoPoint 4 β y ≤ freePhysTwoPoint 4 β x :=
  freePhysTwoPoint_le_of_abs_le hβ h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity
