/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallInterMixingPZ
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallInterMixingPZ`

* Paley–Zygmund for an event on a two-point space.
* The adaptive window step grows at least like `t ↦ t⁴ + 1`.
* The moment Prop gives the two-source mixing Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallInterMixingPZ

open Filter Finset
open StatMech.Ising.Triviality

/-- Paley–Zygmund on a two-point space with a count that is `1` on one point. -/
example : wInt (fun _ : Bool => (1 : ℝ)) (fun b => if b then (1 : ℝ) else 0) ^ 2 ≤
    wInt (fun _ : Bool => (1 : ℝ)) (fun b => if b = true then 1 else 0) *
      wInt (fun _ : Bool => (1 : ℝ)) (fun b => (if b then (1 : ℝ) else 0) ^ 2) :=
  wInt_paley_zygmund_event Summable.of_finite (fun _ => zero_le_one)
    (C := 1) (fun b => by cases b <;> simp) (fun b => by cases b <;> simp) (fun b => b = true)
    (fun b hb => by cases b <;> simp_all)

/-- The adaptive step is at least `t⁴ + 1`. -/
example (t : ℕ) : t ^ 4 + 1 ≤ pzSubNext t := (pzSubNext_spec t).2.2

/-- The moment Prop gives the two-source mixing Prop with `c₁ = 1/K`. -/
example {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r wlo whi : ℕ → ℕ → ℕ → ℕ}
    {δm : ℕ → ℕ → ℝ} (h : InfVol4BallPZMoments2 T ρout M r wlo whi (fun _ _ => 1) 2 δm) :
    InfVol4BallInterMixing2 T ρout M r (1 / 2) (fun _ _ => 0) δm :=
  ballInterMixing2_of_pzMoments (fun _ _ => one_pos) two_pos h

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallInterMixingPZ
