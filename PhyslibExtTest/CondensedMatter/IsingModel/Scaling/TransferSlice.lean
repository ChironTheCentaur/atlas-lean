/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferSlice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepCritical

/-! Tests for `TransferSlice` (Qiu `sec:raw` piece 3e-3a): the slice applied to the unconditional
axial step at `β_c`, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferSlice

open StatMech.Ising.Scaling.TransferSlice StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Lattice StatMech.Ising.Scaling.LatticeReflection MeasureTheory Metric

variable {d : ℕ}

/-- The slice for the axial step `τ_{e_i}` above `x_i = h` (unconditional at `β_c`). -/
example (hd : 2 < d) [Fact (2 < d)] (i : Fin d) (h : ℤ) (a c : Lp ℂ 2 (critFree d)) (ℓ : ℕ)
    (ha : (⇑(axialStepCrit hd i h).U')^[ℓ] (axialR hd i h a) ∈ axialV i h)
    (hc : (⇑(axialStepCrit hd i h).U')^[ℓ] c ∈ axialV i h) {u : ℝ} {n : ℕ} (hn : 0 < n)
    (h8 : 8 * u * n < 2 * ℓ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 (8 * u)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤ ‖a‖ * ‖c‖) ∧
      ∀ j : ℤ, -(2 * ℓ : ℤ) < j → f (((j : ℝ) / n : ℝ) : ℂ) =
        @inner ℂ _ _ a (stepL2 hd (j • Pi.single i 1) c) :=
  exists_slice hd (axialStepCrit hd i h) (Pi.single i 1) (fun _ => rfl) (fun _ => rfl) a c ℓ ha hc
    hn h8

/--
info: 'StatMech.Ising.Scaling.TransferSlice.inner_S_pow_eq_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TransferSlice.inner_S_pow_eq_shift

/--
info: 'StatMech.Ising.Scaling.TransferSlice.exists_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TransferSlice.exists_slice

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TransferSlice
