/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RealAxisPairing
public import Mathlib

/-!
# Tests for `Scaling.RealAxisPairing`

Necessity control (backs the FALSE-statement plant `p+q -> p-q` of the gate): the two phases at
the same central position multiply to the phase of `p + q`, not of `p - q`
(`p = q = (1,0)`, `A = (1,0)`: `e^{iπ} ≠ e^0`).

Consistency control: the hypotheses of `realAxisPairing_of_slabAverage` are jointly satisfiable
(`H = ℂ`, `ρ = 0`, zero outer families, `Q = 0`).

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RealAxisPairing

open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.OddOrder
open Complex Set MeasureTheory
open scoped Real

/-- Control: the central index is `p + q`; `p - q` is false. -/
example : offsetChar (1, 0) (1, 0) * offsetChar (1, 0) (1, 0) ≠
    offsetChar ((1, 0) - (1, 0)) (1, 0) := by
  rw [offsetChar_add]
  simp only [offsetChar, Prod.mk_add_mk, sub_self]
  norm_num

/-- Consistency: the hypotheses of `realAxisPairing_of_slabAverage` can all hold. -/
example : RealAxisPairing (fun _ => (0 : ℂ)) 0 (0 : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
    (blockOp (fun _ => (0 : ℝ)) (fun _ => (0 : ℂ →L[ℂ] ℂ)))
    (offsetCoeff (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℂ)))
    (offsetCoeff (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℂ))) 1 := by
  have hd : OffsetFourierDecay (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℂ)) 1 1 0 := by
    intro i
    have h0 : offsetCoeff (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℂ)) i = fun _ => 0 := by
      funext z; simp [offsetCoeff]
    rw [h0]
    exact ⟨diffContOnCl_const, fun z _ _ => by simp⟩
  have hc : CutoffReal (fun _ => (1 : ℝ)) (fun _ _ => (0 : ℂ)) 1 1 := fun x _ =>
    ⟨by simp only [smul_zero]; exact continuous_const, by simp⟩
  exact realAxisPairing_of_slabAverage 0 (integrable_zero _ _ _) (by simp) (by simp)
    aestronglyMeasurable_const (K := 0) (by simp) (by norm_num) le_rfl zero_le_one hc hc hd hd
    (fun x _ => by simp)

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.offsetChar_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetChar_add

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.offsetCoeff_eq_torusCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetCoeff_eq_torusCoeff

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.hasSum_offsetCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_offsetCoeff

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.hasSum_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_pairing

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.summable_offsetCoeff_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_offsetCoeff_of_decay

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.realAxisPairing_of_slabAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms realAxisPairing_of_slabAverage

/--
info: 'StatMech.Ising.Scaling.RealAxisPairing.eq_one_of_slabAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one_of_slabAverage

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RealAxisPairing
