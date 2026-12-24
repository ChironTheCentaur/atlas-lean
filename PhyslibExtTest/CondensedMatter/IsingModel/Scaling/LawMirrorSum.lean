/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawMirrorSum
public import Mathlib

/-!
# Tests for `Scaling.LawMirrorSum`

Necessity controls:
* the periodicity hypothesis `hQ` of `framesP_real` is not automatic: `sin` is not `π/2`-periodic;
* the quarter-turn signs sit on `i`, not on `j`: with the signs on `j` the identity
  `qRot_add_pi_div_two` fails at `θ = 0`, `z = e_i` (backs the FALSE plant of the gate);
* the class representatives: `frameClass 0 = false`, `frameClass (π/4) = true`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawMirrorSum

open StatMech.Ising.Scaling.LawMirrorSum StatMech.Ising.Scaling.Transfer

/-- Control: `sin` is not `π/2`-periodic, so `hQ` is a real hypothesis. -/
example : ¬ Function.Periodic Real.sin (Real.pi / 2) := by
  intro h
  have := h 0
  simp at this

/-- Control: signs on `j` give a different map (at `θ = 0`, `z = e_0`, coordinate `1`). -/
example : qRot (0 : Fin 2) 1 (0 + Real.pi / 2) (Pi.single 0 1) ≠
    (qRot (0 : Fin 2) 1 0 ∘ signedPermR (Equiv.swap 0 1) (quarterSigns 1)) (Pi.single 0 1) := by
  intro h
  have := congrFun h 1
  simp [qRot, signedPermR, quarterSigns] at this
  norm_num at this

example : frameClass 0 = false := by
  unfold frameClass
  refine @decide_eq_false _ (Classical.propDecidable _) ?_
  rintro ⟨n, hn⟩
  have h : ((2 * n + 1 : ℤ) : ℝ) = 0 := by
    have := Real.pi_pos
    push_cast
    nlinarith [hn]
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h
  omega

example : frameClass (Real.pi / 4) = true := by
  unfold frameClass
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨0, by simp⟩

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.map_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms map_sqrt

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.map_sqrt_star_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms map_sqrt_star_mul_self

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.mapₗᵢₑ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.mapₗᵢₑ

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.term_mapₗᵢₑ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.term_mapₗᵢₑ

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.pairing_mapₗᵢₑ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.pairing_mapₗᵢₑ

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.slabAbs_sumD_pow_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.slabAbs_sumD_pow_inj

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.toSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.toSum

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.term_toSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.term_toSum

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.pairing_toSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.pairing_toSum

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.exists_eq_repFrame_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_eq_repFrame_add

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.framesP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms framesP

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.framesP_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms framesP_cauchy

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.framesP_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms framesP_real

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.periodic_rotMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms periodic_rotMoment

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.qRot_add_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qRot_add_pi_div_two

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.periodic_qRotMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms periodic_qRotMoment

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OddOrder.ChartPairing.weaken

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.qRot_neg_add_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qRot_neg_add_pi_div_two

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.configQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms configQ

/--
info: 'StatMech.Ising.Scaling.LawMirrorSum.periodic_configQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms periodic_configQ

/-- Control: in Qiu's convention the signs sit on `j`; signs on `i` fail at `θ = 0`, `z = e_0`. -/
example : qRot (0 : Fin 2) 1 (-(0 + Real.pi / 2)) (Pi.single 0 1) ≠
    (qRot (0 : Fin 2) 1 (-0) ∘ signedPermR (Equiv.swap 0 1) (quarterSigns 0)) (Pi.single 0 1) := by
  intro h
  have := congrFun h 1
  simp [qRot, signedPermR, quarterSigns] at this
  norm_num at this

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawMirrorSum
