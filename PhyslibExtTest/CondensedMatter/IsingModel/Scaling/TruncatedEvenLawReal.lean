/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawReal
public import Mathlib

/-!
# Tests for `Scaling.TruncatedEvenLawReal`

* `constEdge` does not depend on the angle.
* The tails decrease with the level, and the tail of a bounded block vanishes above its bound.
* Axiom audit of the lemmas and the headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawReal

open StatMech.Ising.Scaling.TruncatedEvenLawReal StatMech.Ising.Scaling.TruncatedLawCost

example (e : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ) (i p : Fin 2 → ℤ) (z w : ℂ) :
    constEdge e i p z = constEdge e i p w := rfl

example (B : ℕ → ℂ) (ω : ℕ) : ‖tail B 7 ω‖ ≤ ‖tail B 3 ω‖ := norm_tail_anti B (by norm_num) ω

example (L : ℕ) (ω : ℕ) : tail (fun _ : ℕ => (1 : ℂ)) L ω = 0 := by
  have h1 : ¬ lev L < ‖(1 : ℂ)‖ := by rw [norm_one]; unfold lev; linarith
  simp only [tail, h1, ite_false]

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_term

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.exists_term_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.exists_term_majorant

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_blockFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_blockFn

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_tsum_blockFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_tsum_blockFn

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.norm_tail_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.norm_tail_anti

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_eLpNorm_tail_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_eLpNorm_tail_mul

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.memLp_two_mul_of_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.memLp_two_mul_of_four

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_edgeLim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_edgeLim

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_dyadic_of_edges_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.tendsto_dyadic_of_edges_qiu

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.D_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.D_coe

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.norm_D_sub_coe_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.norm_D_sub_coe_le

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.cauchySeq_D_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.cauchySeq_D_coe

/--
info: 'StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.tendsto_Dlim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.tendsto_Dlim

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawReal
