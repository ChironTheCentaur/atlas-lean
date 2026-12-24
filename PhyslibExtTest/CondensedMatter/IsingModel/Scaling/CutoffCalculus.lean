/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutoffCalculus

/-! Tests for `CutoffCalculus` (Qiu `sec:raw` piece 3e-4a-i): the one-coordinate case of the
expansion, the term count in `D = 3`, the `m = 1` difference bound, and an axiom audit. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutoffCalculus

open StatMech.Ising.Scaling.CutoffCalculus StatMech.Ising.Scaling.CutoffBinomial

/-- `W = {a}`: `(R_{e_a} - 1) ∏ φ = ∏ (∇ on coordinate a)`, a single term. -/
example (φ : Fin 3 → ℤ →₀ ℂ) (a : Fin 3) :
    (shiftPsi (wvec {a}) - 1) (prodCut φ) =
      prodCut fun b => if b ∈ ({a} : Finset (Fin 3)) then bdiff (φ b) else φ b := by
  rw [shiftPsi_sub_one_prodCut]
  have : nonemptySubsets ({a} : Finset (Fin 3)) = {{a}} := by
    ext T
    simp [nonemptySubsets, Finset.subset_singleton_iff]
    aesop
  rw [this, Finset.sum_singleton]

/-- In `D = 3` the `j`-fold expansion has at most `8^j` terms. -/
example (W : Finset (Fin 3)) (j : ℕ) : Multiset.card (expIdx W j) ≤ 8 ^ j := by
  simpa using card_expIdx_le W j

/-- First differences of `ψ_{q,r,n}` are `≤ 2q/n`. -/
example (q r n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) (z : ℤ) :
    |cutoff q r n (z + 1) - cutoff q r n z| ≤ 2 * q / n := by
  simpa [fwd_apply] using abs_fwd_pow_cutoff_le q r n hq hn hq z

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.cutoff_mem_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.cutoff_mem_unit

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.cutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.cutoff_eq_one

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.cutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.cutoff_eq_zero

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.abs_fwd_pow_cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.abs_fwd_pow_cutoff_le

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.abs_bwd_pow_cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.abs_bwd_pow_cutoff_le

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.exists_cutoff

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.norm_bdiff_pow_cutoffFs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.norm_bdiff_pow_cutoffFs_le

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.shiftPsi_sub_one_prodCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.shiftPsi_sub_one_prodCut

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.shiftPsi_sub_one_pow_prodCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.shiftPsi_sub_one_pow_prodCut

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.card_expIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.card_expIdx

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.card_expIdx_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.card_expIdx_le

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.mem_expIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.mem_expIdx

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.norm_expansion_term_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.norm_expansion_term_le

/--
info: 'StatMech.Ising.Scaling.CutoffCalculus.cutoff_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffCalculus.cutoff_expansion

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutoffCalculus
