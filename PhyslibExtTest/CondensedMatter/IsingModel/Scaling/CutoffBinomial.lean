/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutoffBinomial

/-! Tests for `CutoffBinomial` (Qiu `sec:raw` piece 3b): the `q = 1` case of the identity in
coordinates, the shift on a point mass, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutoffBinomial

open StatMech.Ising.Scaling.CutoffBinomial

/-- `R_w` moves a point mass from `Z` to `Z + w`. -/
example (w Z : Fin 3 → ℤ) (a : ℂ) : shiftPsi w (Finsupp.single Z a) (Z + w) = a := by
  rw [shiftPsi_apply, add_sub_cancel_right, Finsupp.single_eq_same]

/-- The `q = 1` case: `(z - 1) H_ψ = (E_w - 1) H_ψ - z H_{(R_w - 1)ψ}`. -/
example (n : ℕ) (ξ : Fin 3 → ℝ) (F : (Fin 3 → ℤ) → ℂ) (w : Fin 3 → ℤ)
    (ψ : (Fin 3 → ℤ) →₀ ℂ) :
    (zw n ξ w - 1) • Hcut n ξ F ψ =
      (shiftY w - 1) (Hcut n ξ F ψ) - zw n ξ w • Hcut n ξ F ((shiftPsi w - 1) ψ) := by
  have h := binomial_cutoff n ξ F w 1 ψ
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, one_smul, pow_zero, Nat.sub_zero, Nat.sub_self] at h
  rw [h]
  simp only [neg_smul, one_apply_eq_self]
  abel

/--
info: 'StatMech.Ising.Scaling.CutoffBinomial.binomial_of_intertwine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffBinomial.binomial_of_intertwine

/--
info: 'StatMech.Ising.Scaling.CutoffBinomial.zw_smul_Hcut_shiftPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffBinomial.zw_smul_Hcut_shiftPsi

/--
info: 'StatMech.Ising.Scaling.CutoffBinomial.binomial_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffBinomial.binomial_cutoff

/--
info: 'StatMech.Ising.Scaling.CutoffBinomial.norm_iterate_fdiff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffBinomial.norm_iterate_fdiff_le

/--
info: 'StatMech.Ising.Scaling.CutoffBinomial.norm_shiftPsi_sub_one_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutoffBinomial.norm_shiftPsi_sub_one_pow_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutoffBinomial
