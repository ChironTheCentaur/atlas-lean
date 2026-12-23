/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.HolomorphicSemigroup
public import Mathlib

/-!
# Tests for `Scaling.HolomorphicSemigroup`

* Necessity control for `Re z > 0` in the contraction bound: `‖(1/2)^(-1)‖ = 2 > 1`.
* Necessity control for the vanishing of the cutoff: in `A = ℂ` with `S = 1`, `ψ = 1`, `c = L = 1`,
  `‖ψ(S) S^c‖ = 1 > e^{-1}`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.HolomorphicSemigroup

open StatMech.Ising.Scaling.ReflectionSemigroup

/-- Control: without `Re z > 0` the scalar power is not a contraction. -/
example : ¬ ‖(((1 / 2 : ℝ)) : ℂ) ^ (-1 : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  norm_num

/-- Control: `hol 1 1 = 1` in `ℂ`. -/
theorem hol_one_one : hol (1 : ℂ) 1 = 1 := by
  have h := cfc_algebraMap (A := ℂ) (1 : ℂ) (cpowRe 1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [hol, h]
  simp [cpowRe]

/-- Control: the cutoff must vanish above `e^{-L}`; `ψ = 1` violates the tail bound. -/
example : ¬ ‖cfc (fun _ : ℂ => (1 : ℂ)) (1 : ℂ) * hol (1 : ℂ) ((1 : ℝ) : ℂ)‖ ≤
    Real.exp (-((1 : ℝ) * 1)) := by
  rw [Complex.ofReal_one, hol_one_one, cfc_const_one ℂ (1 : ℂ), mul_one, norm_one]
  have : Real.exp (-((1 : ℝ) * 1)) < 1 := by
    exact Real.exp_lt_one_iff.2 (by norm_num)
  linarith

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.hasDerivAt_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_hol

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.Q_eq_Qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.Q_eq_Qc

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_cfc_mul_hol_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_cfc_mul_hol_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.norm_Qc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.norm_Qc_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.Qc_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.Qc_add

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.differentiableOn_inner_Qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.differentiableOn_inner_Qc

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.nnrpow_eq_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms nnrpow_eq_hol

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_iteratedDeriv_hol_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_iteratedDeriv_hol_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.norm_iteratedDeriv_Qc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.norm_iteratedDeriv_Qc_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.HolomorphicSemigroup
