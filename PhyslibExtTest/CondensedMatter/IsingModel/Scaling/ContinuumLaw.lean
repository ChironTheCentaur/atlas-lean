/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLaw

/-! Tests for `ContinuumLaw`: the limit law on `ℤ³` has nonzero two-point function, its first
coordinate has finite fourth moment, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLaw

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law
open MeasureTheory Filter Topology

/-- Under the limit law on `ℤ³`, `𝔼[X(f)²] ≥ 8` for a bounded continuous `0 ≤ f`, `f = 1` on
`[-2, 2]^3` (smeared with box radius `2`): the law is the stack's limit moment functional, which
is nonzero. -/
example [MomentScales 3] (T : TestFamily 3) (hA : T.A 0 = 2) (hf0 : ∀ y, 0 ≤ T.f 0 y)
    (hf1 : ∀ y, (∀ i, |y i| ≤ 2) → T.f 0 y = 1) :
    (8 : ℝ) ≤ ∫ x, x 0 * x 0 ∂(isingLaw T (by norm_num) : Measure (ℕ → ℝ)) := by
  have h := integral_prod_eval T (by norm_num : 2 < 3) (k := 2) (fun _ => 0)
  simp only [Fin.prod_univ_two] at h
  rw [h]
  have := limit_second_moment_ge (d := 3) (by norm_num) (tendsto_isingSubseq (by norm_num))
    (A := 2) le_rfl hf0 hf1
    (tendsto_isingMoment (by norm_num) (fun _ => T.cont 0) (fun _ => by norm_num))
  rw [hA]
  norm_num at this; exact this

/-- Every absolute moment of a coordinate is finite under the limit law. -/
example [MomentScales 3] (T : TestFamily 3) :
    Integrable (fun x : ℕ → ℝ => |x 0| ^ (4 : ℝ)) (isingLaw T (by norm_num) : Measure (ℕ → ℝ)) :=
  integrable_abs_rpow T _ 0 (by norm_num)

/--
info: 'StatMech.Ising.Scaling.Law.isTight_latticeLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isTight_latticeLaw

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_lawSubseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_lawSubseq

/--
info: 'StatMech.Ising.Scaling.Law.integral_prod_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_prod_eval

/--
info: 'StatMech.Ising.Scaling.Law.integral_abs_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_abs_rpow_le

/--
info: 'StatMech.Ising.Scaling.Law.ae_eval_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ae_eval_eq_add

/--
info: 'StatMech.Ising.Scaling.Law.measurePreserving_of_latticeLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_of_latticeLaw

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLaw
