/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawFamily

/-! Tests for `ContinuumLawFamily`: on `ℤ³`, the mid-plane reflection about `x₀ = 1/2` and the
half-integer shift preserve the limit law of the polynomial supported family; the symmetry group
acts on indices with the exact group law; every polynomial box test is an index; axiom audit of the
headlines. The polynomial box family is box-dense (the density rung's hypothesis). -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLawFamily

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law
open MeasureTheory Filter Topology

/-- The rational vector `(1/2, 0, 0)`. -/
def half : Fin 3 → ℚ := fun i => if i = 0 then 1 / 2 else 0

/-- The mid-plane reflection `x₀ ↦ 1 - x₀` (mirror `x₀ = 0`, then shift by `1`), as an element of
the symmetry group. -/
noncomputable def midRefl : symGroup 3 :=
  ⟨transl (fun i => ((2 • half) i : ℝ)) * mirrorElt (ChartMirror.coord (0 : Fin 3)),
    mul_mem (transl_mem_symGroup _) (mirrorElt_mem_symGroup _)⟩

/-- The mid-plane reflection preserves the limit law of the polynomial supported family. -/
example [MomentScales 3] : MeasurePreserving (lawRefl (orbitσ (SuppPolyData 3) midRefl))
    (isingLaw (suppFamily (suppPolyBase (d := 3))) (by norm_num) : Measure (ℕ → ℝ))
    (isingLaw (suppFamily (suppPolyBase (d := 3))) (by norm_num)) :=
  measurePreserving_suppσ _ _ midRefl

/-- The half-integer shift (not a lattice symmetry at any scale `n` odd) preserves the law. -/
example [MomentScales 3] : MeasurePreserving
    (lawRefl (orbitσ (SuppPolyData 3) ⟨transl (fun i => (half i : ℝ)), transl_mem_symGroup half⟩))
    (isingLaw (suppFamily (suppPolyBase (d := 3))) (by norm_num) : Measure (ℕ → ℝ))
    (isingLaw (suppFamily (suppPolyBase (d := 3))) (by norm_num)) :=
  measurePreserving_suppσ _ _ _

/-- The shift moves the test of every index by `(1/2, 0, 0)`. -/
example (j : ℕ) (z : Fin 3 → ℝ) :
    (suppFamily (suppPolyBase (d := 3))).f
        (orbitσ (SuppPolyData 3) ⟨transl (fun i => (half i : ℝ)), transl_mem_symGroup half⟩ j) z =
      (suppFamily (suppPolyBase (d := 3))).f j (z - fun i => (half i : ℝ)) := by
  rw [suppFamily_f_σ]
  exact congrArg _ (transl_inv_apply _ z)

/-- The action on indices has the exact group law. -/
example (g h : symGroup 3) :
    orbitσ (SuppPolyData 3) (g * h) = orbitσ (SuppPolyData 3) g ∘ orbitσ (SuppPolyData 3) h :=
  orbitσ_mul g h

/-- The mirror reflection of the family is the action of the mirror element. -/
example : (suppRefl (suppPolyBase (d := 3)) (ChartMirror.coord (0 : Fin 3))).θ =
    orbitσ (SuppPolyData 3) ⟨mirrorElt (ChartMirror.coord (0 : Fin 3)), mirrorElt_mem_symGroup _⟩ :=
  rfl

/-- The mirror is an involution of the index set. -/
example (j : ℕ) : (suppRefl (suppPolyBase (d := 3)) (ChartMirror.coord (0 : Fin 3))).θ
    ((suppRefl (suppPolyBase (d := 3)) (ChartMirror.coord (0 : Fin 3))).θ j) = j :=
  (suppRefl _ _).invol j

/-- The polynomial box test `z₀² · min(1, 5 max(z₀, 0))` of radius `2` is an index of the box
family. -/
example : ∃ j, (boxFamily (boxPolyBase (d := 3))).A j = 2 ∧
    (boxFamily (boxPolyBase (d := 3))).f j =
      boxPolyTest 2 (MvPolynomial.X (0 : Fin 3) ^ 2) (some (ChartMirror.coord 0, 5)) :=
  exists_index_boxPoly (by norm_num) _ _

/-- The polynomial box family is box-dense for the diagonal mirror `x₀ = x₁` of `ℤ³`. -/
example : (boxFamily (boxPolyBase (d := 3))).IsBoxDense
    (ChartMirror.diag (0 : Fin 3) 1 (by decide)).real :=
  isBoxDense_boxPoly _

/--
info: 'StatMech.Ising.Scaling.Law.isBoxDense_boxPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isBoxDense_boxPoly

/--
info: 'StatMech.Ising.Scaling.Law.dense_range_polyC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dense_range_polyC

/--
info: 'StatMech.Ising.Scaling.Law.measurePreserving_lawRefl_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_lawRefl_of_shift

/--
info: 'StatMech.Ising.Scaling.Law.map_restrict_eq_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms map_restrict_eq_of_shift

/--
info: 'StatMech.Ising.Scaling.Law.measurePreserving_suppσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_suppσ

/--
info: 'StatMech.Ising.Scaling.Law.measurePreserving_boxσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_boxσ

/--
info: 'StatMech.Ising.Scaling.Law.measurePreserving_orbitσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms measurePreserving_orbitσ

/--
info: 'StatMech.Ising.Scaling.Law.orbitRefl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms orbitRefl

/--
info: 'StatMech.Ising.Scaling.Law.exists_index_boxPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_index_boxPoly

/--
info: 'StatMech.Ising.Scaling.Law.suppPolyBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms suppPolyBase

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumLawFamily
