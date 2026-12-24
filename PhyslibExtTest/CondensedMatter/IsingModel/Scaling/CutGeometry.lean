/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutGeometry

/-! Tests for `CutGeometry` (Qiu `sec:raw` piece 3d): the 3d statement on two points of `ℝ³`, a
necessity control for nonconstancy in the box lemma, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutGeometry

open StatMech.Ising.Scaling.CutGeometry

/-- The statement applies to two distinct points of `ℝ³` (non-vacuous). -/
example : ∃ b : Idx 2 → Fin 3 → ℤ, ∀ t, IsAllowedNormal (b t) t.2.2 := by
  obtain ⟨b, R, g, hb, -⟩ := exists_cut_box (k := 2) ![0, Pi.single 0 1]
    (fun i j h => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrFun h 0) (by simp)
      · exact absurd (congrFun h 0) (by simp)
      · rfl)
  exact ⟨b, hb⟩

/-- **Necessity control for nonconstancy**: a constant affine function `0` (all coefficients
zero) is never `≥ ε > 0`, so the hypothesis `∃ j, b p j ≠ 0` of `exists_box_avoiding` is needed. -/
example : ¬ ∃ ε > (0 : ℝ), ∀ s : Fin 1 → ℝ, ε ≤ |(0 : ℝ) + ∑ j, (0 : ℝ) * s j| := by
  rintro ⟨ε, hε, h⟩
  have := h 0
  simp at this
  linarith

/-- The allowed normal of the face-diagonal kind has `c`-component one. -/
example : ((Pi.single (0 : Fin 3) (1 : ℤ) + (-1 : ℤ) • Pi.single (1 : Fin 3) (1 : ℤ) :
    Fin 3 → ℤ)) 0 = 1 :=
  IsAllowedNormal.apply_self (Or.inr ⟨1, by decide, -1, Or.inr rfl, rfl⟩)

/--
info: 'StatMech.Ising.Scaling.CutGeometry.exists_box_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutGeometry.exists_box_avoiding

/--
info: 'StatMech.Ising.Scaling.CutGeometry.exists_allowedNormal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutGeometry.exists_allowedNormal

/--
info: 'StatMech.Ising.Scaling.CutGeometry.exists_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutGeometry.exists_gap

/--
info: 'StatMech.Ising.Scaling.CutGeometry.exists_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutGeometry.exists_cuts

/--
info: 'StatMech.Ising.Scaling.CutGeometry.exists_cut_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutGeometry.exists_cut_box

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutGeometry
