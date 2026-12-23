/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.QuadCharts

/-! Tests of `MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.QuadCharts`: the check
`QuadOK` holds for an affine row and for a positive semidefinite form, and is refused for a negative
definite form on the unit box (the cross product of the normals `e₀`, `e₁` is `e₂`, where `−I` is
`−1`), as the deposit's `reduction_valid` refuses it; the box rows have the box normals; every
theorem uses only the standard axioms. -/

open D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Quad

/-- The unit box `0 ≤ u_a ≤ 1`. -/
noncomputable def unitBox : List (Row 3) :=
  [(eV 0 (-1), 0), (eV 0 1, 1), (eV 1 (-1), 0), (eV 1 1, 1), (eV 2 (-1), 0), (eV 2 1, 1)]

/-- A flat cap. -/
noncomputable def flat : Cap 3 := (1, fun _ => 0)

example : HasBoxNormals unitBox := by
  intro a
  fin_cases a <;> simp [unitBox]

example : QuadOK unitBox flat flat flat (fun _ _ => 0) := quadOK_zero _ _ _ _

example : QuadOK unitBox flat flat flat (fun i j => if i = j then 1 else 0) := by
  intro p q _
  rw [qf_eq]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, zero_add, one_mul]
  nlinarith [sq_nonneg (cross (nrm unitBox flat flat flat p) (nrm unitBox flat flat flat q) 0),
    sq_nonneg (cross (nrm unitBox flat flat flat p) (nrm unitBox flat flat flat q) 1),
    sq_nonneg (cross (nrm unitBox flat flat flat p) (nrm unitBox flat flat flat q) 2)]

/-- The planted control: `−I` is negative definite, so the check is refused. -/
example : ¬ QuadOK unitBox flat flat flat (fun i j => if i = j then -1 else 0) := by
  intro h
  have := h ⟨1, by simp [unitBox]⟩ ⟨3, by simp [unitBox]⟩ (by decide)
  simp [qf_eq, nrm, unitBox, Fin.append, Fin.addCases, cross, eV] at this
  norm_num at this

/--
info: 'D4Packing.CasePairs.T2f.Quad.triplePiece_of_vertexCharts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms triplePiece_of_vertexCharts

/--
info: 'D4Packing.CasePairs.T2f.Quad.exists_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_vertex
