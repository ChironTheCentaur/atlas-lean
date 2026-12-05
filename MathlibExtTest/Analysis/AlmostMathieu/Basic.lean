/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AlmostMathieu.Basic

/-! Tests for `MathlibExt.Analysis.AlmostMathieu.Basic`. -/

set_option autoImplicit false

open MathlibExt.Analysis.AlmostMathieu

-- The coordinate formula, read at a point.
example (α coupling θ : ℝ) (u : EllTwo) :
    (almostMathieuOp α coupling θ u : ℤ → ℂ) 0 =
      (u : ℤ → ℂ) 1 + (u : ℤ → ℂ) (-1) +
        ((2 * coupling * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) * (u : ℤ → ℂ) 0 := by
  rw [isAlmostMathieuOperator_almostMathieuOp α coupling θ u 0]
  simp

-- Applied to the unit vector at `0`, the operator has the value `1` at site `1`.
example (α coupling θ : ℝ) :
    (almostMathieuOp α coupling θ (lp.single 2 (0 : ℤ) (1 : ℂ)) : ℤ → ℂ) 1 = 1 := by
  rw [almostMathieuOp_apply]
  simp

-- Three of the Ten Martini clauses, for the golden-mean-like frequency `√2`.
example (coupling θ : ℝ) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      IsAlmostMathieuOperator (Real.sqrt 2) coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧ IsCompact (spectrum ℂ H) :=
  exists_isAlmostMathieuOperator_spectrum_nonempty_isCompact _ _ _

-- Any operator with the coordinate formula has the same spectrum at every phase (`α = √2`).
example (coupling : ℝ) (H H' : EllTwo →L[ℂ] EllTwo)
    (hH : IsAlmostMathieuOperator (Real.sqrt 2) coupling 0 H)
    (hH' : IsAlmostMathieuOperator (Real.sqrt 2) coupling (1 / 3) H') :
    spectrum ℂ H = spectrum ℂ H' := by
  rw [hH.eq, hH'.eq]
  exact spectrum_almostMathieuOp_eq_of_irrational irrational_sqrt_two coupling 0 (1 / 3)

-- The norm bound at the critical coupling `λ = 1`.
example (α θ : ℝ) : ‖almostMathieuOp α 1 θ‖ ≤ 4 := by
  have h := norm_almostMathieuOp_le α 1 θ
  norm_num at h
  linarith

-- Self-adjointness, and the period `1` in the phase.
example (α coupling θ : ℝ) : IsSelfAdjoint (almostMathieuOp α coupling θ) :=
  isSelfAdjoint_almostMathieuOp α coupling θ

example (α coupling θ : ℝ) :
    almostMathieuOp α coupling (θ + 1) = almostMathieuOp α coupling θ := by
  simpa using almostMathieuOp_add_int α coupling θ 1

#print axioms MathlibExt.Analysis.AlmostMathieu.almostMathieuOp
#print axioms MathlibExt.Analysis.AlmostMathieu.isAlmostMathieuOperator_almostMathieuOp
#print axioms MathlibExt.Analysis.AlmostMathieu.IsAlmostMathieuOperator.eq
#print axioms MathlibExt.Analysis.AlmostMathieu.exists_isAlmostMathieuOperator_spectrum_nonempty_isCompact
#print axioms MathlibExt.Analysis.AlmostMathieu.isSelfAdjoint_almostMathieuOp
#print axioms MathlibExt.Analysis.AlmostMathieu.norm_almostMathieuOp_le
#print axioms MathlibExt.Analysis.AlmostMathieu.shiftUnit_conj_almostMathieuOp
#print axioms MathlibExt.Analysis.AlmostMathieu.spectrum_almostMathieuOp_add_zsmul
#print axioms MathlibExt.Analysis.AlmostMathieu.infDist_spectrum_le_norm_sub
#print axioms MathlibExt.Analysis.AlmostMathieu.norm_almostMathieuOp_sub_le
#print axioms MathlibExt.Analysis.AlmostMathieu.spectrum_almostMathieuOp_eq_of_irrational
