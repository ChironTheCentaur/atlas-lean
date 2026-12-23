/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.InverseSemigroup
public import Mathlib

/-!
# Tests for `Scaling.InverseSemigroup`

* Control for `b < κ` in `norm_invSemi_le`: on `H = ℂ` with `S = 1`, `v = 1`, `b = κ = C = 1`,
  `CutDecay` holds and `e^{bH} v = 1`, while the bound with `κ = b` reads `‖1‖ ≤ 0`.
* Control for the decay hypothesis in `hol_invSemi`: with `S = 0` (all of `v` in the kernel),
  `e^{bH} 1 = 0`, so `S^b e^{bH} 1 = 0 ≠ 1`.
* Control for the cutoff edge: `ψ_0(1) = 0`, so `cutR_eq_one` fails at `x = e^{-L}`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.InverseSemigroup

open StatMech.Ising.Scaling.ReflectionSemigroup

theorem cfc_scalar (f : ℂ → ℂ) (r : ℂ) :
    cfc f (algebraMap ℂ (ℂ →L[ℂ] ℂ) r) = algebraMap ℂ (ℂ →L[ℂ] ℂ) (f r) :=
  cfc_algebraMap r f

theorem one_eq_alg : (1 : ℂ →L[ℂ] ℂ) = algebraMap ℂ (ℂ →L[ℂ] ℂ) 1 := (map_one _).symm

theorem zero_eq_alg : (0 : ℂ →L[ℂ] ℂ) = algebraMap ℂ (ℂ →L[ℂ] ℂ) 0 := (map_zero _).symm

theorem alg_apply (r v : ℂ) : algebraMap ℂ (ℂ →L[ℂ] ℂ) r v = r * v := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem difR_at_one (k : ℕ) : difR k 1 = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [difR, cutR_eq_one (by simp), cutR_eq_zero (by simp)]; norm_num
  · have h : 0 < k := Nat.pos_of_ne_zero h
    refine difR_eq_zero_of_ge ?_
    have : (1 : ℝ) ≤ k := by exact_mod_cast h
    exact Real.exp_le_one_iff.2 (by linarith)

theorem cutDecay_one : CutDecay (1 : ℂ →L[ℂ] ℂ) 1 1 (1 : ℂ) := by
  refine ⟨by simp, fun L hL => ?_⟩
  rw [one_eq_alg, cfc_scalar, cut, alg_apply]
  have : cutR L ((1 : ℂ).re) = 0 :=
    cutR_eq_zero (by rw [Complex.one_re]; exact Real.exp_le_one_iff.2 (by linarith))
  rw [this]; simp; positivity

theorem invSemi_one : invSemi (1 : ℂ →L[ℂ] ℂ) 1 (1 : ℂ) = 1 := by
  rw [invSemi, tsum_eq_single 0]
  · rw [one_eq_alg, cfc_scalar, alg_apply, piece]
    simp [pieceR, difR_at_one]
  · intro k hk
    rw [one_eq_alg, cfc_scalar, alg_apply, piece]
    simp [pieceR, difR_at_one, hk]

/-- Control: `b < κ` is needed in `norm_invSemi_le` (the `κ = b` instance is false). -/
example : ¬ ‖invSemi (1 : ℂ →L[ℂ] ℂ) 1 (1 : ℂ)‖ ≤
    1 * Real.exp (1 + 2 * 1) * (1 - Real.exp (-(1 - 1)))⁻¹ := by
  rw [invSemi_one]; norm_num

theorem invSemi_zero : invSemi (0 : ℂ →L[ℂ] ℂ) 1 (1 : ℂ) = 0 := by
  have h : ∀ k : ℕ, cfc (piece 1 k) (0 : ℂ →L[ℂ] ℂ) (1 : ℂ) = 0 := by
    intro k
    rw [zero_eq_alg, cfc_scalar, alg_apply, piece]
    have : difR k 0 = 0 := difR_eq_zero_of_le (Real.exp_pos _).le
    simp [pieceR, Complex.zero_re, this]
  rw [invSemi]; simp_rw [h]; exact tsum_zero

/-- Control: the decay hypothesis is needed in `hol_invSemi` (`S = 0`). -/
example : hol (0 : ℂ →L[ℂ] ℂ) ((1 : ℝ) : ℂ) (invSemi (0 : ℂ →L[ℂ] ℂ) 1 (1 : ℂ)) ≠ 1 := by
  rw [invSemi_zero, map_zero]; exact zero_ne_one

/-- Control: the cutoff `ψ_L` is already `0` at `e^{-L}`. -/
example : cutR 0 (Real.exp (-0)) ≠ 1 := by
  rw [cutR_eq_zero le_rfl]; norm_num

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.hol_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hol_invSemi

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.invSemi_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invSemi_hol

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.cutDecay_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutDecay_invSemi

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.differentiableOn_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiableOn_invSemi

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.Q_invSemi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.Q_invSemi

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.invSemi_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.invSemi_Q

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.InverseSemigroup
