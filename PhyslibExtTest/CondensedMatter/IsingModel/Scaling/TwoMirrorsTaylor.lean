/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsTaylor
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsTaylor`

* Necessity control for the Hankel hypothesis on `b`: on `E = ℂ` take the derivative data of
  `V_P = 1` (`a = (1, 0, 0, …)`, Hankel) and of `V_Q(u) = exp (4iu)` (`b l = (4i)^l`). Every
  hypothesis of `two_mirror_of_derivData` holds (with `S = 1`, `ρ = 1/4`) except that `b` is not
  Hankel, and the mixed data is that of `c₄ = 1, c₋₄ = 0`. So the Hankel hypothesis cannot be
  dropped.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TwoMirrorsTaylor

open Complex Finset StatMech.Ising.Scaling.TwoMirrors
open scoped Nat

/-- Control data `a`: derivatives of the constant `1`. -/
def aCtl : ℕ → ℂ := fun k => if k = 0 then 1 else 0

/-- Control data `b`: derivatives of `exp (4iu)` at `0`. -/
noncomputable def bCtl : ℕ → ℂ := fun l => (4 * I) ^ l

example : IsHankel aCtl := by
  intro p q p' q' h
  by_cases h0 : p + q = 0
  · have : p = 0 ∧ q = 0 := by omega
    have : p' = 0 ∧ q' = 0 := by omega
    simp_all [aCtl]
  · have : p ≠ 0 ∨ q ≠ 0 := by omega
    have : p' ≠ 0 ∨ q' ≠ 0 := by omega
    rcases this with h1 | h1 <;> rcases (by omega : p ≠ 0 ∨ q ≠ 0) with h2 | h2 <;>
      simp [aCtl, h1, h2]

example : TaylorBound 1 (1 / 4) aCtl := fun k => by
  unfold aCtl
  have : (1 : ℝ) ≤ 1 * k ! / (1 / 4) ^ k := by
    rw [one_mul, one_div, inv_pow, div_inv_eq_mul]
    have h1 : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos k
    have h2 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  split_ifs <;> simp_all

example : TaylorBound 1 (1 / 4) bCtl := fun l => by
  unfold bCtl
  rw [norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, one_mul, one_div, inv_pow,
    div_inv_eq_mul]
  have h1 : (1 : ℝ) ≤ l ! := by exact_mod_cast Nat.factorial_pos l
  have h2 : (0 : ℝ) ≤ 4 ^ l := by positivity
  nlinarith

/-- The control `b` is not Hankel: `⟪b 1, b 0⟫ = -4i ≠ 4i = ⟪b 0, b 1⟫`. -/
example : ¬ IsHankel bCtl := by
  intro h
  have := h 1 0 0 1 rfl
  simp only [bCtl, RCLike.inner_apply, pow_one, pow_zero, map_one, mul_one, one_mul, map_mul,
    conj_I, map_ofNat] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- The mixed data of the control is that of `c₄ = 1`, `c₋₄ = 0`. -/
example (n : ℕ) : diagL n (mixM aCtl bCtl (ContinuousLinearMap.id ℂ ℂ)) = hd 1 0 n 0 := by
  unfold diagL mixM
  rw [Finset.sum_eq_single (0, n)]
  · simp [aCtl, bCtl, hd, RCLike.inner_apply]
  · intro ij hij hne
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have : ij.1 ≠ 0 := by
      intro h0; apply hne; ext <;> simp_all
    simp [aCtl, this, RCLike.inner_apply]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.two_mirror_of_derivData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_mirror_of_derivData

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.inner_tshift_tshift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms inner_tshift_tshift

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.hasSum_diagL_tshift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms hasSum_diagL_tshift

/--
info: 'StatMech.Ising.Scaling.TwoMirrors.diagL_shift_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms diagL_shift_sum

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TwoMirrorsTaylor
