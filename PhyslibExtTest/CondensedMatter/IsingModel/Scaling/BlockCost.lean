/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BlockCost
public import Mathlib

/-!
# Tests for `Scaling.BlockCost`

* A nonzero instance of `BlockHyp` (`E = ℂ`, `𝓑 = multiplication`, one nonzero index, `R = 1`,
  `c = 0`, `r = 3`, `s = 0`, `l = 5`), so the hypotheses of the per-block cost can all be met, and
  the cost bound `norm_blockFn_le` at this instance.
* `differentiableOn_setIntegral_of_bound` at `f(z, v) = z v` on the unit disc.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BlockCost

open Complex Set MeasureTheory
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum

/-- A parameter integral of `z v` is holomorphic. -/
example : DifferentiableOn ℂ (fun z : ℂ => ∫ v in Icc (0 : ℝ) 1, z * (v : ℂ))
    (Metric.ball 0 1) :=
  differentiableOn_setIntegral_of_bound Metric.isOpen_ball (M := 1)
    (fun _ _ => (continuous_const.mul continuous_ofReal).continuousOn)
    (fun _ _ => (differentiable_id.mul_const _).differentiableOn)
    (fun v hv z hz => by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
      have : ‖z‖ < 1 := by simpa using hz
      nlinarith [norm_nonneg z, hv.2])

theorem wN_zero {d : ℕ} : wN (0 : Fin d → ℤ) = 1 := by simp [wN]

/-- The single-index data. -/
noncomputable def aT : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → ℂ :=
  fun i p _ => if i = 0 ∧ p = 0 then 1 else 0

noncomputable def kT : (Fin 4 → ℤ) → ℂ → ℝ → ℂ →L[ℂ] ℂ :=
  fun n _ _ => if n = 0 then ContinuousLinearMap.id ℂ ℂ else 0

theorem norm_aT_le (i p : Fin 2 → ℤ) (z : ℂ) :
    ‖aT i p z‖ ≤ 1 * wN i ^ (-(3 : ℝ)) * wN (i + p) ^ (0 : ℝ) := by
  unfold aT
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [wN_zero]
  · rw [norm_zero]
    have := wN_pos i
    positivity

/-- A nonzero instance of the block hypotheses. -/
theorem blockHyp_instance :
    BlockHyp univ (ContinuousLinearMap.mul ℂ ℂ) aT aT kT 1 0 1 1 1 3 0 5 where
  hB := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  hR := one_pos
  hA := zero_le_one
  hBc := zero_le_one
  hC := zero_le_one
  hc := le_rfl
  hs := le_rfl
  hr := by norm_num
  hl := by norm_num
  ha := fun _ _ => differentiableOn_const _
  hb := fun _ _ => differentiableOn_const _
  hKz := fun _ _ _ => differentiableOn_const _
  hKv := fun _ _ _ _ => by unfold kT; exact continuousOn_const
  norm_a := fun i p z _ => norm_aT_le i p z
  norm_b := fun i p z _ => norm_aT_le i p z
  norm_K := fun n z _ v _ => by
    unfold kT
    split_ifs with h
    · subst h
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, add_zero,
        one_pow, div_one, Real.log_one, zero_sub, neg_zero, zero_mul, Real.exp_zero, inv_one,
        mul_one]
      exact ContinuousLinearMap.norm_id_le
    · rw [norm_zero]
      positivity

/-- The cost bound at the instance. -/
example (z : ℂ) :
    ‖blockFn (ContinuousLinearMap.mul ℂ ℂ) aT aT kT 1 z‖ ≤
      11 / 4 * (1 * 1 * 1 * sumConst 3 0 5) * Real.exp (-0 * (Real.log 1 - |z.im|) ^ 2) :=
  blockHyp_instance.norm_blockFn_le (mem_univ z)

/--
info: 'StatMech.Ising.Scaling.BlockCost.differentiableOn_setIntegral_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiableOn_setIntegral_of_bound

/--
info: 'StatMech.Ising.Scaling.BlockCost.BlockHyp.blockFn_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BlockHyp.blockFn_holo

/--
info: 'StatMech.Ising.Scaling.BlockCost.BlockHyp.norm_blockFn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BlockHyp.norm_blockFn_le

/--
info: 'StatMech.Ising.Scaling.BlockCost.dyadicChart_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicChart_of_blocks

/--
info: 'StatMech.Ising.Scaling.BlockCost.eq_two_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_two_of_blocks

/--
info: 'StatMech.Ising.Scaling.BlockCost.BlockHypW.blockFn_holo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockCost.BlockHypW.blockFn_holo

/--
info: 'StatMech.Ising.Scaling.BlockCost.BlockHypW.norm_blockFn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockCost.BlockHypW.norm_blockFn_le

/--
info: 'StatMech.Ising.Scaling.BlockCost.dyadicChart_of_blocksW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockCost.dyadicChart_of_blocksW

/--
info: 'StatMech.Ising.Scaling.BlockCost.sumConstW_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockCost.sumConstW_pos

/--
info: 'StatMech.Ising.Scaling.BlockCost.eq_two_of_blocksW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.BlockCost.eq_two_of_blocksW

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.BlockCost
