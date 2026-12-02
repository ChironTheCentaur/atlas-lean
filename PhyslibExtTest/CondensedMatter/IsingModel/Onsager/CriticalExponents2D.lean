/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalExponents2D
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalExponents2D`

* The critical point is self-dual and the mass gap vanishes there.
* The mass gap is positive at `β = 2/5 < β_c` and negative at `β = 1/2 > β_c`.
* The slope of the mass gap at `β_c` is `-4`, and the exponent limit `ν = 1` holds.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.CriticalExponents2D

open StatMech.Onsager Filter Topology

-- Self-duality: `β_c* = β_c`, so `m(β_c) = 0`.
example : ons_dualBeta ons_betaC = ons_betaC := ons_dualBeta_betaC
example : ons_massGap ons_betaC = 0 := ons_massGap_betaC

-- `β_c ≈ 0.4407` lies strictly between `2/5` and `1/2`.
lemma betaC_bounds : (2 / 5 : ℝ) < ons_betaC ∧ ons_betaC < 1 / 2 := by
  have hs1 : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold ons_betaC
  constructor
  · have he : Real.exp 0.8 < 2.41 := by
      have := Real.exp_bound' (x := 0.8) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have : 0.8 < Real.log (1 + Real.sqrt 2) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      linarith
    linarith
  · have he : (2.42 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have : Real.log (1 + Real.sqrt 2) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      linarith
    linarith

-- Disordered side: positive gap.
example : 0 < ons_massGap (2 / 5) :=
  (ons_massGap_pos_iff (by norm_num)).mpr betaC_bounds.1

-- Ordered side: the formula is not a gap there (it is negative).
example : ¬ 0 < ons_massGap (1 / 2) := fun h =>
  absurd ((ons_massGap_pos_iff (by norm_num)).mp h) (not_lt.mpr betaC_bounds.2.le)

-- The slope at the critical point is `-4`, not `-2√2`.
example : HasDerivAt ons_massGap (-4) ons_betaC := ons_hasDerivAt_massGap_betaC

-- `ν = 1`.
example : Tendsto (fun β => Real.log (ons_corrLength β) / Real.log (1 / (ons_betaC - β)))
    (𝓝[<] ons_betaC) (𝓝 1) := ons_nu_eq_one

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.CriticalExponents2D
