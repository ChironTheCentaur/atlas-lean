/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CubeMoments
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.CubeMoments`

* Qiu's eq. (unweighted) on `ℤ³` at `p = 4`: `⟨M_D⁴⟩ ≤ 2 (4 L³ χ_L)²`, for every translated
  cube `D = a + [0, L)³`.
* The pointwise moment inequality at a sample point.
* Axiom audit of every headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CubeMoments

open StatMech.Ising StatMech.Ising.Scaling

/-- Fourth moments of every translated critical cube on `ℤ³`. -/
example (a : Fin 3 → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    ∫ ω, |latticeMagnetization (cubeAt a L) ω| ^ (4 : ℝ)
        ∂(freeState 3 (betaC 3) 0 :
          MeasureTheory.Measure (StatMech.ConfigSpace (StatMech.Lattice.Site 3))) ≤
      2 * (4 * cubeScale 3 L) ^ 2 := by
  have h := critical_cubeMagnetization_moment_le (d := 3) (by norm_num) a hL
    (p := 4) (by norm_num)
  have hS := (cubeScale_pos (d := 3) (by norm_num) hL).le
  have : Real.sqrt (4 * cubeScale 3 L) ^ (4 : ℝ) = (4 * cubeScale 3 L) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  rw [this] at h
  convert h using 3

/-- The pointwise step at `p = 2`, `t = 1`, `x = 3`. -/
example : |(3 : ℝ)| ^ (2 : ℝ) ≤
    (2 / (Real.exp 1 * 1)) ^ (2 : ℝ) * (Real.exp (1 * 3) + Real.exp (-1 * 3)) :=
  abs_rpow_le_exp_add_exp (by norm_num) (by norm_num) 3

/-! ## Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.critical_cubeMagnetization_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_cubeMagnetization_sq_le

/--
info: 'StatMech.Ising.Scaling.critical_cubeMagnetization_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_cubeMagnetization_mgf_le

/--
info: 'StatMech.Ising.Scaling.critical_cubeMagnetization_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_cubeMagnetization_moment_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CubeMoments
