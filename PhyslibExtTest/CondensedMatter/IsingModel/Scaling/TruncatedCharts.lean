/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCharts
public import Mathlib

/-!
# Tests for `Scaling.TruncatedCharts`

Necessity control (backs the FALSE plant "drop the uniform Cauchy hypothesis" of the gate): a
bounded family of entire functions need not converge anywhere (`G L = (-1)^L`).

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedCharts

open StatMech.Ising.Scaling.OddOrder
open Complex Set Filter Topology

/-- Control: without the Cauchy property, a bounded family of holomorphic chart functions has no
limit (`G L = (-1)^L` at `z = 0`). -/
example : ¬ ∃ w : ℂ, Tendsto (fun L : ℕ => ((-1 : ℂ) ^ L)) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  have h2 : Tendsto (fun L : ℕ => ((-1 : ℂ) ^ (2 * L))) atTop (𝓝 w) :=
    hw.comp (tendsto_atTop_mono (fun L => by simp only [id]; omega) tendsto_id)
  have h3 : Tendsto (fun L : ℕ => ((-1 : ℂ) ^ (2 * L + 1))) atTop (𝓝 w) :=
    hw.comp (tendsto_atTop_mono (fun L => by simp only [id]; omega) tendsto_id)
  have e2 : (fun L : ℕ => ((-1 : ℂ) ^ (2 * L))) = fun _ => 1 := by
    funext L; rw [pow_mul]; norm_num
  have e3 : (fun L : ℕ => ((-1 : ℂ) ^ (2 * L + 1))) = fun _ => -1 := by
    funext L; rw [pow_succ, pow_mul]; norm_num
  rw [e2] at h2
  rw [e3] at h3
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℂ))) h2
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℂ))) h3
  have h : (1 : ℂ) = -1 := by simp_all
  norm_num at h

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.summable_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ChartPairing.summable_term

/--
info: 'StatMech.Ising.Scaling.OddOrder.ChartPairing.diff_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ChartPairing.diff_pairing

/--
info: 'StatMech.Ising.Scaling.OddOrder.uniformCauchySeqOn_of_truncations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms uniformCauchySeqOn_of_truncations

/--
info: 'StatMech.Ising.Scaling.OddOrder.limit_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms limit_chart

/--
info: 'StatMech.Ising.Scaling.OddOrder.eq_one_of_truncations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_one_of_truncations

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TruncatedCharts
