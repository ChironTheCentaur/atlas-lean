/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedBlockBound

/-! Tests for `WeightedBlockBound`: the weighted objects specialise to the existing unweighted
ones, Qiu's eq. (blockbound) instance on `ℤ³`, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WeightedBlockBound

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Criticality
open MeasureTheory

/-- Unit weights give the vertex-set magnetization of `NewmanSubGaussian`. -/
example {V : Type} [Fintype V] (s : ConfigSpace V) :
    weightedSpin (fun _ => (1 : ℝ)) s = setMagnetization Finset.univ s := by
  simp [weightedSpin, setMagnetization]

/-- Unit weights give the lattice magnetization of `CriticalBlockMGF`. -/
example {d : ℕ} (A : Finset (Site d)) (ω : ConfigSpace (Site d)) :
    latticeWeighted A (fun _ => 1) ω = latticeMagnetization A ω := by
  simp [latticeWeighted, latticeMagnetization]

/-- Qiu's eq. (blockbound) on `ℤ³`: weights supported in `Q_{⌈A n⌉}` with `⌈A n⌉ ≤ K n`. -/
example {K n : ℕ} (hn : 2 ≤ n) (c : Site 3 → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∫ ω, |latticeWeighted (symBox 3 (K * n)) c ω| ^ p
        ∂(freeState 3 (Ising.betaC 3) 0 : Measure (ConfigSpace (Site 3))) ≤
      2 * Real.sqrt (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ 3 * p * boxSum (critG 3) n *
        ∑ x ∈ symBox 3 (K * n), c x ^ 2) ^ p :=
  critical_weighted_moment_le_doubling (by norm_num) hn le_rfl subset_rfl c (by linarith)

/--
info: 'StatMech.Ising.Scaling.weightedSpin_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms weightedSpin_mgf_le

/--
info: 'StatMech.Ising.Scaling.freeState_weighted_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms freeState_weighted_mgf_le

/--
info: 'StatMech.Ising.Scaling.freeState_signed_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms freeState_signed_mgf_le

/--
info: 'StatMech.Ising.Scaling.freeState_moment_le_of_mgf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms freeState_moment_le_of_mgf

/--
info: 'StatMech.Ising.Scaling.critical_quadForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_quadForm_le

/--
info: 'StatMech.Ising.Scaling.critical_weighted_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_weighted_moment_le

/--
info: 'StatMech.Ising.Scaling.critical_weighted_moment_le_doubling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_weighted_moment_le_doubling

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WeightedBlockBound
