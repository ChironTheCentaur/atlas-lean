/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferExtract

/-! Tests for `ContinuumTransferExtract`: the `ℤ³` instance of the moment extraction, the
two-point specialisation, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferExtract

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection MeasureTheory Filter Topology

/-- On `ℤ³`: along one subsequence, the two-point test moments `⟨Φ_n(f) Φ_n(g)⟩` converge for
every pair of continuous tests on `[-1, 1]^3`. -/
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f g : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous g →
    ∃ L, Tendsto (fun n => ∫ ω, latticeField 3 1 (φ n) f ω * latticeField 3 1 (φ n) g ω
      ∂(critFree 3)) atTop (𝓝 L) := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_ising_moments_tendsto (d := 3) (by norm_num)
  refine ⟨φ, hφ, fun f g hf hg => ?_⟩
  obtain ⟨L, hL⟩ := h 2 (fun _ => 1) ![f, g] (fun i => by fin_cases i <;> assumption)
    (fun _ => le_rfl)
  exact ⟨L, by simpa [Fin.prod_univ_two] using hL⟩

/-- A bounded sequence indexed by `ℕ` has a subsequence converging at every index. -/
example (a : ℕ → ℕ → ℝ) (h : ∀ i n, |a n i| ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ L, Tendsto (fun n => a (φ n) i) atTop (𝓝 L) :=
  exists_subseq_tendsto_of_countable a fun i => ⟨1, fun n => h i n⟩

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_subseq_ising_moments_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_subseq_ising_moments_tendsto

/--
info: 'StatMech.Ising.Scaling.Transfer.exists_subseq_mixedMoment_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_subseq_mixedMoment_tendsto

/--
info: 'StatMech.Ising.Scaling.Transfer.goodFamily_testField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms goodFamily_testField

/--
info: 'StatMech.Ising.Scaling.Transfer.GoodFamily.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GoodFamily.mul

/--
info: 'StatMech.Ising.Scaling.Transfer.testField_restrictTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms testField_restrictTest

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumTransferExtract
