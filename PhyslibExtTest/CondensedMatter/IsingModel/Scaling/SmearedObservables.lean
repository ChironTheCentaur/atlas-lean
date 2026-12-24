/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SmearedObservables

/-! Tests for `SmearedObservables`: `ℤ³` instances, a sharpness control and an axiom audit. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SmearedObservables

open StatMech StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.SmearedObservables
open StatMech.Ising.Scaling.TransferStepLattice StatMech.Lattice StatMech.Ising.Scaling.LatticeReflection
open MeasureTheory

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- A product of smeared spins above the plane `x₂ = 0` lies in the axial half space. -/
example (s : Finset ℕ) (A : ℕ → Finset (Site 3)) (c : ℕ → Site 3 → ℂ)
    (hA : ∀ i ∈ s, (A i : Set (Site 3)) ⊆ {x | 0 ≤ (LatticeReflection.coordRefl 2).ℓ
      (x - Pi.single 2 0)}) :
    (∏ i ∈ s, smeared (A i) (c i)).toLp (E := ℂ) 2 (critFree 3) ℂ ∈ axialV 2 0 :=
  prod_smeared_mem_halfL2 _ s A c hA

/-- `eq:fixed` on `ℤ³` with complex coefficients, for the fourth moment. -/
example {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n) {A : Finset (Site 3)}
    (hA : A ⊆ symBox 3 R) (c : Site 3 → ℂ) :
    ∫ ω, ‖smeared A c ω‖ ^ (4 : ℝ) ∂(critFree 3) ≤
      2 ^ (4 : ℝ) * 4 * fixedRoot 3 K n 4 (∑ x ∈ A, ‖c x‖ ^ 2) ^ (4 : ℝ) :=
  critical_smeared_moment_le (by norm_num) hn hR hA c (by norm_num)

/-- Control: the AM-GM step is sharp for equal factors (`k = 2`, `y = (2, 2)`), so its
`k⁻¹` cannot be dropped to a smaller constant. -/
example : ‖∏ _i ∈ ({0, 1} : Finset ℕ), (2 : ℂ)‖ ^ 2 =
    ((({0, 1} : Finset ℕ).card : ℝ))⁻¹ * ∑ _i ∈ ({0, 1} : Finset ℕ), ‖(2 : ℂ)‖ ^ (2 * 2) := by
  simp; norm_num

/--
info: 'StatMech.Ising.Scaling.SmearedObservables.critical_smeared_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_smeared_moment_le

/--
info: 'StatMech.Ising.Scaling.SmearedObservables.critical_smeared_prod_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms critical_smeared_prod_sq_le

/--
info: 'StatMech.Ising.Scaling.SmearedObservables.prod_smeared_mem_halfL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms prod_smeared_mem_halfL2

/--
info: 'StatMech.Ising.Scaling.SmearedObservables.integral_norm_prod_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_norm_prod_sq_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SmearedObservables
