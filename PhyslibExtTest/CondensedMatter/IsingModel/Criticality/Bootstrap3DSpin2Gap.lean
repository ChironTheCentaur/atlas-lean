/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSpin2Gap

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSpin2Gap`

* The witness contains the stress tensor: index `3` has spin `2` and dimension `3`.
* Consistency with the scalar bound: `bootstrap3d_ising_lambda7_gap_and_nu_bound` applies to the
  witness, and the scalar it produces is `ε` (index `0`, `Δ = 149 / 100`), the only scalar
  below `38 / 25`.
* The no-go applied at `g = 4`: the hypotheses do not force a second spin-2 primary in `(3, 4)`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Bootstrap3DSpin2Gap

open _root_.StatMech.Ising.Criticality.Bootstrap3D
open _root_.StatMech.Ising.Criticality.Bootstrap

/-- The stress tensor is in the witness. -/
example : spin2NoGoSolution.spin (3 : Fin 6) = 2 ∧ spin2NoGoSolution.dim (3 : Fin 6) = 3 :=
  ⟨rfl, rfl⟩

/-- The Wave 13 bound `Δ_ε < 38 / 25` holds for the witness, and it is witnessed by `ε`. -/
example : ∃ i : spin2NoGoSolution.ι, i = (0 : Fin 6) ∧ spin2NoGoSolution.spin i = 0 ∧
    spin2NoGoSolution.dim i < (38 : ℝ) / 25 := by
  obtain ⟨i, hs, hd, -⟩ := bootstrap3d_ising_lambda7_gap_and_nu_bound spin2NoGoSolution
  refine ⟨i, ?_, hs, hd⟩
  change Fin 6 at i
  change nogoSpin i = 0 at hs
  change nogoDim i < 38 / 25 at hd
  fin_cases i <;> simp_all [nogoSpin, nogoDim] <;> first | rfl | norm_num at hd

/-- No second spin-2 primary in `(3, 4)` is forced. -/
example : ¬ ∀ S : Unitary3DCrossingSolution7.{0} ising3dDeltaSigma,
    (∀ i, S.spin i = 0 → (149 : ℝ) / 100 ≤ S.dim i) →
    ∃ i, S.spin i = 2 ∧ 3 < S.dim i ∧ S.dim i < 4 :=
  bootstrap3d_lambda7_no_spin2_gap_bound 4

end PhyslibExtTest.CondensedMatter.IsingModel.Bootstrap3DSpin2Gap
