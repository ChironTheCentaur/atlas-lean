/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFirstSpin2

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFirstSpin2`

* The identity pairings of both functionals are positive rationals.
* The headline gives a spin-2 primary in the window `[3, 315 / 100)`, and under the scalar gap
  `Δ ≥ 7 / 5` one in `[3, 307 / 100)`, which is the tighter window.
* The midpoint-split Bernstein lemma `fsCubic_halves_nonneg` applies to the explicit cubic
  `C³ - 3 C + 3` on `[0, 2]`, where the unsplit cubic Bernstein coefficients are not all
  nonnegative (the third is `-3`).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DFirstSpin2

open _root_.StatMech.Ising.Criticality.Bootstrap3D
open _root_.StatMech.Ising.Criticality.Bootstrap

example :
    0 < ∑ j : Fin 10, ising3dDualAlpha7Spin2 j * identity3dCrossingVec7 ising3dDeltaSigma j :=
  ising3dDualAlpha7Spin2_identity_pos

example :
    0 < ∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j *
      identity3dCrossingVec7 ising3dDeltaSigma j :=
  ising3dDualAlpha7Spin2Gap_identity_pos

/-- Under the gap `Δ_ε ≥ 7 / 5` the spin-2 window is `[3, 307 / 100)`. -/
example (S : Unitary3DCrossingSolution7 ising3dDeltaSigma)
    (hgap : ∀ i : S.ι, S.spin i = 0 → (7 : ℝ) / 5 ≤ S.dim i) :
    ∃ i : S.ι, S.spin i = 2 ∧ 3 ≤ S.dim i ∧ S.dim i < (307 : ℝ) / 100 := by
  obtain ⟨i, hs, hd⟩ := bootstrap3d_ising_lambda7_first_spin2_lt_of_gap S hgap
  refine ⟨i, hs, ?_, hd⟩
  rcases (S.block i).hunit with ⟨h0, _⟩ | ⟨_, _, h⟩
  · omega
  · rw [hs] at h; norm_num at h; linarith

/-- Every solution has a spin-2 primary below `315 / 100`, so in particular below `16 / 5`. -/
example (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 2 ∧ S.dim i < (16 : ℝ) / 5 := by
  obtain ⟨i, hs, hd⟩ := bootstrap3d_ising_lambda7_first_spin2_lt S
  exact ⟨i, hs, by linarith⟩

/-- `C³ - 3 C + 3 ≥ 0` on `[0, 2]` from the eight split Bernstein coefficients. -/
example {C : ℝ} (h0 : 0 ≤ C) (h2 : C ≤ 2) :
    0 ≤ (3 : ℝ) + (-3) * C + 0 * C ^ 2 + 1 * C ^ 3 := by
  refine fsCubic_halves_nonneg (L := 0) (U := 2) h0 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [bernB0, bernB1, bernB2, bernB3]

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DFirstSpin2
