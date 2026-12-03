/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingCapstoneSync
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DIsingCapstoneSync`

* The even-spin `b_2` hypothesis is implied by the old one and is a theorem.
* The P39 headline with no `b_2` gap.
* The census of mixed exclusion points has `20` entries and misses the Ising point.
* The synchronised capstones, including the new excluded value `131/125`.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DIsingCapstoneSync

open StatMech.Ising.Criticality.Bootstrap3D

example : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ := casimirFormalB2Exact_even_ge_six

example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → CasimirFormalB2Exact ℓ) :
    ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ :=
  casimirFormalB2Exact_evenRestrict hP

example (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 :=
  let ⟨i, h0, h1, _⟩ := bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_noB2Gap hRP S
  ⟨i, h0, h1⟩

example : mixedAllExcludedPoints.length = 20 := mixedAllExcludedPoints_length

example : ((51815 / 100000 : ℝ), (14126 / 10000 : ℝ)) ∉ mixedAllExcludedPoints :=
  ising_not_mem_mixedAll

example {de : ℝ} (D : IsingIslandData ising3dDeltaSigma de)
    (S9 : Unitary3DCrossingSolution9 ising3dDeltaSigma)
    (h9 : ∀ i, S9.spin i = 0 → de ≤ S9.dim i) : de ≠ 131 / 125 :=
  (D.ising_point_sync S9 h9).2.2.1.2.2.2.2.2

example {de : ℝ} (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) : de < 73 / 50 ∧ de ≠ 131 / 125 :=
  ⟨(D.ising_point_sync hRP hR).1.2, (D.ising_point_sync hRP hR).2.2.1.2.2.2.2.2⟩

example {ds de : ℝ} (D : IsingIslandData ds de) : (ds, de) ∉ mixedAllExcludedPoints :=
  D.not_mem_mixedAll

end PhyslibExtTest.Criticality.Bootstrap3DIsingCapstoneSync
