/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingIslandCapstone
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DIsingIslandCapstone`

* The general-spin mixed gap needs only `ℓ ≥ 4`.
* PDE mixed solutions convert to the exact `Λ = 3` and the `Λ = 5` structures.
* The strip and point bounds on `Δ_ε`, `ν` and `c_T` for one CFT.
* The island capstone under an enclosure, including the narrowed spin-2 window.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DIsingIslandCapstone

open StatMech.Ising.Criticality.Bootstrap3D

example (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ) : MixedCasimirRatiosExact 7 :=
  mixedCasimirRatiosExact_all_of_ge_four hR 7

example (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ) {ds de : ℝ}
    (S : MixedCorrelator3DSolutionPDE ds de) : MixedCorrelator3DSolutionExact ds de :=
  S.toExact hR

example (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (S : MixedCorrelator3DSolutionPDE (51 / 100) (19 / 20)) : False :=
  mixedGrid_excludes_pde hR (by simp [mixedGridPoints]) S

example : isingNu 1 = 1 / 2 := by norm_num [isingNu]

example : isingEta (1 / 2) = 0 := by norm_num [isingEta]

example {de : ℝ} (D : IsingIslandData ising3dDeltaSigma de) : de < 73 / 50 :=
  D.de_lt_of_strip ising3dDeltaSigma_mem_b4Strip.1 ising3dDeltaSigma_mem_b4Strip.2

example {ds de : ℝ} (D : IsingIslandData ds de) : 1 / 2 < de := D.half_lt_de

example {de : ℝ} (D : IsingIslandData ising3dDeltaSigma de)
    (S9 : Unitary3DCrossingSolution9 ising3dDeltaSigma)
    (h9 : ∀ i, S9.spin i = 0 → de ≤ S9.dim i) : isingNu de < 20 / 31 :=
  (D.ising_point S9 h9).2.1.2

example {Sys : ℝ → ℝ → Prop} {de : ℝ}
    (hI : MixedIslandEnclosure Sys (518 / 1000) (519 / 1000) (141 / 100) (142 / 100))
    (hSys : Sys ising3dDeltaSigma de) (D : IsingIslandData ising3dDeltaSigma de) :
    ∃ i, D.single.spin i = 2 ∧ D.single.dim i < (307 : ℝ) / 100 :=
  (ising_island_capstone hI hSys D ising3dDeltaSigma_mem_b4Strip.1
    ising3dDeltaSigma_mem_b4Strip.2).2.2 rfl (by norm_num)

end PhyslibExtTest.Criticality.Bootstrap3DIsingIslandCapstone
