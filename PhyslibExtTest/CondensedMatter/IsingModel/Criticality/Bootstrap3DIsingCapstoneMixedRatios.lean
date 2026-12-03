/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingCapstoneMixedRatios
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DIsingCapstoneMixedRatios`

* The mixed ratio hypothesis `∀ ℓ ≥ 4, MixedCasimirRatiosExact ℓ` is a theorem.
* PDE-route mixed exclusions with no named Prop.
* The PDE-route capstones under `RadialGegenbauerPositivity` only.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DIsingCapstoneMixedRatios

open StatMech.Ising.Criticality.Bootstrap3D

example : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ := mixedCasimirRatiosExact_ge_four

example : MixedCasimirRatiosExact 11 := mixedCasimirRatiosExact_ge_four 11 (by norm_num)

example (S : MixedCorrelator3DSolution5PDE (51815 / 100000) (209 / 200)) : False :=
  mixedCert5_excludes_pde_uncond S

example {ds de : ℝ} (D : IsingIslandDataPDE ds de) : (ds, de) ∉ mixedAllExcludedPoints :=
  D.not_mem_mixedAll_uncond

example {de : ℝ} (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    de < 73 / 50 ∧ isingNu de < 50 / 77 ∧ de ≠ 131 / 125 :=
  ⟨(D.ising_point_rgp hRP).1.2, (D.ising_point_rgp hRP).2.1.2,
    (D.ising_point_rgp hRP).2.2.1.2.2.2.2.2⟩

example {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi de : ℝ}
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ising3dDeltaSigma de)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) : isingNu de < 50 / 77 :=
  (ising_island_capstone_pde_rgp hRP hI hSys D).2.1

end PhyslibExtTest.Criticality.Bootstrap3DIsingCapstoneMixedRatios
