/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingPDEUncond
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DIsingPDEUncond`

* `RadialGegenbauerPositivity` holds at every spin, with no hypothesis (even spins `2`, `6`; the
  odd spin `7` is vacuous).
* The `Λ = 7` headline and the PDE-route capstone with no named Prop.
* The island statement under the island enclosure only.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DIsingPDEUncond

open StatMech.Ising.Criticality.Bootstrap3D

example : RadialGegenbauerPositivity 0 := radialGegenbauerPositivity_uncond 0

example : RadialGegenbauerPositivity 2 := radialGegenbauerPositivity_uncond 2

example : RadialGegenbauerPositivity 6 := radialGegenbauerPositivity_uncond 6

-- odd spin: the unitarity premise needs `Even ℓ`, so this instance is vacuous; kept as a control.
example : RadialGegenbauerPositivity 7 := radialGegenbauerPositivity_uncond 7

example (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 :=
  let ⟨i, hs, hd, _⟩ := bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_uncond S
  ⟨i, hs, hd⟩

example {de : ℝ} (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    1 / 2 < de ∧ de < 73 / 50 ∧ 2 / 5 < isingNu de ∧ isingNu de < 50 / 77 :=
  ⟨D.ising_point_uncond.1.1, D.ising_point_uncond.1.2, D.ising_point_uncond.2.1.1,
    D.ising_point_uncond.2.1.2⟩

example {de : ℝ} (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    de ≠ 131 / 125 ∧ (ising3dDeltaSigma, de) ∉ mixedAllExcludedPoints :=
  ⟨D.ising_point_uncond.2.2.1.2.2.2.2.2, D.ising_point_uncond.2.2.2⟩

example {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi de : ℝ}
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ising3dDeltaSigma de)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) : isingNu de < 50 / 77 :=
  (ising_island_capstone_pde_uncond hI hSys D).2.1

end PhyslibExtTest.Criticality.Bootstrap3DIsingPDEUncond
