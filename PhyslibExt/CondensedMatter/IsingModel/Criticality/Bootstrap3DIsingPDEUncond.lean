/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingCapstoneMixedRatios
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningAddition

/-!
# The 3D Ising PDE capstone with no named Prop (P39-D)

`Bootstrap3DIsingCapstoneMixedRatios` states the PDE-route capstone under one named Prop,
`RadialGegenbauerPositivity`. `Bootstrap3DHRSpinningAddition` proves that Prop for every spin
(`VermaSpin.radialGegenbauerPositivity_all`; the scalar case comes from
`Bootstrap3DHRWardCompleteness`). The even-spin `b_2` gap `CasimirFormalB2Exact` (`ℓ ≥ 6`) is
already a theorem (`casimirFormalB2Exact_even_ge_six`, `Bootstrap3DCasimirPDEAllSpins`). This
module plugs both in.

## Contents

* `radialGegenbauerPositivity_uncond`: `RadialGegenbauerPositivity ℓ` for every `ℓ`, as the
  hypothesis shape the capstones take.
* `bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_uncond`: the `Λ = 7` headline
  (`Δ_ε < 73/50`, `1 / (3 - Δ_ε) < 50/77`) with no named Prop.
* `IsingIslandDataPDE.ising_point_uncond`: the PDE-route capstone at `Δ_σ = 0.51815` with no
  named Prop: `1/2 < Δ_ε < 73/50`, `2/5 < ν < 50/77`, the six column exclusions and all twenty
  mixed exclusion points.
* `ising_island_capstone_pde_uncond`: the island statement on the PDE route under the island
  enclosure `MixedIslandEnclosure` only.

## Named Props after this module

Abbreviations as in `Bootstrap3DIsingCapstoneMixedRatios`.

| result | named Props |
|---|---|
| `IsingIslandDataPDE.ising_point_rgp` (P40-D) | `RGP` |
| `IsingIslandDataPDE.ising_point_uncond` (here) | none |
| `bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_noB2Gap` (P41-B) | `RGP` |
| `bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_uncond` (here) | none |
| `ising_island_capstone_pde_rgp` (P40-D) | `RGP`, `MIE` |
| `ising_island_capstone_pde_uncond` (here) | `MIE` |

`MIE` is not a block gap: it is the statement that an abstract mixed truncation `Sys` is enclosed in
a box, and it stays a hypothesis.

## Scope

As in `Bootstrap3DIsingIslandCapstone`: unitary radial expansions, summability and the truncated
crossing equations are hypotheses carried by the solution structures (`IsingIslandDataPDE`,
`Unitary3DCrossingSolution7RP`). "No named Prop" means no block-level gap is assumed; it does not
mean the CFT is constructed. Nothing here derives conformal invariance or the scaling limit of the
lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

section PDEUncond

/-- **`RadialGegenbauerPositivity ℓ` for every spin `ℓ`**, in the shape the capstones take. -/
theorem radialGegenbauerPositivity_uncond : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ :=
  VermaSpin.radialGegenbauerPositivity_all

/-- **`Λ = 7` headline, no named Prop.** Every unitary `Λ = 7` formal-series crossing solution at
`Δ_σ = 51815 / 100000` has a scalar with `Δ_ε < 73 / 50` and `1 / (3 - Δ_ε) < 50 / 77`. -/
theorem bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_uncond
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_rp_gap_and_nu_bound casimirFormalB2Exact_even_ge_six
    radialGegenbauerPositivity_uncond S

namespace IsingIslandDataPDE

variable {de : ℝ}

/-- **PDE-route capstone at `Δ_σ = 0.51815`, no named Prop.** `1/2 < Δ_ε < 73/50`,
`2/5 < ν < 50/77`, `Δ_ε` is none of the six excluded values of the `Δ_σ = 0.51815` column, and
`(Δ_σ, Δ_ε)` is none of the twenty mixed exclusion points. -/
theorem ising_point_uncond (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 ∧ de ≠ 209 / 200 ∧
        de ≠ 131 / 125) ∧
      (ising3dDeltaSigma, de) ∉ mixedAllExcludedPoints :=
  D.ising_point_rgp radialGegenbauerPositivity_uncond

end IsingIslandDataPDE

/-- **The island capstone on the PDE route, the island enclosure only.** If the
`Δ_σ = 0.51815` PDE-route CFT also solves a mixed truncation `Sys` enclosed in
`(sLo, sHi) × (eLo, eHi)`, then `max (2/5) (1 / (3 - eLo)) < ν < 50/77`, and
`ν < 1 / (3 - eHi)` when `eHi < 3`. -/
theorem ising_island_capstone_pde_uncond {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi de : ℝ}
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ising3dDeltaSigma de)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    max (2 / 5) (1 / (3 - eLo)) < isingNu de ∧ isingNu de < 50 / 77 ∧
      (eHi < 3 → isingNu de < 1 / (3 - eHi)) :=
  ising_island_capstone_pde_rgp radialGegenbauerPositivity_uncond hI hSys D

end PDEUncond

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
