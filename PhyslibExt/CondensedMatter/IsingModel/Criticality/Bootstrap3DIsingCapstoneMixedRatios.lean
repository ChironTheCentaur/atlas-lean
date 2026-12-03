/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingCapstoneSync
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLevelRatioProof

/-!
# 3D Ising PDE capstone with the mixed Casimir ratios discharged

`Bootstrap3DIsingCapstoneSync` states the PDE-route capstone under two named Props,
`RadialGegenbauerPositivity` and `MixedCasimirRatiosExact ℓ` for `ℓ ≥ 4`.
`Bootstrap3DMixedLevelRatioProof` proves the second at every spin
(`mixedCasimirRatiosExact_every`). This module plugs that in, so the PDE-route capstone rests on
`RadialGegenbauerPositivity` alone, and every mixed exclusion on the PDE route needs no named Prop.

## Contents

* `mixedCasimirRatiosExact_ge_four`: the hypothesis shape `∀ ℓ ≥ 4, MixedCasimirRatiosExact ℓ`
  used throughout the island capstones, as a theorem.
* `MixedCorrelator3DSolutionPDE.toExactUncond`, `MixedCorrelator3DSolution5PDE.toSolution5Uncond`:
  PDE-route mixed solutions are exact mixed solutions, with no hypothesis.
* `mixedGrid_excludes_pde_uncond`, `mixedCert5_excludes_pde_uncond`,
  `mixedAll_excludes_pde_uncond`: the twelve-point grid, the `Λ = 5` point and all twenty mixed
  exclusion points on the PDE route, with no named Prop.
* `IsingIslandDataPDE.not_mem_mixedAll_uncond`: the PDE-route CFT avoids all twenty points, with
  no named Prop.
* `IsingIslandDataPDE.ising_point_rgp`: the PDE-route capstone at `Δ_σ = 0.51815` under
  `RadialGegenbauerPositivity` only.
* `ising_island_capstone_pde_rgp`: the island statement on the PDE route under
  `RadialGegenbauerPositivity` and `MixedIslandEnclosure` only.

## Named Props after this module

Abbreviations: `B2` = `CasimirFormalB2Exact` (even `ℓ ≥ 6`), `RGP` =
`RadialGegenbauerPositivity`, `MCR` = `MixedCasimirRatiosExact` (`ℓ ≥ 4`), `MIE` =
`MixedIslandEnclosure`.

| result | named Props |
|---|---|
| `IsingIslandDataPDE.ising_point` (P41) | `B2`, `RGP`, `MCR` |
| `IsingIslandDataPDE.ising_point_sync` (P41-B) | `RGP`, `MCR` |
| `IsingIslandDataPDE.ising_point_rgp` (here) | `RGP` |
| `ising_island_capstone_pde` (P41-B) | `RGP`, `MCR`, `MIE` |
| `ising_island_capstone_pde_rgp` (here) | `RGP`, `MIE` |
| `IsingIslandDataPDE.not_mem_mixedAll` (P41-B) | `MCR` |
| `IsingIslandDataPDE.not_mem_mixedAll_uncond` (here) | none |

## Scope

As in `Bootstrap3DIsingIslandCapstone`: unitary radial expansions, summability and the truncated
crossing equations are hypotheses carried by the solution structures, and the closed island is the
named Prop `MixedIslandEnclosure` over an abstract system. Nothing here derives conformal
invariance or the scaling limit of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. The mixed ratio hypothesis is a theorem -/

section MixedRatiosDischarged

/-- `MixedCasimirRatiosExact ℓ` for every `ℓ ≥ 4`, in the shape the island capstones take it. -/
theorem mixedCasimirRatiosExact_ge_four : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ :=
  fun ℓ _ => mixedCasimirRatiosExact_every ℓ

/-- A `Λ = 3` PDE-route mixed solution is an exact mixed solution, with no hypothesis. -/
def MixedCorrelator3DSolutionPDE.toExactUncond {ds de : ℝ}
    (S : MixedCorrelator3DSolutionPDE ds de) : MixedCorrelator3DSolutionExact ds de :=
  S.toExact mixedCasimirRatiosExact_ge_four

/-- A `Λ = 5` PDE-route mixed solution is a `Λ = 5` mixed solution, with no hypothesis. -/
def MixedCorrelator3DSolution5PDE.toSolution5Uncond {ds de : ℝ}
    (S : MixedCorrelator3DSolution5PDE ds de) : MixedCorrelator3DSolution5 ds de :=
  S.toSolution5 mixedCasimirRatiosExact_ge_four

/-- **The twelve-point grid on the PDE route, no named Prop.** -/
theorem mixedGrid_excludes_pde_uncond {ds de : ℝ} (h : (ds, de) ∈ mixedGridPoints)
    (S : MixedCorrelator3DSolutionPDE ds de) : False :=
  mixedGrid_excludes_pde mixedCasimirRatiosExact_ge_four h S

/-- **The `Λ = 5` exclusion of `(0.51815, 1.045)` on the PDE route, no named Prop.** -/
theorem mixedCert5_excludes_pde_uncond
    (S : MixedCorrelator3DSolution5PDE (51815 / 100000) (209 / 200)) : False :=
  mixedCert5_excludes_pde mixedCasimirRatiosExact_ge_four S

/-- **All twenty mixed exclusion points on the PDE route, no named Prop.** -/
theorem mixedAll_excludes_pde_uncond {ds de : ℝ} (h : (ds, de) ∈ mixedAllExcludedPoints)
    (S : MixedCorrelator3DSolutionPDE ds de) (S5 : MixedCorrelator3DSolution5PDE ds de) : False :=
  mixedAll_excludes h S.toExactUncond S5.toSolution5Uncond

end MixedRatiosDischarged

/-! ## B. The PDE-route capstones under `RadialGegenbauerPositivity` only -/

section CapstoneRGP

namespace IsingIslandDataPDE

variable {de : ℝ}

/-- The PDE-route CFT's `(Δ_σ, Δ_ε)` is none of the twenty certified mixed exclusion points.
No named Prop. -/
theorem not_mem_mixedAll_uncond {ds : ℝ} (D : IsingIslandDataPDE ds de) :
    (ds, de) ∉ mixedAllExcludedPoints :=
  D.not_mem_mixedAll mixedCasimirRatiosExact_ge_four

/-- **PDE-route capstone at `Δ_σ = 0.51815`, one named Prop.** Under
`RadialGegenbauerPositivity` only: `1/2 < Δ_ε < 73/50`, `2/5 < ν < 50/77`, `Δ_ε` is none of the
six excluded values of the `Δ_σ = 0.51815` column, and `(Δ_σ, Δ_ε)` is none of the twenty mixed
exclusion points. -/
theorem ising_point_rgp (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 ∧ de ≠ 209 / 200 ∧
        de ≠ 131 / 125) ∧
      (ising3dDeltaSigma, de) ∉ mixedAllExcludedPoints :=
  D.ising_point_sync hRP mixedCasimirRatiosExact_ge_four

end IsingIslandDataPDE

/-- **The island capstone on the PDE route, `RadialGegenbauerPositivity` and the island only.**
If the `Δ_σ = 0.51815` PDE-route CFT also solves a mixed truncation `Sys` enclosed in
`(sLo, sHi) × (eLo, eHi)`, then `max (2/5) (1 / (3 - eLo)) < ν < 50/77`, and
`ν < 1 / (3 - eHi)` when `eHi < 3`. -/
theorem ising_island_capstone_pde_rgp {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi de : ℝ}
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ising3dDeltaSigma de)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    max (2 / 5) (1 / (3 - eLo)) < isingNu de ∧ isingNu de < 50 / 77 ∧
      (eHi < 3 → isingNu de < 1 / (3 - eHi)) :=
  ising_island_capstone_pde hRP mixedCasimirRatiosExact_ge_four hI hSys D

end CapstoneRGP

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
