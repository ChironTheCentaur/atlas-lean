/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftSlab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab

/-!
# Unconditional 3D Ising Closed 2D Island Capstone (`P46-C2b-7`)

## 1. Overview

Closes the unconditional PDE-route 3D Ising conformal bootstrap island by assembling the three
pure-kernel 2D rational slab exclusions (`Bootstrap3DLeftSlab`, `Bootstrap3DBottomSlab`,
`Bootstrap3DTopSlab`) into `isingIslandBoxPDE_enclosure` and `isingIslandBoxPDE_capstone`.

Every unitary 3D `ℤ₂`-symmetric CFT with one relevant `ℤ₂`-odd scalar `Δ_σ ∈ [1/2, 5184/10000]`,
one relevant `ℤ₂`-even scalar `Δ_ε`, and all other scalars above `3` whose `(Δ_σ, Δ_ε)` solves the
`Λ = 15` mixed-correlator ODE crossing system (`isingMixedODE 15`) is unconditionally enclosed in
the closed 2D island

`(517/1000, 5184/10000] × (7/5, 57/40)`,

yielding the unconditional critical exponent bounds:
* `17/500 < η < 39/1000` and `η ≤ 46/1250` (`0.034 < η ≤ 0.0368`),
* `5/8 < ν < 40/63` (`0.625 < ν < 0.63492...`).

Zero unproved assumptions, zero `sorry`, zero `axiom`, and zero `native_decide` remain.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

/-- **Unconditional 3D Ising 2D island enclosure on the PDE route (`Λ = 15`).**
Every solution of `isingIslandSysPDE (isingMixedODE 15)` lies strictly inside
`(islandBoxSLo, islandBoxSHi) × (islandBoxELo, islandBoxEHi)`
(`(0.517, 0.5195) × (1.400, 1.425)`), certified by pure-kernel rational slab covers. -/
theorem isingIsland_enclosure_uncond.{u, v} :
    MixedIslandEnclosure
      (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi :=
  isingIslandBoxPDE_enclosure
    ising_left_slab_excluded.{u, v}
    ising_bottom_slab_excluded.{u, v}
    ising_top_slab_excluded.{u, v}

/-- **Explicit numeric bounds on `(Δ_σ, Δ_ε)` for the unconditional 3D Ising island.**
Combines `isingIsland_enclosure_uncond` with the strip frame `Δ_σ ≤ 5184/10000` to localize
every solution of `isingIslandSysPDE (isingMixedODE 15)` in
`(517/1000, 5184/10000] × (7/5, 57/40)`. -/
theorem isingIsland_bounds_uncond.{u, v} {ds de : ℝ}
    (hS : isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)) ds de) :
    (517 : ℝ) / 1000 < ds ∧ ds ≤ (5184 : ℝ) / 10000 ∧
      (7 : ℝ) / 5 < de ∧ de < (57 : ℝ) / 40 := by
  obtain ⟨hs0, -, he0, he1⟩ := isingIsland_enclosure_uncond.{u, v} ds de hS
  have hs1 : ds ≤ (5184 : ℝ) / 10000 := (isingIslandSysPDE_frame _ ds de hS).2.1
  unfold islandBoxSLo at hs0
  unfold islandBoxELo at he0
  unfold islandBoxEHi at he1
  exact ⟨hs0, hs1, he0, he1⟩

/-- **Unconditional 3D Ising critical exponent capstone (`P46-C2b-7`).**
Every CFT solving `isingIslandSysPDE (isingMixedODE 15)` satisfies the unconditional two-sided
bounds `17/500 < η < 39/1000`, `η ≤ 46/1250`, and `5/8 < ν < 40/63`. -/
theorem isingIsland_capstone_uncond.{u, v} {ds de : ℝ}
    (hS : isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)) ds de) :
    (17 / 500 < isingEta ds ∧ isingEta ds < 39 / 1000 ∧ isingEta ds ≤ 46 / 1250) ∧
      (5 / 8 < isingNu de ∧ isingNu de < 40 / 63) :=
  isingIslandBoxPDE_capstone
    ising_left_slab_excluded.{u, v}
    ising_bottom_slab_excluded.{u, v}
    ising_top_slab_excluded.{u, v} hS

end Bootstrap3D
end Criticality
end Ising
end StatMech
