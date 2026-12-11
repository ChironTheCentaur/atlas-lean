/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlabGlue
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabGlue
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftSlabGlue

/-!
# 3D Ising island closure from the glued slabs (`P46-C2B-SLAB-GLUING`)

## 1. Overview

Assembles the KD-tree tile covers of `Bootstrap3DTopSlabGlue`, `Bootstrap3DBottomSlabGlue` and
`Bootstrap3DLeftSlabGlue` into the three slab exclusions that `isingIslandBoxPDE_enclosure`
needs, for the `Λ = 15` PDE-route island system `isingIslandSysPDE (isingMixedODE 15)`.

The pure-kernel tiles landed so far (493 tile theorems) cover every part of the
three slabs except the cells below: the top slab is fully covered, the bottom slab has
6 uncovered cells and the left slab 22. Each cell is one field of `BottomSlabHoles` or
`LeftSlabHoles` (emitted with the glue), stating that the `Λ = 15` mixed system has no solution
there; `IslandHoles` bundles the two and the closure is proved from it, with no other
assumption. Each tile push shrinks or removes cells when the glue is re-emitted, and once no
cell is left `isingIsland_enclosure_of_holes` becomes unconditional.

| field | `Δ_σ` | `Δ_ε` |
| --- | --- | --- |
| `BottomSlabHoles.hole0` | `[517/1000, 324/625]` | `[6/5, 33/25]` |
| `BottomSlabHoles.hole1` | `[517/1000, 324/625]` | `[33/25, 11/8]` |
| `BottomSlabHoles.hole2` | `[517/1000, 324/625]` | `[3317/2400, 174/125]` |
| `BottomSlabHoles.hole3` | `[517/1000, 324/625]` | `[349/250, 7/5]` |
| `BottomSlabHoles.hole4` | `[5177/10000, 324/625]` | `[174/125, 557/400]` |
| `BottomSlabHoles.hole5` | `[5177/10000, 324/625]` | `[2791/2000, 349/250]` |
| `LeftSlabHoles.hole0` | `[253/500, 509/1000]` | `[947/800, 127/100]` |
| `LeftSlabHoles.hole1` | `[253/500, 509/1000]` | `[23/20, 947/800]` |
| `LeftSlabHoles.hole2` | `[509/1000, 64/125]` | `[23/20, 947/800]` |
| `LeftSlabHoles.hole3` | `[509/1000, 10237/20000]` | `[947/800, 31/25]` |
| `LeftSlabHoles.hole4` | `[509/1000, 10237/20000]` | `[31/25, 133/100]` |
| `LeftSlabHoles.hole5` | `[10237/20000, 64/125]` | `[947/800, 6/5]` |
| `LeftSlabHoles.hole6` | `[10237/20000, 64/125]` | `[6/5, 31/25]` |
| `LeftSlabHoles.hole7` | `[10237/20000, 64/125]` | `[31/25, 133/100]` |
| `LeftSlabHoles.hole8` | `[64/125, 1029/2000]` | `[6/5, 129/100]` |
| `LeftSlabHoles.hole9` | `[64/125, 1029/2000]` | `[129/100, 133/100]` |
| `LeftSlabHoles.hole10` | `[64/125, 1029/2000]` | `[133/100, 267/200]` |
| `LeftSlabHoles.hole11` | `[2057/4000, 103/200]` | `[171/125, 5483/4000]` |
| `LeftSlabHoles.hole12` | `[2057/4000, 103/200]` | `[5493/4000, 2199/1600]` |
| `LeftSlabHoles.hole13` | `[1029/2000, 103/200]` | `[6/5, 129/100]` |
| `LeftSlabHoles.hole14` | `[1029/2000, 103/200]` | `[129/100, 267/200]` |
| `LeftSlabHoles.hole15` | `[103/200, 129/250]` | `[4367/3200, 1093/800]` |
| `LeftSlabHoles.hole16` | `[103/200, 129/250]` | `[4387/3200, 549/400]` |
| `LeftSlabHoles.hole17` | `[103/200, 517/1000]` | `[6/5, 32/25]` |
| `LeftSlabHoles.hole18` | `[103/200, 517/1000]` | `[32/25, 34/25]` |
| `LeftSlabHoles.hole19` | `[103/200, 517/1000]` | `[4407/3200, 141/100]` |
| `LeftSlabHoles.hole20` | `[129/250, 517/1000]` | `[1093/800, 4377/3200]` |
| `LeftSlabHoles.hole21` | `[129/250, 517/1000]` | `[549/400, 4397/3200]` |

## 2. Main results

* `slabExcluded_glue_s`, `slabExcluded_glue_e`: two adjacent excluded slabs glue.
* `IslandHoles`, `ising_left_slab_of_holes`, `ising_bottom_slab_of_holes`,
  `ising_top_slab_excluded`.
* `isingIsland_enclosure_of_holes`, `isingIsland_capstone_of_holes`.
* The same cells as explicit functional inequalities for their SDPB functionals:
  `Bootstrap3DIslandCellIneqs`.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

/-- Two excluded slabs adjacent along `Δ_σ = m` glue into one. -/
theorem slabExcluded_glue_s {Sys : ℝ → ℝ → Prop} {a m b c d : ℝ}
    (h₁ : SlabExcluded Sys a m c d) (h₂ : SlabExcluded Sys m b c d) :
    SlabExcluded Sys a b c d := by
  intro ds de ha hb hc hd
  rcases le_total ds m with h | h
  · exact h₁ ds de ha h hc hd
  · exact h₂ ds de h hb hc hd

/-- Two excluded slabs adjacent along `Δ_ε = m` glue into one. -/
theorem slabExcluded_glue_e {Sys : ℝ → ℝ → Prop} {a b c m d : ℝ}
    (h₁ : SlabExcluded Sys a b c m) (h₂ : SlabExcluded Sys a b m d) :
    SlabExcluded Sys a b c d := by
  intro ds de ha hb hc hd
  rcases le_total de m with h | h
  · exact h₁ ds de ha hb hc h
  · exact h₂ ds de ha hb h hd

/-- The cells of the left and bottom slabs that no landed tile covers yet (see the module
docstring); the top slab needs none. -/
structure IslandHoles.{u, v} : Prop where
  left : LeftSlabHoles.{u, v}
  bottom : BottomSlabHoles.{u, v}

/-- The top slab `[islandBoxSLo, 5184/10000] × [islandBoxEHi, 73/50]` is covered by landed tiles
alone. -/
theorem ising_top_slab_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50) := by
  unfold islandBoxSLo islandBoxEHi
  rw [show (5184 : ℝ) / 10000 = 324 / 625 by norm_num]
  exact ising_top_rect_excluded.{u, v}

/-- The left slab `[1/2, islandBoxSLo] × [1/2, 73/50]`, from the glued tiles and the left
cells of `IslandHoles`. -/
theorem ising_left_slab_of_holes.{u, v} (P : IslandHoles.{u, v}) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (1 / 2) islandBoxSLo (1 / 2) (73 / 50) := by
  unfold islandBoxSLo
  exact ising_left_slab_excluded_of_holes P.left

/-- The bottom slab `[islandBoxSLo, 5184/10000] × [1/2, islandBoxELo]`, from the glued tiles and
the bottom cells of `IslandHoles`. -/
theorem ising_bottom_slab_of_holes.{u, v} (P : IslandHoles.{u, v}) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo := by
  unfold islandBoxSLo islandBoxELo
  rw [show (5184 : ℝ) / 10000 = 324 / 625 by norm_num]
  exact ising_bottom_slab_excluded_of_holes P.bottom

/-- **3D Ising island enclosure from the uncovered cells.** Every solution of
`isingIslandSysPDE (isingMixedODE 15)` lies in `(islandBoxSLo, islandBoxSHi) ×
(islandBoxELo, islandBoxEHi)`, given only the cells of `IslandHoles`. -/
theorem isingIsland_enclosure_of_holes.{u, v} (P : IslandHoles.{u, v}) :
    MixedIslandEnclosure
      (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi :=
  isingIslandBoxPDE_enclosure (ising_left_slab_of_holes P) (ising_bottom_slab_of_holes P)
    ising_top_slab_excluded.{u, v}

/-- **3D Ising critical exponents from the uncovered cells:** `17/500 < η < 39/1000`,
`η ≤ 46/1250` and `5/8 < ν < 40/63`, given only the cells of `IslandHoles`. -/
theorem isingIsland_capstone_of_holes.{u, v} (P : IslandHoles.{u, v}) {ds de : ℝ}
    (hS : isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)) ds de) :
    (17 / 500 < isingEta ds ∧ isingEta ds < 39 / 1000 ∧ isingEta ds ≤ 46 / 1250) ∧
      (5 / 8 < isingNu de ∧ isingNu de < 40 / 63) :=
  isingIslandBoxPDE_capstone (ising_left_slab_of_holes P) (ising_bottom_slab_of_holes P)
    ising_top_slab_excluded.{u, v} hS

end Bootstrap3D
end Criticality
end Ising
end StatMech
