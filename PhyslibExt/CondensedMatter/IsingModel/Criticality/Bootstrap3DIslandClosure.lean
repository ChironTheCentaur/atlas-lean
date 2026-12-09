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

The pure-kernel tiles landed so far cover every part of the three slabs except five boxes,
whose SDPB certificates are done but whose Lean tiles are still being emitted
(`P46-C2B-WAVE1C-EMIT` and the GCP groups `botb`, `m4`, `m5`, `m7`, `m8`, `m9`). Those five boxes
are the fields of `IslandPendingBoxes`; the closure is proved from it, with no other assumption.
Once the tiles land, each field is discharged by re-running the emitter on its box, and
`isingIsland_enclosure_of_pending` becomes unconditional.

| field | `Δ_σ` | `Δ_ε` | pending boxes |
| --- | --- | --- | --- |
| `bottom` | `[517/1000, 324/625]` | `[6/5, 7/5]` | `bot_b3_a/b`, `bot_b4`, `bot_b5_a/b`, `bot_b6` |
| `left1` | `[253/500, 509/1000]` | `[23/20, 127/100]` | `left_m4` |
| `left2` | `[509/1000, 64/125]` | `[23/20, 133/100]` | `left_m5_a/b` |
| `left3` | `[64/125, 103/200]` | `[6/5, 69/50]` | `left_m7_a`, `left_m7_b_a`, `left_m7_b_b` |
| `left4` | `[103/200, 517/1000]` | `[6/5, 141/100]` | `left_m8_a/b`, `left_m9` |

## 2. Main results

* `slabExcluded_glue_s`, `slabExcluded_glue_e`: two adjacent excluded slabs glue.
* `ising_left_slab_excluded_of_pending`, `ising_bottom_slab_excluded_of_pending`.
* `isingIsland_enclosure_of_pending`, `isingIsland_capstone_of_pending`.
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

/-- The five boxes whose SDPB certificates exist but whose pure-kernel tiles have not landed yet
(see the module docstring). Each field is a `SlabExcluded` statement for the `Λ = 15` island
system on one box. -/
structure IslandPendingBoxes.{u, v} : Prop where
  bottom : SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
    (517 / 1000) (324 / 625) (6 / 5) (7 / 5)
  left1 : SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
    (253 / 500) (509 / 1000) (23 / 20) (127 / 100)
  left2 : SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
    (509 / 1000) (64 / 125) (23 / 20) (133 / 100)
  left3 : SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
    (64 / 125) (103 / 200) (6 / 5) (69 / 50)
  left4 : SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
    (103 / 200) (517 / 1000) (6 / 5) (141 / 100)

/-- The left slab `[1/2, islandBoxSLo] × [1/2, 73/50]`, from the glued tiles and the four
pending left boxes. -/
theorem ising_left_slab_excluded_of_pending.{u, v} (P : IslandPendingBoxes.{u, v}) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (1 / 2) islandBoxSLo (1 / 2) (73 / 50) := by
  unfold islandBoxSLo
  refine slabExcluded_glue_s ising_left_c0_rect_excluded.{u, v} ?_
  refine slabExcluded_glue_s
    (slabExcluded_glue_e ising_left_c1_lo_rect_excluded.{u, v}
      (slabExcluded_glue_e P.left1 ising_left_c1_hi_rect_excluded.{u, v})) ?_
  refine slabExcluded_glue_s
    (slabExcluded_glue_e ising_left_c2_lo_rect_excluded.{u, v}
      (slabExcluded_glue_e P.left2 ising_left_c2_hi_rect_excluded.{u, v})) ?_
  exact slabExcluded_glue_s
    (slabExcluded_glue_e ising_left_c3_lo_rect_excluded.{u, v}
      (slabExcluded_glue_e P.left3 ising_left_c3_hi_rect_excluded.{u, v}))
    (slabExcluded_glue_e ising_left_c4_lo_rect_excluded.{u, v}
      (slabExcluded_glue_e P.left4 ising_left_c4_hi_rect_excluded.{u, v}))

/-- The bottom slab `[islandBoxSLo, 5184/10000] × [1/2, islandBoxELo]`, from the glued tiles and
the pending bottom box. -/
theorem ising_bottom_slab_excluded_of_pending.{u, v} (P : IslandPendingBoxes.{u, v}) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo := by
  unfold islandBoxSLo islandBoxELo
  rw [show (5184 : ℝ) / 10000 = 324 / 625 by norm_num]
  exact slabExcluded_glue_e ising_bottom_lo_rect_excluded.{u, v} P.bottom

/-- The top slab `[islandBoxSLo, 5184/10000] × [islandBoxEHi, 73/50]` is covered by landed tiles
alone. -/
theorem ising_top_slab_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50) := by
  unfold islandBoxSLo islandBoxEHi
  rw [show (5184 : ℝ) / 10000 = 324 / 625 by norm_num]
  exact ising_top_rect_excluded.{u, v}

/-- **3D Ising island enclosure from the pending boxes.** Every solution of
`isingIslandSysPDE (isingMixedODE 15)` lies in `(islandBoxSLo, islandBoxSHi) ×
(islandBoxELo, islandBoxEHi)`, given only the five boxes of `IslandPendingBoxes`. -/
theorem isingIsland_enclosure_of_pending.{u, v} (P : IslandPendingBoxes.{u, v}) :
    MixedIslandEnclosure
      (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      islandBoxSLo islandBoxSHi islandBoxELo islandBoxEHi :=
  isingIslandBoxPDE_enclosure
    (ising_left_slab_excluded_of_pending P)
    (ising_bottom_slab_excluded_of_pending P)
    ising_top_slab_excluded.{u, v}

/-- **3D Ising critical exponents from the pending boxes:** `17/500 < η < 39/1000`,
`η ≤ 46/1250` and `5/8 < ν < 40/63`, given only the five boxes of `IslandPendingBoxes`. -/
theorem isingIsland_capstone_of_pending.{u, v} (P : IslandPendingBoxes.{u, v}) {ds de : ℝ}
    (hS : isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)) ds de) :
    (17 / 500 < isingEta ds ∧ isingEta ds < 39 / 1000 ∧ isingEta ds ≤ 46 / 1250) ∧
      (5 / 8 < isingNu de ∧ isingNu de < 40 / 63) :=
  isingIslandBoxPDE_capstone
    (ising_left_slab_excluded_of_pending P)
    (ising_bottom_slab_excluded_of_pending P)
    ising_top_slab_excluded.{u, v} hS

end Bootstrap3D
end Criticality
end Ising
end StatMech
