/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedIslandPDEBridge`

* The strip-uniform `Λ = 7` bound on the PDE route, at both ends of the strip.
* The PDE-route strip bounds, frame and strip-parametric capstone.
* The box-parametric enclosures, and a control: with `sHi ≤ 5184/10000` the three slabs of the
  three-slab form are excluded while the enclosure fails, so its hypothesis `5184/10000 < sHi`
  cannot be dropped.
* The P46-A box on the PDE route.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedIslandPDEBridge

open StatMech.Ising.Criticality.Bootstrap3D

example (S : Unitary3DCrossingSolution7RP (1 / 2)) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 :=
  let ⟨i, hs, hd, _⟩ := bootstrap3d_ising_lambda7_rp_uniform_gap_and_nu_bound
    (by unfold b4UniformStripLo; norm_num) (by unfold b4UniformStripHi; norm_num) S
  ⟨i, hs, hd⟩

example (S : Unitary3DCrossingSolution7RP (5184 / 10000)) :
    ∃ i : S.ι, S.spin i = 0 ∧ 1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  let ⟨i, hs, _, hn⟩ := bootstrap3d_ising_lambda7_rp_uniform_gap_and_nu_bound
    (by unfold b4UniformStripLo; norm_num) (by unfold b4UniformStripHi; norm_num) S
  ⟨i, hs, hn⟩

example {ds de : ℝ} (D : IsingIslandDataPDE ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) : isingNu de < 50 / 77 :=
  (D.strip_bounds_uncond h0 h1).2.1.2

example {ds de : ℝ} (D : IsingIslandDataPDE ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) : (ds, de) ∉ mixedAllExcludedPoints :=
  (D.strip_bounds_uncond h0 h1).2.2

example {Mix : ℝ → ℝ → Prop} {ds de : ℝ} (h : isingIslandSysPDE Mix ds de) : de ≤ 73 / 50 :=
  (isingIslandSysPDE_frame Mix ds de h).2.2.2

example {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi ds de : ℝ}
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ds de)
    (D : IsingIslandDataPDE ds de) (h0 : b4UniformStripLo ≤ ds) (h1 : ds ≤ b4UniformStripHi) :
    isingEta ds < 2 * sHi - 1 ∧ isingNu de < 50 / 77 :=
  let h := ising_island_capstone_pde_uncond_strip hI hSys D h0 h1
  ⟨h.1.2.1, h.2.2.1⟩

/-- A wider box than P46-A's, through the four-grid form on the PDE route. -/
example {Mix : ℝ → ℝ → Prop}
    (GLe : SlabGrid (1 / 2) (51 / 100) (1 / 2) (73 / 50))
    (GRi : SlabGrid (5183 / 10000) (5184 / 10000) (1 / 2) (73 / 50))
    (GBe : SlabGrid (51 / 100) (5183 / 10000) (1 / 2) (13 / 10))
    (GTo : SlabGrid (51 / 100) (5183 / 10000) (3 / 2) (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes (isingIslandSysPDE Mix) (GLe.cell k l))
    (hR : ∀ k < GRi.K, ∀ l < GRi.L, RectExcludes (isingIslandSysPDE Mix) (GRi.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes (isingIslandSysPDE Mix) (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes (isingIslandSysPDE Mix) (GTo.cell k l)) :
    MixedIslandEnclosure (isingIslandSysPDE Mix) (51 / 100) (5183 / 10000) (13 / 10) (3 / 2) :=
  isingIslandBoxParamPDE_enclosure_of_grids_four GLe GRi GBe GTo hL hR hB hT

/-- A wider box through the three-grid form on the P46-A system. -/
example {Mix : ℝ → ℝ → Prop}
    (GLe : SlabGrid (1 / 2) (51 / 100) (1 / 2) (73 / 50))
    (GBe : SlabGrid (51 / 100) (5184 / 10000) (1 / 2) (13 / 10))
    (GTo : SlabGrid (51 / 100) (5184 / 10000) (3 / 2) (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes (isingIslandSys Mix) (GLe.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes (isingIslandSys Mix) (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes (isingIslandSys Mix) (GTo.cell k l)) :
    MixedIslandEnclosure (isingIslandSys Mix) (51 / 100) (52 / 100) (13 / 10) (3 / 2) :=
  isingIslandBoxParam_enclosure_of_grids_three (by norm_num) GLe GBe GTo hL hB hT

/-- One point in the right slab `[518/1000, 5184/10000]`. -/
def rightPoint (ds de : ℝ) : Prop := ds = 5184 / 10000 ∧ de = 1

/-- **Control.** For `sHi = 518/1000 ≤ 5184/10000` the three slabs of the three-slab form are all
excluded and the frame holds, yet the enclosure fails: the hypothesis `5184/10000 < sHi` of
`mixedIslandEnclosure_of_frame_three` is needed. -/
example :
    (∀ ds de, rightPoint ds de → 1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50) ∧
      SlabExcluded rightPoint (1 / 2) (517 / 1000) (1 / 2) (73 / 50) ∧
      SlabExcluded rightPoint (517 / 1000) (5184 / 10000) (1 / 2) (9 / 10) ∧
      SlabExcluded rightPoint (517 / 1000) (5184 / 10000) (11 / 10) (73 / 50) ∧
      ¬ MixedIslandEnclosure rightPoint (517 / 1000) (518 / 1000) (9 / 10) (11 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ds de ⟨rfl, rfl⟩; norm_num
  · rintro ds de - h - - ⟨rfl, -⟩; norm_num at h
  · rintro ds de - - - h ⟨-, rfl⟩; norm_num at h
  · rintro ds de - - h - ⟨-, rfl⟩; norm_num at h
  · intro hI
    have := (hI (5184 / 10000) 1 ⟨rfl, rfl⟩).2.1
    norm_num at this

example {Mix : ℝ → ℝ → Prop} {ds de : ℝ}
    (hL : SlabExcluded (isingIslandSysPDE Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSysPDE Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSysPDE Mix) islandBoxSLo (5184 / 10000) islandBoxEHi
      (73 / 50))
    (hS : isingIslandSysPDE Mix ds de) : 5 / 8 < isingNu de ∧ isingNu de < 40 / 63 :=
  (isingIslandBoxPDE_capstone hL hB hT hS).2

end PhyslibExtTest.Criticality.Bootstrap3DMixedIslandPDEBridge
