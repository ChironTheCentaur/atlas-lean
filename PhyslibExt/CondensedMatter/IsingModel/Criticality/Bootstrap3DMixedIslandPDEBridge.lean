/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandBox
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingPDEUncond

/-!
# The island box on the PDE route, and box-parametric enclosures (P46-A2)

`Bootstrap3DMixedIslandBox` (P46-A) reduces `MixedIslandEnclosure` for the island system
`isingIslandSys Mix`, built on `IsingIslandData` (blocks carrying `c_2 = b_4 c_0` as a field), to
three slab exclusions for one fixed box. `Bootstrap3DIsingPDEUncond` (P39-D) proves the PDE-route
capstone, built on `IsingIslandDataPDE` (formal Casimir blocks, no `hc2_eq` field), with no named
Prop, but only at `Δ_σ = 0.51815` and only under `MixedIslandEnclosure`. The two do not compose:
the island system's frame came from `IsingIslandData.strip_bounds`, which needs `hc2_eq` on every
block. This module closes that gap and frees the box.

## Contents

1. **Section A (`RPUniform`): the strip-uniform `Λ = 7` bound on the PDE route.**
   `bootstrap3d_ising_lambda7_rp_uniform_gap_and_nu_bound`: for every `Δ_σ ∈ [1/2, 5184/10000]`,
   every `Unitary3DCrossingSolution7RP` has a scalar with `Δ_ε < 73/50` and
   `1 / (3 - Δ_ε) < 50/77`. It runs the strip functional `ising3dDualAlpha7B4U` through
   `Unitary3DCrossingSolution7PDE.exists_scalar_lt_allSpins`: scalars get `c_1 = b_2 c_0`,
   `c_2 = b_4 c_0` from the Casimir series, and spinning blocks are only used through `b_2`, so no
   `hc2_eq` and no `CasimirFormalB2Exact` hypothesis enter. `RadialGegenbauerPositivity` is the
   theorem `radialGegenbauerPositivity_uncond`.
2. **Section B (`StripPDE`): the strip bounds and the island system on the PDE route.**
   `IsingIslandDataPDE.strip_bounds_uncond` (`1/2 < Δ_ε < 73/50`, `2/5 < ν < 50/77`, none of the
   twenty mixed exclusion points), `isingIslandSysPDE Mix` (the twin of `isingIslandSys Mix`),
   its proved frame `isingIslandSysPDE_frame`, and the strip-parametric capstone
   `ising_island_capstone_pde_uncond_strip`, which gives the `η` and `ν` bounds for every
   `Δ_σ` in the strip, under the enclosure only.
3. **Section C (`ParamBox`): box-parametric enclosure wrappers.** For any system whose solutions
   lie in the frame `[1/2, 5184/10000] × [1/2, 73/50]` and any box `(sLo, sHi) × (eLo, eHi)`:
   * three slabs suffice when `5184/10000 < sHi` (the right slab is empty):
     `mixedIslandEnclosure_of_frame_three`, `mixedIslandEnclosure_of_grids_three`;
   * four slabs (left, right, below, above) in general, which is the form needed when
     `sHi ≤ 5184/10000`: `mixedIslandEnclosure_of_frame_four`,
     `mixedIslandEnclosure_of_grids_four`.
   The frame is discharged for both island systems (`isingIslandBoxParam_*`,
   `isingIslandBoxParamPDE_*`), so P46-C1/C2 can certify any wider box.
4. **Section D (`PDEBox`): the P46-A box on the PDE route.** `isingIslandBoxPDE_enclosure` and
   `isingIslandBoxPDE_capstone`: the same three slab Props as P46-A, now for
   `isingIslandSysPDE Mix`, give `17/500 < η < 39/1000` and `5/8 < ν < 40/63` with no named
   block Prop.

## Comparison

| quantity | `IsingIslandData` route (P46-A) | `IsingIslandDataPDE` route (here) |
|---|---|---|
| strip `Δ_ε < 73/50` | `IsingIslandData.strip_bounds` | `IsingIslandDataPDE.strip_bounds_uncond` |
| frame | `isingIslandSys_frame` | `isingIslandSysPDE_frame` |
| box | fixed `[517/1000, 5195/10000] × [7/5, 57/40]` | any box, 3 or 4 slabs |
| `η` from the P46-A box | `(17/500, 39/1000)` | `(17/500, 39/1000)` |
| `ν` from the P46-A box | `(5/8, 40/63)` | `(5/8, 40/63)` |

The spin-2 window `307/100` of `isingIslandBox_capstone` uses the `Λ = 7` solution as a
`Unitary3DCrossingSolution7` with `c_1 = b_2 c_0` on every block; it is not restated here.

## Scope

No new mathematics: every statement is wiring of results already proved. `MixedIslandEnclosure`
and the slab exclusions stay hypotheses; their certificates are packets P46-C1/C2.
-/

@[expose] public section

open Set

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. The strip-uniform `Λ = 7` bound on the PDE route -/

section RPUniform

/-- **Uniform `Λ = 7` headline on the PDE route, no named Prop.** For every
`Δ_σ = a ∈ [1/2, 5184/10000]`, every unitary formal-series crossing solution at `a` has a scalar
with `Δ_ε < 73/50` and `1 / (3 - Δ_ε) < 50/77`. No `hc2_eq` field and no `CasimirFormalB2Exact`
hypothesis. -/
theorem bootstrap3d_ising_lambda7_rp_uniform_gap_and_nu_bound {a : ℝ}
    (ha0 : b4UniformStripLo ≤ a) (ha1 : a ≤ b4UniformStripHi)
    (S : Unitary3DCrossingSolution7RP a) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 := by
  obtain ⟨i, hspin, hdim⟩ :=
    (S.toPDE radialGegenbauerPositivity_uncond).exists_scalar_lt_allSpins
      ising3dDualAlpha7B4U (ising3dDualAlpha7B4U_identity_pos ha0 ha1)
      (fun Δ B hΔ => ising3dDualAlpha7B4U_scalar_nonneg ha0 ha1 hΔ B)
      (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha7B4U_spinning_nonneg ha0 ha1 hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hd : S.dim i < 73 / 50 := hdim
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

end RPUniform

/-! ## B. Strip bounds and the island system on the PDE route -/

section StripPDE

namespace IsingIslandDataPDE

variable {ds de : ℝ}

/-- `Δ_ε < 73/50` uniformly on the strip, on the PDE route. -/
theorem de_lt_of_strip (D : IsingIslandDataPDE ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) : de < 73 / 50 := by
  obtain ⟨i, hs, hd, -⟩ := bootstrap3d_ising_lambda7_rp_uniform_gap_and_nu_bound h0 h1 D.single
  exact (D.heps_lowest i hs).trans_lt hd

/-- **Strip bounds on the PDE route, no named Prop.** For `Δ_σ ∈ [1/2, 5184/10000]`:
`1/2 < Δ_ε < 73/50`, `2/5 < ν < 50/77`, and `(Δ_σ, Δ_ε)` is none of the twenty mixed exclusion
points. -/
theorem strip_bounds_uncond (D : IsingIslandDataPDE ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (ds, de) ∉ mixedAllExcludedPoints := by
  have hde := D.de_lt_of_strip h0 h1
  have hn : 2 / 5 < isingNu de := by
    have := isingNu_lt_isingNu D.half_lt_de (by linarith : de < 3)
    unfold isingNu at this ⊢
    norm_num at this ⊢
    linarith
  refine ⟨⟨D.half_lt_de, hde⟩, ⟨hn, ?_⟩, D.not_mem_mixedAll_uncond⟩
  have := isingNu_lt_of_lt hde (by norm_num)
  norm_num at this ⊢
  exact this

end IsingIslandDataPDE

/-- The island system on the PDE route: a CFT as in `IsingIslandDataPDE` with `Δ_σ` in the strip,
whose `(Δ_σ, Δ_ε)` also solves the mixed truncation `Mix`. -/
def isingIslandSysPDE (Mix : ℝ → ℝ → Prop) (ds de : ℝ) : Prop :=
  b4UniformStripLo ≤ ds ∧ ds ≤ b4UniformStripHi ∧ Nonempty (IsingIslandDataPDE ds de) ∧ Mix ds de

/-- **The frame is a theorem on the PDE route.** Every solution of `isingIslandSysPDE Mix` lies in
`[1/2, 5184/10000] × [1/2, 73/50]`. -/
theorem isingIslandSysPDE_frame (Mix : ℝ → ℝ → Prop) (ds de : ℝ)
    (h : isingIslandSysPDE Mix ds de) :
    1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50 := by
  obtain ⟨h0, h1, ⟨D⟩, -⟩ := h
  obtain ⟨⟨hd0, hd1⟩, -⟩ := D.strip_bounds_uncond h0 h1
  unfold b4UniformStripLo at h0
  unfold b4UniformStripHi at h1
  exact ⟨h0, h1, hd0.le, hd1.le⟩

/-- A rectangle exclusion for the bare truncation `Mix` is one for the PDE island system. -/
theorem rectExcludes_isingIslandSysPDE {Mix : ℝ → ℝ → Prop} {R : IslandRect}
    (h : RectExcludes Mix R) : RectExcludes (isingIslandSysPDE Mix) R :=
  h.mono fun _ _ hs => hs.2.2.2

/-- **The island capstone on the PDE route, strip-parametric, enclosure only.** Let `D` be a CFT
as in `IsingIslandDataPDE` with `Δ_σ` anywhere in the strip, solving a mixed truncation `Sys`
enclosed in `(sLo, sHi) × (eLo, eHi)`. Then `2 sLo - 1 < η < 2 sHi - 1`,
`η ≤ 2 · 5184/10000 - 1`, `max (2/5) (1 / (3 - eLo)) < ν < 50/77`, and `ν < 1 / (3 - eHi)`
when `eHi < 3`. No named block Prop. -/
theorem ising_island_capstone_pde_uncond_strip {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi ds de : ℝ}
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ds de)
    (D : IsingIslandDataPDE ds de) (h0 : b4UniformStripLo ≤ ds) (h1 : ds ≤ b4UniformStripHi) :
    (2 * sLo - 1 < isingEta ds ∧ isingEta ds < 2 * sHi - 1 ∧
        isingEta ds ≤ 2 * b4UniformStripHi - 1) ∧
      (max (2 / 5) (1 / (3 - eLo)) < isingNu de ∧ isingNu de < 50 / 77 ∧
        (eHi < 3 → isingNu de < 1 / (3 - eHi))) := by
  obtain ⟨hs0, hs1, he0, he1⟩ := hI ds de hSys
  obtain ⟨⟨-, hde⟩, ⟨hn0, hn1⟩, -⟩ := D.strip_bounds_uncond h0 h1
  have hde3 : de < 3 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hn1, fun h => isingNu_lt_of_lt he1 h⟩⟩
  · unfold isingEta; linarith
  · unfold isingEta; linarith
  · unfold isingEta; linarith
  · exact max_lt hn0 (isingNu_lt_isingNu he0 hde3)

/-- The strip-parametric capstone for the PDE island system itself: the CFT is taken from the
system, so no separate `IsingIslandDataPDE` argument. -/
theorem isingIslandSysPDE_capstone {Mix : ℝ → ℝ → Prop} {sLo sHi eLo eHi ds de : ℝ}
    (hI : MixedIslandEnclosure (isingIslandSysPDE Mix) sLo sHi eLo eHi)
    (hS : isingIslandSysPDE Mix ds de) :
    (2 * sLo - 1 < isingEta ds ∧ isingEta ds < 2 * sHi - 1 ∧
        isingEta ds ≤ 2 * b4UniformStripHi - 1) ∧
      (max (2 / 5) (1 / (3 - eLo)) < isingNu de ∧ isingNu de < 50 / 77 ∧
        (eHi < 3 → isingNu de < 1 / (3 - eHi))) := by
  obtain ⟨D⟩ := hS.2.2.1
  exact ising_island_capstone_pde_uncond_strip hI hS D hS.1 hS.2.1

end StripPDE

/-! ## C. Box-parametric enclosures -/

section ParamBox

/-- **Three slabs, any box with `5184/10000 < sHi`.** If every solution of `Sys` lies in the frame
`[1/2, 5184/10000] × [1/2, 73/50]`, the right slab is empty, and the left slab
`[1/2, sLo] × [1/2, 73/50]`, the slab below `[sLo, 5184/10000] × [1/2, eLo]` and the slab above
`[sLo, 5184/10000] × [eHi, 73/50]` excluded give the enclosure. -/
theorem mixedIslandEnclosure_of_frame_three {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi : ℝ}
    (hfr : ∀ ds de, Sys ds de → 1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50)
    (hs : 5184 / 10000 < sHi)
    (hL : SlabExcluded Sys (1 / 2) sLo (1 / 2) (73 / 50))
    (hB : SlabExcluded Sys sLo (5184 / 10000) (1 / 2) eLo)
    (hT : SlabExcluded Sys sLo (5184 / 10000) eHi (73 / 50)) :
    MixedIslandEnclosure Sys sLo sHi eLo eHi := by
  have hS1 : ∀ ds de, Sys ds de → ds ≤ 5184 / 10000 := fun ds de h => (hfr ds de h).2.1
  exact mixedIslandEnclosure_of_slabs hfr hL (slabExcluded_of_lt hs)
    (slabExcluded_of_frame hS1 hB) (slabExcluded_of_frame hS1 hT)

/-- **Four slabs, any box.** Left `[1/2, sLo] × [1/2, 73/50]`, right
`[sHi, 5184/10000] × [1/2, 73/50]`, below `[sLo, sHi] × [1/2, eLo]`, above
`[sLo, sHi] × [eHi, 73/50]`. This is the form for a box with `sHi ≤ 5184/10000`, where the right
slab is not empty. -/
theorem mixedIslandEnclosure_of_frame_four {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi : ℝ}
    (hfr : ∀ ds de, Sys ds de → 1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50)
    (hL : SlabExcluded Sys (1 / 2) sLo (1 / 2) (73 / 50))
    (hR : SlabExcluded Sys sHi (5184 / 10000) (1 / 2) (73 / 50))
    (hB : SlabExcluded Sys sLo sHi (1 / 2) eLo)
    (hT : SlabExcluded Sys sLo sHi eHi (73 / 50)) :
    MixedIslandEnclosure Sys sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_slabs hfr hL hR hB hT

/-- **Three grids, any box with `5184/10000 < sHi`.** -/
theorem mixedIslandEnclosure_of_grids_three {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi : ℝ}
    (hfr : ∀ ds de, Sys ds de → 1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50)
    (hs : 5184 / 10000 < sHi)
    (GLe : SlabGrid (1 / 2) sLo (1 / 2) (73 / 50))
    (GBe : SlabGrid sLo (5184 / 10000) (1 / 2) eLo)
    (GTo : SlabGrid sLo (5184 / 10000) eHi (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes Sys (GLe.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes Sys (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes Sys (GTo.cell k l)) :
    MixedIslandEnclosure Sys sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_frame_three hfr hs (GLe.excluded hL) (GBe.excluded hB) (GTo.excluded hT)

/-- **Four grids, any box.** -/
theorem mixedIslandEnclosure_of_grids_four {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi : ℝ}
    (hfr : ∀ ds de, Sys ds de → 1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50)
    (GLe : SlabGrid (1 / 2) sLo (1 / 2) (73 / 50))
    (GRi : SlabGrid sHi (5184 / 10000) (1 / 2) (73 / 50))
    (GBe : SlabGrid sLo sHi (1 / 2) eLo)
    (GTo : SlabGrid sLo sHi eHi (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes Sys (GLe.cell k l))
    (hR : ∀ k < GRi.K, ∀ l < GRi.L, RectExcludes Sys (GRi.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes Sys (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes Sys (GTo.cell k l)) :
    MixedIslandEnclosure Sys sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_frame_four hfr (GLe.excluded hL) (GRi.excluded hR) (GBe.excluded hB)
    (GTo.excluded hT)

/-- Three grids for `isingIslandSys Mix` (P46-A system), any box with `5184/10000 < sHi`. -/
theorem isingIslandBoxParam_enclosure_of_grids_three {Mix : ℝ → ℝ → Prop} {sLo sHi eLo eHi : ℝ}
    (hs : 5184 / 10000 < sHi)
    (GLe : SlabGrid (1 / 2) sLo (1 / 2) (73 / 50))
    (GBe : SlabGrid sLo (5184 / 10000) (1 / 2) eLo)
    (GTo : SlabGrid sLo (5184 / 10000) eHi (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes (isingIslandSys Mix) (GLe.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes (isingIslandSys Mix) (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes (isingIslandSys Mix) (GTo.cell k l)) :
    MixedIslandEnclosure (isingIslandSys Mix) sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_grids_three (isingIslandSys_frame Mix) hs GLe GBe GTo hL hB hT

/-- Four grids for `isingIslandSys Mix` (P46-A system), any box. -/
theorem isingIslandBoxParam_enclosure_of_grids_four {Mix : ℝ → ℝ → Prop} {sLo sHi eLo eHi : ℝ}
    (GLe : SlabGrid (1 / 2) sLo (1 / 2) (73 / 50))
    (GRi : SlabGrid sHi (5184 / 10000) (1 / 2) (73 / 50))
    (GBe : SlabGrid sLo sHi (1 / 2) eLo)
    (GTo : SlabGrid sLo sHi eHi (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes (isingIslandSys Mix) (GLe.cell k l))
    (hR : ∀ k < GRi.K, ∀ l < GRi.L, RectExcludes (isingIslandSys Mix) (GRi.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes (isingIslandSys Mix) (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes (isingIslandSys Mix) (GTo.cell k l)) :
    MixedIslandEnclosure (isingIslandSys Mix) sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_grids_four (isingIslandSys_frame Mix) GLe GRi GBe GTo hL hR hB hT

/-- Three grids for `isingIslandSysPDE Mix`, any box with `5184/10000 < sHi`. -/
theorem isingIslandBoxParamPDE_enclosure_of_grids_three {Mix : ℝ → ℝ → Prop}
    {sLo sHi eLo eHi : ℝ} (hs : 5184 / 10000 < sHi)
    (GLe : SlabGrid (1 / 2) sLo (1 / 2) (73 / 50))
    (GBe : SlabGrid sLo (5184 / 10000) (1 / 2) eLo)
    (GTo : SlabGrid sLo (5184 / 10000) eHi (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes (isingIslandSysPDE Mix) (GLe.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes (isingIslandSysPDE Mix) (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes (isingIslandSysPDE Mix) (GTo.cell k l)) :
    MixedIslandEnclosure (isingIslandSysPDE Mix) sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_grids_three (isingIslandSysPDE_frame Mix) hs GLe GBe GTo hL hB hT

/-- Four grids for `isingIslandSysPDE Mix`, any box. -/
theorem isingIslandBoxParamPDE_enclosure_of_grids_four {Mix : ℝ → ℝ → Prop}
    {sLo sHi eLo eHi : ℝ}
    (GLe : SlabGrid (1 / 2) sLo (1 / 2) (73 / 50))
    (GRi : SlabGrid sHi (5184 / 10000) (1 / 2) (73 / 50))
    (GBe : SlabGrid sLo sHi (1 / 2) eLo)
    (GTo : SlabGrid sLo sHi eHi (73 / 50))
    (hL : ∀ k < GLe.K, ∀ l < GLe.L, RectExcludes (isingIslandSysPDE Mix) (GLe.cell k l))
    (hR : ∀ k < GRi.K, ∀ l < GRi.L, RectExcludes (isingIslandSysPDE Mix) (GRi.cell k l))
    (hB : ∀ k < GBe.K, ∀ l < GBe.L, RectExcludes (isingIslandSysPDE Mix) (GBe.cell k l))
    (hT : ∀ k < GTo.K, ∀ l < GTo.L, RectExcludes (isingIslandSysPDE Mix) (GTo.cell k l)) :
    MixedIslandEnclosure (isingIslandSysPDE Mix) sLo sHi eLo eHi :=
  mixedIslandEnclosure_of_grids_four (isingIslandSysPDE_frame Mix) GLe GRi GBe GTo hL hR hB hT

end ParamBox

/-! ## D. The P46-A box on the PDE route -/

section PDEBox

/-- **The P46-A box on the PDE route from three slab exclusions.** -/
theorem isingIslandBoxPDE_enclosure {Mix : ℝ → ℝ → Prop}
    (hL : SlabExcluded (isingIslandSysPDE Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSysPDE Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSysPDE Mix) islandBoxSLo (5184 / 10000) islandBoxEHi
      (73 / 50)) :
    MixedIslandEnclosure (isingIslandSysPDE Mix) islandBoxSLo islandBoxSHi islandBoxELo
      islandBoxEHi :=
  mixedIslandEnclosure_of_frame_three (isingIslandSysPDE_frame Mix)
    (by unfold islandBoxSHi; norm_num) hL hB hT

/-- **The P46-A box capstone on the PDE route, no named block Prop.** Under the three slab
exclusions, every CFT of `isingIslandSysPDE Mix` has `17/500 < η < 39/1000` and
`5/8 < ν < 40/63`. -/
theorem isingIslandBoxPDE_capstone {Mix : ℝ → ℝ → Prop} {ds de : ℝ}
    (hL : SlabExcluded (isingIslandSysPDE Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSysPDE Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSysPDE Mix) islandBoxSLo (5184 / 10000) islandBoxEHi
      (73 / 50))
    (hS : isingIslandSysPDE Mix ds de) :
    (17 / 500 < isingEta ds ∧ isingEta ds < 39 / 1000 ∧ isingEta ds ≤ 46 / 1250) ∧
      (5 / 8 < isingNu de ∧ isingNu de < 40 / 63) := by
  obtain ⟨⟨e0, e1, e2⟩, ⟨n0, -, n2⟩⟩ :=
    isingIslandSysPDE_capstone (isingIslandBoxPDE_enclosure hL hB hT) hS
  unfold islandBoxSLo islandBoxSHi b4UniformStripHi at *
  unfold islandBoxELo at n0
  unfold islandBoxEHi at n2
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_, ?_⟩
  · have : (5 / 8 : ℝ) = 1 / (3 - 7 / 5) := by norm_num
    rw [this]
    exact lt_of_le_of_lt (le_max_right _ _) n0
  · have h := n2 (by norm_num)
    have : (1 : ℝ) / (3 - 57 / 40) = 40 / 63 := by norm_num
    rwa [this] at h

end PDEBox

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
