/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingIslandCapstone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDEAllSpins
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5Grid

/-!
# 3D Ising bootstrap capstone, synchronised with the all-spin Casimir PDE and the `Λ = 5` grid

`Bootstrap3DIsingIslandCapstone` puts every formalised truncation on one hypothetical CFT. Two
results landed after it:

* `Bootstrap3DCasimirPDEAllSpins` proves the `b_2` gap `CasimirFormalB2Exact ℓ` for every even
  spin (`casimirFormalB2Exact_even_ge_six`).
* `Bootstrap3DMixedLambda5Grid` excludes seven more points of the `Λ = 5` mixed system, one for
  each `Δ_σ ∈ {0.505, 0.51, 0.51815, 0.52, 0.53, 0.54, 0.55}`.

This module absorbs both.

## The even-spin restriction

`Bootstrap3DCasimirPDE` used to take `hP : ∀ ℓ ≥ 6, CasimirFormalB2Exact ℓ`. For odd `ℓ` the
resonance predicate `casimirB2Resonant` misses the resonance `j = ℓ - 3`, so that hypothesis is
very likely unsatisfiable (exact linear algebra outside Lean, recorded in
`Bootstrap3DCasimirPDEAllSpins`). It was only ever used at even spins, because unitary blocks have
even spin. On this branch `hP` is now `∀ ℓ ≥ 6, Even ℓ → CasimirFormalB2Exact ℓ` in
`Bootstrap3DCasimirPDE`, `Bootstrap3DRadialPositivity` and `Bootstrap3DIsingIslandCapstone`.
The new form is implied by the old one, so no statement got weaker
(`casimirFormalB2Exact_evenRestrict`). It is also a theorem (`casimirFormalB2Exact_even_ge_six`),
which is why it disappears from every result below.

## Contents

1. **`b_2` gap discharged.** `bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_noB2Gap`: the P39
   headline (`Δ_ε < 73/50`, `ν < 50/77`) with `RadialGegenbauerPositivity` as its only named Prop.
2. **Every mixed exclusion point in one list.** `mixedAllExcludedPoints` holds the twelve `Λ = 3`
   grid points (P30), the `Λ = 5` point `(0.51815, 1.045)` (P21) and the seven `Λ = 5` grid
   points (P21-B). `IsingIslandData.not_mem_mixedAll` and `IsingIslandDataPDE.not_mem_mixedAll`
   say that the CFT's `(Δ_σ, Δ_ε)` is none of them.
3. **Synchronised capstones.** `IsingIslandData.strip_bounds_sync` and
   `IsingIslandData.ising_point_sync` add the `Λ = 5` grid; at `Δ_σ = 0.51815` the excluded
   `Δ_ε` values grow from five to six (`131/125 = 1.048`, grid point C).
   `IsingIslandDataPDE.ising_point_sync` is the PDE-route capstone with no `CasimirFormalB2Exact`
   hypothesis; its named Props are `RadialGegenbauerPositivity` and `MixedCasimirRatiosExact ℓ`
   for `ℓ ≥ 4`. `ising_island_capstone_pde` is the island statement on the PDE route.

## Comparison: excluded mixed `Δ_ε` at `Δ_σ = 0.51815`

Every value exact as stated in its source theorem.

| `Δ_ε` excluded | source | in `IsingIslandData.ising_point` (P41) | here |
|---|---|---|---|
| `19/20`, `1`, `101815/100000`, `51/50` | `Λ = 3` grid (P30, P9) | yes | yes |
| `209/200` | `Λ = 5`, `mixedCert5_excludes` (P21) | yes | yes |
| `131/125` | `Λ = 5` grid point C (P21-B) | no | yes |
| `≈ 1.4126` (3D Ising, float) | numerical island | — | not excluded |

The largest excluded `Δ_ε` on this column is now `131/125 = 1.048` (was `209/200 = 1.045`). All
excluded points lie far below the numerical `Δ_ε`; they are point exclusions, not an island.

## Named Props after this module

Abbreviations: `B2` = `CasimirFormalB2Exact` (even `ℓ ≥ 6`), `RGP` =
`RadialGegenbauerPositivity`, `MCR` = `MixedCasimirRatiosExact` (`ℓ ≥ 4`), `MIE` =
`MixedIslandEnclosure`.

| result | named Props |
|---|---|
| `IsingIslandDataPDE.ising_point` (P41) | `B2`, `RGP`, `MCR` |
| `IsingIslandDataPDE.ising_point_sync` | `RGP`, `MCR` |
| `ising_island_capstone_pde` | `RGP`, `MCR`, `MIE` |

## Scope

As in `Bootstrap3DIsingIslandCapstone`: unitary radial expansions, summability and the truncated
crossing equations are hypotheses carried by the solution structures, the `ℤ₂`-even mixed blocks
keep their ratio fields, and the closed island is the named Prop `MixedIslandEnclosure` over an
abstract system. Nothing here derives conformal invariance or the scaling limit of the lattice
`ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. The even-spin `b_2` gap is a theorem -/

section B2GapDischarged

/-- The old all-spin hypothesis implies the even-spin one, so restricting `hP` to even spins
weakens no statement. -/
theorem casimirFormalB2Exact_evenRestrict (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → CasimirFormalB2Exact ℓ) :
    ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ :=
  fun ℓ h _ => hP ℓ h

/-- **P39 headline with the `b_2` gap discharged.** Every unitary `Λ = 7` formal-series crossing
solution at `Δ_σ = 51815 / 100000` without `c_k ≥ 0` fields has a scalar with `Δ_ε < 73 / 50`
and `1 / (3 - Δ_ε) < 50 / 77`, given only `RadialGegenbauerPositivity`. -/
theorem bootstrap3d_ising_lambda7_rp_gap_and_nu_bound_noB2Gap
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_rp_gap_and_nu_bound casimirFormalB2Exact_even_ge_six hRP S

end B2GapDischarged

/-! ## B. Every certified mixed exclusion point -/

section MixedAllPoints

/-- Every certified mixed `(Δ_σ, Δ_ε)` exclusion: the twelve `Λ = 3` grid points, the `Λ = 5`
point `(0.51815, 1.045)`, and the seven `Λ = 5` grid points. -/
def mixedAllExcludedPoints : List (ℝ × ℝ) :=
  mixedGridPoints ++ (((51815 : ℝ) / 100000, (209 : ℝ) / 200) :: mixedL5GridPoints)

/-- The list has `12 + 1 + 7 = 20` entries. -/
theorem mixedAllExcludedPoints_length : mixedAllExcludedPoints.length = 20 := by
  simp [mixedAllExcludedPoints, mixedGridPoints, mixedL5GridPoints]

/-- No `Λ = 3` exact and `Λ = 5` mixed solution pair exists at any point of the list. -/
theorem mixedAll_excludes {ds de : ℝ} (h : (ds, de) ∈ mixedAllExcludedPoints)
    (S3 : MixedCorrelator3DSolutionExact ds de) (S5 : MixedCorrelator3DSolution5 ds de) :
    False := by
  rw [mixedAllExcludedPoints, List.mem_append, List.mem_cons] at h
  rcases h with h | h | h
  · exact mixedGrid_excludes_exact h S3
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact mixedCert5_excludes S5
  · exact mixedL5Grid_excludes h S5

/-- The 3D Ising point `(0.51815, 1.4126)` is not in the list. -/
theorem ising_not_mem_mixedAll :
    ((51815 / 100000 : ℝ), (14126 / 10000 : ℝ)) ∉ mixedAllExcludedPoints := by
  rw [mixedAllExcludedPoints, List.mem_append, List.mem_cons]
  rintro (h | h | h)
  · simp only [mixedGridPoints, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at h
    norm_num at h
  · rw [Prod.mk.injEq] at h
    norm_num at h
  · exact ising_not_mem_mixedL5Grid h

end MixedAllPoints

/-! ## C. Synchronised capstones -/

section CapstoneSync

namespace IsingIslandData

variable {ds de : ℝ}

/-- The CFT's `(Δ_σ, Δ_ε)` is none of the twenty certified mixed exclusion points. -/
theorem not_mem_mixedAll (D : IsingIslandData ds de) : (ds, de) ∉ mixedAllExcludedPoints :=
  fun h => mixedAll_excludes h D.mixed D.mixed5

/-- **Strip bounds, synchronised.** `strip_bounds` with the `Λ = 5` exclusions added. -/
theorem strip_bounds_sync (D : IsingIslandData ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (∀ iT, D.single.spin iT = 2 → D.single.dim iT = 3 → 0 < D.single.weight iT →
        (7 : ℝ) / 8 ≤ cTRatioOverFree ds (D.single.weight iT * (D.single.block iT).c 0)) ∧
      (ds, de) ∉ mixedAllExcludedPoints := by
  obtain ⟨h1', h2', h3', -⟩ := D.strip_bounds h0 h1
  exact ⟨h1', h2', h3', D.not_mem_mixedAll⟩

/-- **At `Δ_σ = 0.51815`, synchronised.** `ising_point` with `Δ_ε ≠ 131/125` (grid point C)
added to the excluded values. -/
theorem ising_point_sync (D : IsingIslandData ising3dDeltaSigma de)
    (S9 : Unitary3DCrossingSolution9 ising3dDeltaSigma)
    (h9 : ∀ i, S9.spin i = 0 → de ≤ S9.dim i) :
    (1 / 2 < de ∧ de < 29 / 20) ∧ (2 / 5 < isingNu de ∧ isingNu de < 20 / 31) ∧
      (de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 ∧ de ≠ 209 / 200 ∧
        de ≠ 131 / 125) ∧
      (∃ i, D.single.spin i = 2 ∧ D.single.dim i < (315 : ℝ) / 100) ∧
      (∀ iT, D.single.spin iT = 2 → D.single.dim iT = 3 → 0 < D.single.weight iT →
        (913 : ℝ) / 1000 ≤
          cTRatioOverFree (51815 / 100000) (D.single.weight iT * (D.single.block iT).c 0)) := by
  obtain ⟨h1, h2, ⟨e1, e2, e3, e4, e5⟩, h4, h5⟩ := D.ising_point S9 h9
  refine ⟨h1, h2, ⟨e1, e2, e3, e4, e5, ?_⟩, h4, h5⟩
  rintro rfl
  exact mixedL5GridC_excludes
    (D.mixed5 : MixedCorrelator3DSolution5 (51815 / 100000) (131 / 125))

end IsingIslandData

namespace IsingIslandDataPDE

variable {ds de : ℝ}

/-- The PDE-route CFT's `(Δ_σ, Δ_ε)` is none of the twenty certified mixed exclusion points. -/
theorem not_mem_mixedAll (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (D : IsingIslandDataPDE ds de) : (ds, de) ∉ mixedAllExcludedPoints :=
  fun h => mixedAll_excludes h (D.mixed.toExact hR) (D.mixed5.toSolution5 hR)

/-- **PDE-route capstone at `Δ_σ = 0.51815` with no `b_2` gap.** Under
`RadialGegenbauerPositivity` and `MixedCasimirRatiosExact ℓ` for `ℓ ≥ 4` only:
`1/2 < Δ_ε < 73/50`, `2/5 < ν < 50/77`, `Δ_ε` is none of the six excluded values of the
`Δ_σ = 0.51815` column, and `(Δ_σ, Δ_ε)` is none of the twenty mixed exclusion points. -/
theorem ising_point_sync (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 ∧ de ≠ 209 / 200 ∧
        de ≠ 131 / 125) ∧
      (ising3dDeltaSigma, de) ∉ mixedAllExcludedPoints := by
  obtain ⟨h1, h2, ⟨e1, e2, e3, e4, e5⟩⟩ := D.ising_point casimirFormalB2Exact_even_ge_six hRP hR
  refine ⟨h1, h2, ⟨e1, e2, e3, e4, e5, ?_⟩, D.not_mem_mixedAll hR⟩
  rintro rfl
  exact mixedL5GridC_excludes
    ((D.mixed5.toSolution5 hR : MixedCorrelator3DSolution5 ising3dDeltaSigma (131 / 125)) :
      MixedCorrelator3DSolution5 (51815 / 100000) (131 / 125))

end IsingIslandDataPDE

/-- **The island capstone on the PDE route.** If the `Δ_σ = 0.51815` PDE-route CFT also solves
a mixed truncation `Sys` enclosed in `(sLo, sHi) × (eLo, eHi)`, then
`max (2/5) (1 / (3 - eLo)) < ν < 50/77`, and `ν < 1 / (3 - eHi)` when `eHi < 3`. Named Props:
`RadialGegenbauerPositivity`, `MixedCasimirRatiosExact ℓ` for `ℓ ≥ 4`, `MixedIslandEnclosure`. -/
theorem ising_island_capstone_pde {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi de : ℝ}
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ising3dDeltaSigma de)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    max (2 / 5) (1 / (3 - eLo)) < isingNu de ∧ isingNu de < 50 / 77 ∧
      (eHi < 3 → isingNu de < 1 / (3 - eHi)) := by
  obtain ⟨-, -, he0, he1⟩ := hI ising3dDeltaSigma de hSys
  obtain ⟨⟨-, hde⟩, ⟨hn0, hn1⟩, -⟩ := D.ising_point_sync hRP hR
  have hde3 : de < 3 := by linarith
  exact ⟨max_lt hn0 (isingNu_lt_isingNu he0 hde3), hn1, fun h => isingNu_lt_of_lt he1 h⟩

end CapstoneSync

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
