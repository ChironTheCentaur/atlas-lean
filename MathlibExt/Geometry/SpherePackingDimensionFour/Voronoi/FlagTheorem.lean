/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Voronoi/FlagTheorem.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.FlagThreeSites
public import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.Statements

@[expose] public section

set_option autoImplicit false

/-!
# Lemma 2.3

Lemma 2.3 as stated in `StatedOnly.LemFlag`, for all orders of two to five sites, from Lemma 2.2
(`LemSites`): five sites, `lem_flag_five`; four, `lem_flag_four`; three, `lem_flag_three`; two,
`lem_flag_two`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

/-- **Lemma 2.3**, from Lemma 2.2: the statement `StatedOnly.LemFlag` holds. -/
theorem lem_flag (hsites : LemSites) : StatedOnly.LemFlag := by
  intro X k x hsm
  refine ⟨fun hk => lem_flag_five hsites hsm hk, fun hk Γ hΓm hΓ => ?_⟩
  have h1 : 1 ≤ k := by
    have := hsm.card2
    simp only [Fintype.card_fin] at this
    omega
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h
  · exact lem_flag_two hsites hsm h Γ hΓm hΓ
  · exact lem_flag_three hsites hsm h Γ hΓm hΓ
  · exact lem_flag_four hsites hsm h Γ hΓ

end D4Packing.Voronoi
