/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Voronoi/SumFinal.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Voronoi.SumGlobal
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cells.Flags.Theorem

@[expose] public section

set_option autoImplicit false

/-!
# The volume inequality (1.2) from Lemmas 2.2 and 2.7 and the inequalities (2.4)–(2.7)

Theorem 2.4 follows from Lemma 2.2 (`LemSites`), Lemma 2.7 (`LemLaw`) and the inequalities
(2.4)–(2.7) for the `F` of (2.1) (`Ineqs24to27`), by `thm_flags`; with the summation of Section 2.5
(`summation`) this gives (1.2) for periodic packing sets (`EqVolume`) from the same three
statements.
-/

namespace D4Packing.Voronoi

open D4Packing.CellBounds D4Packing.PackingBounds

/-- **(1.2)** for periodic packing sets, from Lemma 2.2, Lemma 2.7 and (2.4)–(2.7): the statement
`EqVolume` holds. -/
theorem volume_of_hyps (hsites : LemSites) (hlaw : LemLaw) (hineq : Ineqs24to27) : EqVolume :=
  summation hsites (thm_flags hsites hlaw hineq)

end D4Packing.Voronoi
