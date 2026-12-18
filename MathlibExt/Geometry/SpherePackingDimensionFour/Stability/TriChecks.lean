/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GridTri

/-!
# The finite checks of the rows `m = 9, 10, 11` of Proposition 5.5

The three grid tests of the rows `m = 9, 10, 11` (Section D.6, "Bounds on 𝓕"), the fields `tri9`,
`tri10` and `tri11` of `Hypotheses.CertificateChecks`. Each is a closed statement that the grid test
`TriGridCheck` passes for the multipliers of `TriDefs` at the printed bound.

Ported from M. Jaswal's Lean package (doi:10.5281/zenodo.25255650, Apache-2.0),
`D4Packing/Bridge/Checks.lean` (the first three definitions only), unchanged except for the module
system and line wrapping.
-/

@[expose] public section

namespace D4Packing.Bridge

/-- The check of the row `m = 9` (Section D.6, "Bounds on 𝓕"): the grid test `TriGridCheck`
passes for the 13 terms of `TriDefs` with `m = 9`, `n = 6`, grid width `1/8000`, the cells
`−8000 ≤ pp < −6960` of `p ∈ [−1, −c_*]` and `−6960 ≤ X < 4071` of `[−c_*, a]`, and the bound
`1.5991602`. (Asserted by the deposit program `tri_check.py` run on `tri_9.json` at
`D = 8000` with cap `318/625`, which prints the rational bound `159916023381/10¹¹`: its end
values, its Chebyshev bounds for `|g″|`, its integer enclosure of `y` and its minimum over cells are
the ones quantified here, and a cell `Y` compatible here lies in the program's range of `y` for
every integer root it may use.) -/
def TriM9Check : Prop := TriGridCheck 13 tri9K tri9V tri9W 9 6 8000 (-6960) 4071 (15991602 / 10 ^ 7)

/-- The check of the row `m = 10`: as `TriM9Check`, for the 11 terms of `TriDefs` with `m = 10`,
`n = 4` and the bound `1.4082434` (`tri_10.json`; the program prints
`140824342191/10¹¹`). -/
def TriM10Check : Prop :=
    TriGridCheck 11 tri10K tri10V tri10W 10 4 8000 (-6960) 4071 (14082434 / 10 ^ 7)

/-- The check of the row `m = 11`: as `TriM9Check`, for the 11 terms of `TriDefs` with `m = 11`,
`n = 2` and the bound `1.0769207` (`tri_11.json`; the program prints
`107692076607/10¹¹`). -/
def TriM11Check : Prop :=
    TriGridCheck 11 tri11K tri11V tri11W 11 2 8000 (-6960) 4071 (10769207 / 10 ^ 7)

end D4Packing.Bridge
