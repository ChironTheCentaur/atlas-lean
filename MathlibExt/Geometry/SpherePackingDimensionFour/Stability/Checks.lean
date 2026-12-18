/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Bridge/Checks.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`. Definitions that
the proofs of the certificate checks already ported (token for token) are imported from there.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.GridTri
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LemmaD5Statement
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.BoxData
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Cuts
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.TriChecks
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineCertDefs

@[expose] public section

set_option autoImplicit false

/-!
# The finite checks of Proposition 5.5

The six finite checks that the proof of Proposition 5.5 takes besides the two of Lemma D.6
(`FromChecks`): the grid tests of the rows `m = 9, 10, 11`, the grid test of the boxes, the line
tables and the gaps by exclusion (Section D.6). Each is a closed statement that rational data exist
which pass these tests at the printed constants. The deposit's programs check explicit data on the
stated grids, patterns and gaps; Lean assumes that such data exist, and a theorem that uses a check
takes it as a hypothesis, by name. The certificates proved in Lean (the row `m ≤ 8`, item (a) for
`Σ ≥ 3/10`, Lemma 5.6) are not here.
-/

namespace D4Packing.Bridge

end D4Packing.Bridge
