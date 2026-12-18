/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Bridge/Classes18.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`. Definitions that
the proofs of the certificate checks already ported (token for token) are imported from there.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineCertDefs

@[expose] public section

set_option autoImplicit false

/-!
# The 4 patterns of Lemma D.6 at `18/100`

The 4 patterns of Lemma D.6 for line energy at most `18/100`, as listed in the deposit
(`c18_classes.bin`), used in the statement `LemC26`: `class18 c i j` is twice the entry `(i, j)` of
pattern `c`, so the off-diagonal values `−1, 0, 1` stand for `−½, 0, ½`, and the diagonal is `2`.
-/

namespace D4Packing.Bridge

set_option maxRecDepth 100000 in
theorem class18_symm : ∀ c i j, class18 c i j = class18 c j i := by decide

set_option maxRecDepth 100000 in
theorem class18_diag : ∀ c i, class18 c i i = 2 := by decide

end D4Packing.Bridge
