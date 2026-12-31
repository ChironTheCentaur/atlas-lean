# mixedA / mixedB row modules (BB7-T1b-R5/R6)

`Reduction/` holds the 495 generated Lean modules behind Jaswal's two mixed reduction fields:
- `MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Mixed.mixedACheck : MixedACheck`
  (rows `MixedA25`, `MixedA26`, `MixedA27`, assembled in `MixedA.lean`);
- `...Reduction.Mixed.mixedBCheck : MixedBCheck` (rows `MixedB28` to `MixedB32`, assembled in `MixedB.lean`).

`Test/` holds their two test twins, which pin the statements and the standard axioms.
The generic modules they use (`MixedTerms`, `MixedTriple`, `MixedRow`, `MixedRowB`) stay in `MathlibExt`.

The row modules are committed here, outside every Lake library, so the default and CI builds never compile
them. The same layout is used for `scripts/capture_a/` and `scripts/rounding_search/C26/`.
They are about 200 MB of generated literals. A full kernel run is about one day of serial builds.
Each module peaks at up to 13 GB, so build with one heavy Lean process at a time.

To build:

```
scripts/mixed_rows/stage_mixed_rows.sh   # sha256-checks, then copies into the gitignored Lake paths
lake build MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction.MixedA
lake build MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction.MixedB
```

`ROWS.SHA256SUMS` binds the bytes. Its 492 row and assembly modules match the per-module build records of
the two scripted gates exactly: mixedA GATE PASS (hash da2ab3741b51484c) and mixedB GATE PASS (hash
8f645d90d5fdcef5). The 3 `MixedA2x/Data.lean` files and the 2 test twins were also built and checked in
those gates.
The staging script refuses to run on a changed byte, an extra file or a missing file. All three failures
were planted and caught.

## Rename for the Jaswal bridge (#1012)

The port of Jaswal's package tracks its own `Reduction/Mixed.lean` (Proposition 3.7) and test twin, so the
mixedA assembly and its test twin were renamed to `Reduction/MixedA.lean` and `Test/MixedA.lean`. The
declaration names (`D4Packing.Reduction.Mixed.mixedACheck`, `...mixedBCheck`) and every statement are
unchanged. `Reduction/MixedA.lean` has the same bytes as the old `Reduction/Mixed.lean`; `Test/MixedA.lean`
differs only in its import line. `MixedRow.lean` and `MixedRowB.lean` are #857's bytes and cite `g_eq` and
`Gc_nonneg` from `NearTerms`: the base merges 44d1fcab63, which puts `NearTerms`/`MixedTerms` back to their
unprimed names (identical duplicates of the port's `Mixed.g_eq`/`Radial.Gc_nonneg`, which Lean accepts; see
JASWAL-FINISH/landing/CLASH_TEST.md). Every row module still rebuilds against this base, and the old gate
records (da2ab3741b51484c, 8f645d90d5fdcef5) pin the pre-rename bytes.
