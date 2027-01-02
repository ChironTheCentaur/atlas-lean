# BB3-R6b: the 214 remaining leaves of the Jaswal scalar test, as restart-proof pieces

Goal: `vPos_scalar : VPos` (module `WeightedFlags.ScalarTree.ScalarTreeAll`) from R6a's `vPos_of_tree0` and one
`LeafSound` per leaf of `tree0`. R5c proved leaf `RRRRRRLRRRLRLRLL` (`RootLeaf0`); this does the other 214.

## Pieces (265)

| kind | count | what one piece builds | measured (cloud, 4 cores, 15 GiB) |
|---|---|---|---|
| checkpoint `N_<path>` | 50 | packed tensor at an internal node of depth 4, 8 or 12 + kernel check of the <= 4 halvings from its parent checkpoint (or the root) | 28-46 s, peak 4.8 GiB (7.6 GiB for the 4 read from the root) |
| leaf `L<idx>` | 214 | `L<idx>P`: leaf literal (40 blocks) + `leafP path p = lit` (<= 4 halvings + r cut from its deepest checkpoint); `L<idx>`: 40 `leafPass` kernel checks + `leafSound<idx>` | 404-590 s, peak 3.6-6.4 GiB (3 leaves) |
| final `ALL` | 1 | `vPos_scalar` from `vPos_of_tree0` + 214 `leafSound<idx>`, `#guard_msgs` axiom guard | see job spec |

No kernel check runs more than 4 halvings (one halving holds ~0.9 GiB), so no piece needs the >16 GiB of a whole leaf path.
Shared checkpoints: the 214 paths go through only 50 distinct depth-4/8/12 nodes.

## Running

```
python3 -I scripts/bb3_scalar_r6b/drive.py --atlas <atlas-lean checkout> --data <BB3-scalar/R5/data> \
    --state <persistent dir> --jobs J
```

* Generates every module (deterministic from the sha256-pinned R5 root lanes, ~25 s; unchanged files are not
  rewritten, so lake keeps their traces). It also checks that the pipeline reproduces the R5c leaf literal
  (`leaf_P.hex`) and the root literal (`root_P.hex`) exactly.
* `<state>/done/<id>.json` marks a finished piece; its key hashes the piece's sources and its dependencies' keys,
  so a changed checkpoint re-opens every leaf below it. A piece starts only when its dependencies are done.
* Restart-proof: rerun the same command. Only the pieces that were running are lost (each under 10 minutes here).
* A piece counts as done only if `lake build` exits 0 AND its log has no `error:` / `sorry` line.
* Tested in the cloud: planted +2^52 on a checkpoint lane (`R6B_PLANT=N_RRRRRRLRRRLR`) -> FAIL at that check, the
  leaf below it SKIPPED; killed mid-leaf and reran -> the three finished pieces were skipped; `--jobs 2` ran two
  leaves at once.

The generated modules (~735 MB of source, ~380 MB of .olean) are gitignored; the certificate is the generator, the
pinned R5 data and the done markers.

Final-assembly shape test (cloud): `gen_tree.py ... --only ALL --final-stub` writes `ScalarTreeAllStub` with `sorry`
in place of the 214 leaf theorems. It elaborates in 5 s (`tree0_leaves_eq` by `decide +kernel`, the 215-entry
`List.Forall` chain), and its axiom `#guard_msgs` goes red on `sorryAx`, as it must. The real `ALL` piece (importing
the 214 leaf modules) has not been run.

## Pinned output (2027-01-02)

`SCALAR_TREE.SHA256SUMS` pins the 479 generated files under `WeightedFlags/ScalarTree/` (gitignored, so this list
is their only record in git). Reproduce and compare from the repo root:

    python3 -I scripts/bb3_scalar_r6b/gen_tree.py <BB3-scalar/R5/data> . /tmp/man.json
    find MathlibExt/Geometry/SpherePackingDimensionFour/WeightedFlags/ScalarTree -type f -name '*.lean' \
      | LC_ALL=C sort | xargs sha256sum | diff - scripts/bb3_scalar_r6b/SCALAR_TREE.SHA256SUMS && echo SAME

The list was regenerated in a clean checkout of #1731 @ 86ec94e23a15 and is byte-identical to the PC's list for
/root/scalarw (sha256 of the list: 3a1bd6a6e1ffb2e836879ea12546d8c4882a38ace468030cf08ce06f48419b1c, 479/479
paths, 0 differ). The set compare was shown to fail on a plant (one altered hash and one fake path were both reported).
