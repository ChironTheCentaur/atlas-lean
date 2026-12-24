# FastFEx at pole classes (`ū = 0`) — thread "Extend Jaswal chart engine to pole slices", 2026-12-24

Branch `claude/project-thread-sykf6d` = #1072 (`claude/project-thread-sgoqlv`, FExCut on #902)
+ merge of `claude/project-thread-1kowlf` (T2d data, #890/#889) + merge of `claude/project-thread-00yfzc`
(#1025, `scripts/jaswal_t2b` generators).

## What changed in Lean

* `T2a/FExBridge.lean`
  * `FastTab.matches` checks `0 ≤ ū r` instead of `0 < ū r`, so a file with a pole class gets a FastTab.
  * `chartFExOK` gets one more conjunct `pOK`: every vertex whose class has `ū = 0` is fixed at `0`
    (`F a = some false`). At such a vertex the true weight is `om 0 = 1 − 0/0 = 1`, which only the
    `some false` branch of the pieces reproduces (the `some true` branch drops the `α = 0` term, the
    `none` branch uses `1 − z`). The proofs (`ev_chartFEx`, `ev_piecesUX`) take `ū ≠ 0` from `pOK` in
    the `none` / `some true` branches only. Nothing else in the statements changed.
  * FExCut (`cellOK_of_cutPieces`) calls `chartFExOK … F ∅`, so a cut cell at a pole vertex needs
    `F a = some false` too, and then `cutOK` demands the cell's mark there is the zero polynomial.
* `T2a/PoleCharts.lean` (new): `chartOK_pole`, `chartOK_all_of_pole`, `tripleCharts_of_pole a ha H`:
  at a vertex `a` with `h a = 0`, `TripleCharts` follows from the charts with `F a = some false` only
  (chart `(F, J)` ⊆ chart `(F[a := some false], J')` for any `J' ⊆ J` of the right size).
  Composes with `chartOK_swap01/12` of TripleSym.

## Usage (box charts)

1. FastTab: `gen_tab_fex.py` unchanged (c25i example `T2d/Triples/B2_06F/Tab.lean`, command below).
2. Charts: `gen_chart_fex.py` unchanged; give every pole vertex `0` in `--F` (e.g. type 001 of a file
   whose class 1 is the pole: `--F n,0,0 --J 0`). A pole vertex with `n` or `1` is refused at `hFEx`.
3. Dispatch: for a triple type with a pole vertex `a`, prove `TripleCharts` with
   `tripleCharts_of_pole a (by norm_num [...]) (fun F J hFa hJ => ...)` and enumerate only `F a = some false`
   (plus the symmetry of the two other vertices when they share a class). Type 001 with pole vertex 2:
   19 charts, 11 up to the (0 ↔ 1) swap, instead of 36 canonical.

c25i Tab command (from the repo root):
```
SYS_HH="D4Packing.CasePairs.T2d.FB2_06.hh r" python3 scripts/jaswal_t2b/gen_tab_fex.py $PWD \
  <certs>/pairs/25-24/ball_2.06.json $R.T2d.Data.T2dB2_06 D4Packing.CasePairs.Ordinary.T2dB2_06 \
  $D/T2d/Triples/B2_06F/Tab.lean D4Packing.CasePairs.T2d.Triples.B2_06F.Tab $R.T2d.Files.FB2_06 \
  D4Packing.CasePairs.T2d.FB2_06.S "D4Packing.CasePairs.T2d.FB2_06.hn r"
```
Chart: `gen_b206.sh t001 n,0,0 0 c01`, then `lake build $R.T2d.Triples.B2_06F.T001_c01`.

## Measurements (cloud container, 4 cores / 15 GB, one Lean at a time; `meas.sh` = wall + peak RSS of lean/lake)

See the PR body / thread reply for the table; logs in `/mnt/project-files/board-1215-sidework/BB7-T2d/pole-fex/`.

## Gate

`gate.sh`: builds, exact axioms on 7 targets with a `sorry` control, kernel guards
(`PoleGuards.lean`: pole at ū and free refused, pole at 0 and non-pole accepted), and the planted chart
(c01 with the pole mark moved to ū) red at `hFEx`.
