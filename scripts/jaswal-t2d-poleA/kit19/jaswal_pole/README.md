# FastFEx at pole classes (`ū = 0`), add-on to engine B — thread "Extend Jaswal chart engine to pole slices"

Since 12-25 this is an ADD-ON to frozen engine B (atlas-lean claude/project-thread-rzygeo @ 89aa7a1a11,
JASWAL-FINISH/engine/ENGINE_B.json): no engine-B file changes, `check_engine.py` prints ENGINE_B_OK.
(The 12-24 version edited FExBridge in place; that is superseded.)

## Modules (new, new names)
* `T2a/W19/FExPole.lean` (generated from B's text by `mk_pole.py`, run inside `.../Cases/Pairs/T2a`):
  `FastTab.matchesP` (`0 ≤ ū` instead of `0 < ū`), `chartFExOKP` (= B's `chartFExOK` && every vertex of a
  `ū = 0` class is fixed at 0, `F a = some false`), and `ev_chartFExP`, `ev_piecesUXP`, `chartOK_of_FExP`,
  `ev_chartFExPiecesP`, `chartOK_of_FEx_piecesP`, `ev_sum_cutPiecesP`, `cellOK_of_cutPiecesP`,
  `cellOK_of_cutPieces_groupsP`: B's proofs with `ū ≠ 0` taken from the pole conjunct. Pieces
  (`chartFExPieces`, `piecesUX`, `cutPieces`) and all certificate checks are B's own definitions.
  Why `some false` only: at a pole vertex `om 0 = 1 − 0/0 = 1`; `some true` drops the α = 0 term, `none` uses `1 − z`.
* `T2a/PoleCharts.lean`: `tripleCharts_of_pole a ha H` (TripleCharts from the charts with `F a = some false`).

## Usage
Generate with the usual `gen_tab_fex.py` / `gen_chart_fex.py` (pole vertices `0` in `--F`), then
`python3 scripts/jaswal_pole/to_pole.py <Tab.lean> <chart.lean>...` (renames only: FExBridge import -> FExPole,
`.matches` -> `.matchesP`, `chartFExOK` -> `chartFExOKP`, `chartOK_of_FEx(_pieces)` / `cellOK_of_cutPieces(_groups)` -> `…P`).
Numbers and certificates are untouched, so a chart generated for #1139 needs only this rewrite + a rebuild.

## Gate
`gate.sh`: engine B unchanged (check_engine.py), builds, exact axioms on 9 targets with a `sorry` control, kernel
guards (`PoleGuards.lean`), and the c25i chart with its pole mark moved to ū red at `hFEx`.
