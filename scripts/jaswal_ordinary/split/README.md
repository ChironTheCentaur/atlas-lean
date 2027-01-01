# Split charts (ordinary case)

For a chart whose single `lake env lean -o` is too big (memory) or runs out of heartbeats. First case, 12-26:
29-24 T000_c35 and T000_c36 were killed at the PC's 28 GB cap, and T000_c62 hit `maxHeartbeats 200000` in `hp`/`hqB`
(the count is per declaration, over all 7 pieces).

* `split_chart_ord.py CHART.lean` rewrites the chart in place into `<C>_D` (defs), `<C>_P<j>` (piece j's `hp_j`,
  `hqB_j`), `<C>_K_<n>` (one heavy kernel check each: hFEx helev hx hy hGOK hG hbG hchk) and the assembly `<C>`
  (same module, same theorem; the dispatch modules are unchanged). Declarations move verbatim, `private` is dropped,
  every module sets `maxHeartbeats 0`. Refuses a chart already split.
* `build_split.py CHART.lean OUTDIR` builds the modules one at a time, restart-proof (per-module source and olean
  sha in `OUTDIR/<C>.mods.json`; an importer is rebuilt when a module it imports was), and writes the driver's
  `<C>.tgz`, `<C>.done` (with `"mods"`: every module's source and olean sha) and `<C>.lean` (the assembly, so
  ord_driver.py sees the chart as done).
* `close/collect.py` accepts split charts: the `.done` module set must equal the split on the checkout, and every
  module's source and olean are checked. Planted controls: `close/test_collect_split.sh` (6 plants).

Checks run on 12-26 (cloud, engine B), on 28-27 T001_c17 (6 pieces) split as a test and restored afterwards:
all 16 modules built (4–12 s each); 28-27 gave TRIPLES_OK with the split chart, and its axioms were exactly
[propext, Classical.choice, Quot.sound]; a wrong constant in `hp_0` made `_P0` fail; dropping the `_K_hchk` import
made the assembly fail; the rerun kept every module. Peak memory of the 29-24 T000_c35 modules on the cloud's
15 GB: `_D` 3.9 GB, `_P0` 8.0 GB, `_P1` 10.5 GB, `_P2` over 13 GB (killed here). They need the PC's tier B.
