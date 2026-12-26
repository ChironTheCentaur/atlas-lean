# Closing `cases.ordinary` from many machines' chart bundles

Chart oleans arrive from five places: the lxv92q cloud share, shards S1 to S5 (each on its own jaswal-sp4-data
branch) and the PC (`pc-results-ordinary`, hourly part tars). For each file:

1. `python3 -I collect.py <file> <checkout>...` reads every source checkout. It accepts per-file bundles
   `ordinary-oleans-B/<file>.tgz`, which carry an inner sha256 list, and part tars `ordinary-oleans-B/<dir>/part_*.tar`,
   which carry a whole-tar .sha256. Before it installs anything into `.lake/build/lib/lean` it checks:
   - every tarball against its sha;
   - every `.done` for the engine-B digest, and for a `src` equal to the chart module's sha256 on this checkout;
   - every chart tarball's members, which must lie under that chart's own path (no `..`, absolute paths or links);
   - every `.olean` sha256 against the `.done`;
   - the file's chart names as a set against `canonical_charts.tsv`.
   It prints `COLLECT_OK <file> <n>` or `COLLECT_BAD` with the reasons.
2. `bash ../build_triples.sh <file>` gives `TRIPLES_OK <file>`.
3. Once all 23 files are done, `lake build ...Ordinary.Ordinary` on engine B, then `bash ../build_closed.sh`
   gives `CLOSED_OK`.

Planted controls: `bash test_collect.sh <jaswal-sp4-data> 31-24 <expect.tsv>` builds a clean copy, which gives
COLLECT_OK, and six plants, each of which gives its own COLLECT_BAD: a marker from another engine, a marker for
another source, an olean other than the recorded one, a tampered chart tarball, a member outside the chart path,
and a missing chart. Run on 12-25 18:46Z, it printed `COLLECT_PLANTS_OK`. A part tar with one flipped byte gave
`part sha mismatch` (checked by hand on PC part_1225T1837Z_1.tar).
