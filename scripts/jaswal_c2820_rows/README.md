# c2820 rows: wiring the 28-20 root(b) cut cells into 12 triple rows

For the cut tables and cells of atlas-lean `claude/project-thread-837y4h` (#1138, on the bridge #1097).

- `gen_rows_2820.py DATA TYPE OUT.lean [--check-only]`: writes `RootB/Cells/<DATA>/Rows<TYPE>.lean`, the row's
  `Charts.TripleBound` via `FExRootB.tripleBound_rowTB_cut`, its `H` from the cells' theorems `cell`, in cut-table order.
  Tested 12-27: an m8 Rows000 with one real cell (T000_0hh_jn_c0, sources sha-checked against the ledger) and the rest
  stubbed builds; the cell's axioms are the standard three and the stubbed row shows sorryAx.
- `restore_2820.py LEDGER_DIR BATCH_DIR [--build] [--shard K/N] [--only FILE] [--type T] [--out DIR] [--pack DIR]`:
  sha-checked sources from the batch tars; `--build` rebuilds a cell from them (the cells' outputs were not kept:
  321 Lean-hours by the ledger's build lines); `--pack` writes each OK cell's outputs, `--out` restores them.
  Tested: built cell OK, unbuilt STALE, planted wrong sha256 SHA, delete + `--out` round trip OK.
- `assemble_c2820.sh`: census (ledger set == the 988 table cells), restore, rows, axiom audit of the 12 rows, red
  sorry plant. Last line PASS or FAIL <step>.
- Rebuild across helpers (12-27): `plan_2820.py LEDGER 12 plan12 --skip pc_cells_2820.txt` split the 949 cloud cells into
  12 shares of about 26 h each by recorded time (`plan12/plan.txt`); the 2 cells in `pc_cells_2820.txt` (Qhelev over
  an hour) go to the PC. A helper runs `run_share_2820.sh` (ATL, JSD on its own branch, SHARE=plan12/share_k.txt):
  fetches its batch tars by blob id, rebuilds, and pushes each cell's outputs to its branch's c2820/out/. Tested on 2 cells
  against a local remote: SHARE DONE, both tars pushed.

## Gathering the outputs for assembly

`gather_2820.py LEDGER_DIR JSD OUT BRANCH... [--keep FILE] [--dry]` collects every rebuilt cell's
`c2820/out/<file>/<type>/<cid>.tgz` from the listed jaswal-sp4-data branches into `OUT` (then
`OUT=... bash assemble_c2820.sh`). The PC's split packs (`.tgz.partNN` + `SHA256SUMS(.parts)`) are joined and
checked part by part and whole. The gathered key set must equal the ledger's 951; `--keep` names the cells already
in the checkout (the PC's 37), which must be outside the ledger. Last line `GATHER PASS` / `GATHER FAIL`.
Planted tests (local origin): good PASS (joined file byte-identical); a changed part, a missing part, a non-tar
file, a cell outside the ledger, a missing ledger cell and a keep cell inside the ledger all FAIL; a cell on two
branches is reported DUP and taken from the first. Real check: the PC's m8 pack (pc-results-c2820pc2 514a4cd0fb)
joins to its SHA256SUMS value and lists 1365 members.

## Inputs kept in git

`ledger/*.jsonl` (951 records, `ledger/SHA256SUMS`) and `batches/MOVED.txt` are byte copies of the project-folder
originals under `board-1215-sidework/BB7-rootb/c2820/`, made 2026-12-27 when the project folder began refusing
writes. Run the kit with `R2820_ROOT=<this kit dir>` to use them (the driver reads `$R/ledger` and `$R/batches/MOVED.txt`).
