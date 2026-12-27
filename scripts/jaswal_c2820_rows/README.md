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
