# captureB remainder: kernel data for `CapBOrbitYDataCheck`

`gen_rem.py` writes the Lean modules under `Capture/Rem/` (gitignored, 386 files, ~92 MB; their sha256 in
`MANIFEST.sha256`). They prove, for each class B row, `CheckBOrbitY T0 T1 rowX.OD (rhoOf D rpX) L`
(`RowD.checkB_row` in `Capture/OrbitRem.lean`), and `All.lean` proves `capBOrbitYDataCheck : CapBOrbitYDataCheck`.

Inputs: `in_B1/B2/B3.json` (the small certificate terms of the cert npz and the multipliers of r7c `solve.py`,
written by `gen_rem.py ROW --export`) and `Capture/S0/s0_pieces.json` (the S0 orbit values, written by
`scripts/captureb_s0/gen_s0.py`). Output of the generator per row (also in `summary_<row>.json`):

| row | T0 | T1 | L1(ρ) | ν + L1(1+T1+T1²) | stream members | segments | Gram chunks |
|---|---|---|---|---|---|---|---|
| B1 | 49/100 | 1521/2500 | 8.656711e-06 | −9.982872e-03 | 480,764 | 35 | 26 |
| B2 | 1521/2500 | 289/400 | 2.864084e-05 | −9.935715e-03 | 481,536 | 35 | 26 |
| B3 | 289/400 | 3/4 | 9.437037e-05 | −9.781769e-03 | 480,284 | 35 | 26 |

These match the r7c native result to all printed digits. The script checks the identity exactly on all
3,971 live orbits before it writes anything; the kernel re-checks everything.

Run order (after the S0 job, `scripts/captureb_s0/drive.py run`):

```
python3 scripts/captureb_rem/drive.py gen      # regenerate, compare with MANIFEST.sha256
python3 scripts/captureb_rem/drive.py run      # resumable; ledger Capture/Rem/.ledger.jsonl
python3 scripts/captureb_rem/drive.py status
```

Bench (cloud, 4 cores, 15 GB): Row 4 min; Tree ~30–70 s; G2Tree ~150 s; Seg ~70 s at ≤10.6 GB peak;
G2Seg ~55 s at 9.7 GB peak. ESTIMATE ~2.8 h per row serial, ~8.5 h for B1–B3. Planted controls: a flipped
route sign in `SegB1_020` (`--plant-seg 20`) makes `decide` report the segment false.

Design notes (why it is cut this way): walking the member stream costs ~64 KB of kernel memory per member, so a
segment never skips members: it is a run of whole groups (`segOK` on `(Lg.drop gi).take gn`), and the big
Gram/product groups are split by the outer terms of their form (`gGs`, `zGs`). The Gram normal form is
accumulated in chunks of linear forms (`g2seg`, `G2OK`), because one pass over its ~730k raw squares runs out of
memory.
