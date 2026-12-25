# Jaswal D4 slices: the pair side (BB7-T2f G4c)

Scripts for the pair rows of the 13 slice certificates `certificates/pairs/26-24/slice_*.json` of the
jaswal-sp4-data deposit. Run them with `python3 -I` and the deposit unpacked at `DEP`
(needs `python-flint`, which the deposit's checker imports).

* `gen_slice_pairs.py DEP SLICE.json OUT.lean NS DATA_MODULE [--plant drop-mean|double-price|drop-kappa|drop-clip]`
  writes the pair side of one slice as a Lean module: the shares `shareP`, `tabP` (with `lam` = the
  certificate's `mean[2]`), the mark moments `moms`, `fdm : FormDataM (Fin 2)`, `upP`, and
  `moms_nonneg`. Before writing it re-derives, in exact rationals and from the certificate alone,
  every pair row's linear terms (residual 0 per pair type), the one-point conditions `hS1` per class and
  `hc`. It prints `SELF-CHECK OK` or exits 1. Each `--plant` corrupts one ingredient and must exit 1.
* `gen_pair_json.py DEP SLICE.json OUTDIR PREFIX` writes one JSON row per pair type in the input
  format of `scripts/jaswal_ladder/uv/uv_charts.py` (plain box).
* `exp_pairbox.py SLICE.json box`, `exp_pairbox2.py SLICE.json`, `exp_pairbox3.py SLICE.json` (with `JASWAL_DEP=DEP`) run the deposit's own sign checker
  (`products_signs`, step (c)) on the pair rows with simpler mark domains, to find the shape each
  slice needs: `exp_pairbox` the plain box, `exp_pairbox2` the floors as box faces, `exp_pairbox3`
  the floors as box faces plus the bend cut line (no sum cut).

Result of the domain runs (deposit checker, exact):

| slices | domain that passes for all three pair types |
|---|---|
| 2.115246-2.25, 2.25-2.275 | plain box |
| 2.275-2.30 | box shifted to the floor `u >= l` |
| 2.30-2.31 ... 2.440-2.445 (10 slices) | shifted box plus the one bend cut `w_rs a + w_sr b <= T` (two pieces) |

No slice needs the sum cut.
