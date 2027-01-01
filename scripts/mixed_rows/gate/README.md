# One-command gate for the mixedA/mixedB fields (#1709)

Run it from the repository root of a checkout of #1709 that has its full history, so that `pin.py` can read #1012 `e01ffe0a3d`
and #857 `7281f1026b` (in a shallow clone, run `git fetch --unshallow` or fetch those two commits first). Run it **after**
`scripts/mixed_rows/stage_mixed_rows.sh` and after every row module is built, one module per `lake build` call:

    bash scripts/mixed_rows/gate/gate_mixed_all.sh <OUTDIR>

It writes `<OUTDIR>/VERDICT.txt`, its logs and `OLEANS.sha256`. It exits 0 only on `GATE RESULT: PASS`. If any row module is still
unbuilt (`lake build --no-build` fails), it refuses to start the build itself, so it can't launch several heavy modules at once.
Checks: staged bytes vs `ROWS.SHA256SUMS`; the statement pin (`pin.py`); both test twins build, with their statement
`example`s and `#print axioms` `#guard_msgs` pins (std axioms only) and no warnings; 6 plants (sorry in each assembly,
wrong statement in each twin, a row swap in each assembly) must each give a Lean error in the planted file or its twin;
a comment-only control must stay green; the files are restored byte-identical and rebuilt; the stub (`../stub/`) is
regenerated, compared and compiled, with 2 stub row-swap plants; and an olean sha256 record is written.

`SELFTEST_2026-12-31.txt` holds `GATE_SELFTEST=1`, run in a container where the rows were not all built. As designed, the
`--no-build` precheck is red, a plant in the edited file is RED-OK, the same plant scored against the wrong file is
NOT-CAUGHT (so the detector discriminates), and the stub section passes. That makes the self-test's overall FAIL the
expected result. The full gate has not yet run on a complete row build.
