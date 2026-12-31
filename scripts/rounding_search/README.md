# Rounding-search cover certificates (Jaswal Lemma D.6, BB5c)

Generators for the kernel-checked cover checks `C18CoverCheck` and `C26CoverCheck` of
`MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch` (`FastCount`, `FastLevel`,
`FastData`).

* `gen_r3.py`: per level, the Nat-word certificates (level blocks, parents, Lagrangian discards)
  from the deposit's `level_kk.npz`. Every certificate is checked by an exact integer mirror of the
  Lean test before it is written.
* `mkmods_r3.py`: the Lean modules (`Lev`, `Step`, `Lag`, `Cover`) from those files.
* `runmods_r3.py`: builds the modules with N parallel `lake build` calls, logs
  `name rc seconds peak_used_GB`, stops at the first failure.
* `make_cover.sh TAG CERTDIR [WORKERS]`: all three, plus a comparison with `TAG.SHA256SUMS`.
* `DEPOSIT_C26.SHA256SUMS`: the c26 input files and the release zip they come from
  (`ChironTheCentaur/jaswal-sp4-data` release `v1`, `Downloads.zip` →
  `sphere-packing-dimension-4-data.zip` → `certificates/stability/c26`).

Measured: c18 is 99 modules (7.4 MB source, about 0.4 GB build output), about 7 CPU-hours, peak
about 5 GB per worker. c26 is 692 modules (106 MB source); expect about 80 CPU-hours and about 6 GB
of build output. The c18 modules live in the library, at
`MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch/C18` (moved there from
`MathlibExtTest` so that the Jaswal bridge in `WantedExt` can use `C18.cover`); `make_cover.sh c18`
writes them there. The c26 modules are committed under `scripts/rounding_search/C26/`, outside every Lake library,
so the default and CI builds never compile them (Sky, 12-18). `stage_c26.sh` copies them to their
module path under `MathlibExtTest` (checking both copies against `C26.SHA256SUMS`) for a kernel
run; `make_cover.sh c26` regenerates the same bytes from the deposit.

## c26 gate (`gate_c26.py`, BB5c-R4)

`gate_c26.py` checks `cover : C26CoverCheck` the way the c18 gate checked `C18.cover`: tokens,
sorry plants on every production theorem, kernel plants on the c26 data (level-5 `Step05_0` and
`Lag05_0`, and the final `Cover`), data binding to `DEPOSIT_C26.SHA256SUMS` and `C26.SHA256SUMS`
through a fresh regeneration, and a statement pin (`STATEMENTS_C26.pinned`). The kernel run is
about 80 CPU-hours, so it runs in two parts on the same bytes:

```
# anywhere (no c26 build needed): tokens, sorry plants, level-5 plants, data binding, pin
STEPS=24567 C26DIR=.../certificates/stability/c26 python3 -I scripts/rounding_search/gate_c26.py
# on the machine that built the c26 modules: Cover build replay, guards + cover axioms and type,
# Cover kernel plant
STEPS=138 C26DIR=.../certificates/stability/c26 python3 -I scripts/rounding_search/gate_c26.py
```

Both parts print the sha256 of every production file and twin and of the concatenated c26
modules; the result is a PASS only when both parts PASS with the same sha256 lines.

## c26 in the library (cover26 field of the Jaswal bridge)

`WantedExt` may not import `MathlibExtTest` (`scripts/check_axioms.lean`, `mayImport`), so the bridge can use
`C26.cover` only from a copy inside `MathlibExt`, the way C18 lives there. `stage_c26_lib.sh` writes that copy
(gitignored) from the committed `C26/` modules, changing only the module prefix
`MathlibExtTest.…RoundingSearch.C26` to `MathlibExt.…RoundingSearch.C26`, and checks it against
`C26_LIB.SHA256SUMS`. The renamed modules are new modules, so nothing built under the old names is reused: a full
kernel run of all 692 modules. `run_c26_vm.sh` (restartable) stages, builds them with `c26_drive.py` (one
`lake build` per module, in import order, memory-gated, ledger of finished modules, 30-minute bucket copies) and
then runs the gate on the library copy: `C26_LIB=1 STEPS=138 python3 -I scripts/rounding_search/gate_c26.py`.
`C26_COSTS.tsv` holds the PC's wall seconds per module from the 12-18 run under the old names (scheduling only).
