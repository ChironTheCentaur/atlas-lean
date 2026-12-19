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
of build output. The c26 modules are not committed (CI would build them); generate them with
`make_cover.sh`.

The c18 modules live in the library, at
`MathlibExt/Geometry/SpherePackingDimensionFour/RoundingSearch/C18` (moved there from
`MathlibExtTest` so that the Jaswal bridge in `WantedExt` can use `C18.cover`); `make_cover.sh c18`
writes them there. The c26 modules go to the `MathlibExtTest` path.
