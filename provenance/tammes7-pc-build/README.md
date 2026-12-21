# Tammes N=7: full PC build record (2026-12-20)

Record of the complete build of `MathlibExt.Geometry.BachocVallentin.tammes7` from the
Tammes N=7 certificate modules at commit `c4c90d92e7` (branch `claude/project-thread-bejwvr`).
Source files are unchanged from that commit; this directory only adds the build record.

- Toolchain: `leanprover/lean4:v4.36.0` (see `lean-toolchain`), built with `lake build` on
  Sky's PC (WSL). 11 of the certificate modules (Blk1, Blk2, Tri, TwoR, TwoP0-2, TwoF,
  Psd15-17) were built on the spot VM `atlas-check-1209` from the same sources and installed
  here only after `lake build --no-build` accepted them; the rest were built on the PC.
- Finished 2026-12-20 22:17 UTC: `status.log` ends with `ALLDONE`.
- Axiom check (`ax7.lean.txt` is the `ax7.lean` that was run, `ax7.out` its output):

  ```
  'MathlibExt.Geometry.BachocVallentin.tammes7' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

  `axcheck7.sh` gave the verdict STANDARD_ONLY.
- `SHA256SUMS`: hashes of the toolchain file, the lake manifest, every Tammes7 source file and
  every Tammes7 `.olean` that the axiom check loaded.
- `run7.sh`: the driver that ran the build.

To reproduce: check out `c4c90d92e7`, `lake exe cache get`, then
`lake build MathlibExt.Geometry.Spherical.TammesSmall` and run `lake env lean ax7.lean`.
