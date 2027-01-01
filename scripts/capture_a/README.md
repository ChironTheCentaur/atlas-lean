# captureA per-row modules (BB5a-R5/R6)

`RowsA/` holds the 460 generated Lean modules behind
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.CaptureA.capADataCheck_fast : CapADataCheck`.
For each of the 51 captureA rows there are 9 modules: `rNN`, Enc, Mat, Tiles, DD0, DD1, Psd0, Psd1 and Check.
There is also one assembly module, `CaptureA.lean`.

They are committed here, outside every Lake library, so the default and CI builds never compile them.
The same layout is used for `scripts/rounding_search/C26/`.
A full kernel run takes several CPU-hours: the R6 Psd and Check modules alone took about 2.9 h of wall time, and the R5 modules add more on top. Each module peaks at about 8 GB.

To build:

```
scripts/capture_a/stage_rows_a.sh        # sha256-checks, then copies into the gitignored Lake path
lake build MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.CaptureA
```

`ROWS_A.SHA256SUMS` contains exactly the gate manifests of R5 (306 files) and R6 (154 files).
Those runs kernel-checked these bytes: R6 gate VERDICT PASS at 9c1c45c0b5.
The staging script refuses to run on any byte change and on any extra or missing file.
Both of those failures were planted and caught.
