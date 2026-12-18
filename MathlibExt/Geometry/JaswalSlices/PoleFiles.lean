/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statements below restate `SliceCoeffCheck` and `SliceFileCoeff` of M. Jaswal,
"The sphere packing problem in dimension 4" (2026), certificate and Lean packages,
doi:10.5281/zenodo.25255650, copyright (c) 2026 Manvir Jaswal, released under the Apache
License 2.0.
-/

module

public import MathlibExt.Geometry.JaswalSlices.PoleVb
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Files

/-!
# The three slice fields of Jaswal's `PoleChecks`, on his file names

Jaswal's `PoleChecks` states its fields `lo`, `hi`, `top` about `fileProg`, `fileCertLo`,
`fileCertHi`, `fileCertTop` of `Capture.Files`, which are our texts `ProgText.fileText` and
`{Lo,Hi,Top}.fileText` (deposit bytes by sha256, checked outside Lean). `pole_files_lo`, ...,
`pole_files_top` give those fields from `pole_lo_vb`, ..., with the same hypotheses on
`ε̄₂, ε̄₃, ε̄₄`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files D4Packing.SlicePolynomials

/-- The field `lo` of Jaswal's `PoleChecks`, from `ε̄₂, ε̄₃, ε̄₄` at most the checker's values. -/
theorem pole_files_lo (h2 : eps2 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps4B) :
    SliceFileCoeff fileProg fileCertLo (17 / 5) (2) :=
  pole_lo_vb h2 h3 h4

/-- The field `hi` of Jaswal's `PoleChecks`, from `ε̄₂, ε̄₃, ε̄₄` at most the checker's values. -/
theorem pole_files_hi (h2 : eps2 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps4B) :
    SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2) :=
  pole_hi_vb h2 h3 h4

/-- The field `top` of Jaswal's `PoleChecks`, from `ε̄₂, ε̄₃, ε̄₄` at most the checker's values. -/
theorem pole_files_top (h2 : eps2 ProgText.progRaw.toProg Top.cert ≤ Top.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Top.cert ≤ Top.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Top.cert ≤ Top.eps4B) :
    SliceFileCoeff fileProg fileCertTop (154 / 5) (150) :=
  pole_top_vb h2 h3 h4

end MathlibExt.Geometry.JaswalSlices
