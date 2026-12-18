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

public import MathlibExt.Geometry.JaswalSlices.PoleDecoded
public import MathlibExt.Geometry.JaswalSlices.Cert.LoEps1
public import MathlibExt.Geometry.JaswalSlices.Cert.HiEps1
public import MathlibExt.Geometry.JaswalSlices.Cert.TopEps1

/-!
# Jaswal's slice certificates `pole.lo`, `pole.hi`, `pole.top` with `vb`

`pole_lo_vb`, `pole_hi_vb`, `pole_top_vb` prove Jaswal's `SliceFileCoeff fileProg fileCert φ V`,
all fields including the residual bound `vb`, for the texts `ProgText.fileText` and
`{Lo,Hi,Top}.fileText`, from three hypotheses each: the residual bounds `ε̄₂, ε̄₃, ε̄₄` are at
most the exact values that Jaswal's checker computes (`epsNB`). The bound `ε̄₁` is checked by the
kernel (`l1_r1P_eq`). Checking `ε̄₂, ε̄₃, ε̄₄` in the kernel takes hours to days per file
(Jaswal's `ruleA2_2G`, `ruleA2_3G`, `ruleA2_4G` on certificate numbers), so they stay
hypotheses (decision of 2026-12-18).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files D4Packing.SlicePolynomials

/-- `pole.lo` (φ = 17 / 5, V = 2) of Jaswal's `CertificateChecks`, all fields, from
`ε̄₂, ε̄₃, ε̄₄` at most the values of Jaswal's checker. -/
theorem pole_lo_vb (h2 : eps2 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps4B) :
    SliceFileCoeff ProgText.fileText Lo.fileText (17 / 5) (2) :=
  ⟨_, _, ProgText.decodeProg_fileText, Lo.decodeCert_fileText, Lo.cert_phi, Lo.cert_vcert,
    ⟨Lo.cert_cells, Lo.cert_pairPD, Lo.cert_multPD _ ProgText.multShape_toProg, prog_w1,
      prog_w3, prog_w4, Lo.cert_kerPD, Lo.cert_trivPD, Lo.cert_lam, Lo.vb_of h2 h3 h4⟩⟩

/-- `pole.hi` (φ = 89 / 10, V = 25 / 2) of Jaswal's `CertificateChecks`, all fields, from
`ε̄₂, ε̄₃, ε̄₄` at most the values of Jaswal's checker. -/
theorem pole_hi_vb (h2 : eps2 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps4B) :
    SliceFileCoeff ProgText.fileText Hi.fileText (89 / 10) (25 / 2) :=
  ⟨_, _, ProgText.decodeProg_fileText, Hi.decodeCert_fileText, Hi.cert_phi, Hi.cert_vcert,
    ⟨Hi.cert_cells, Hi.cert_pairPD, Hi.cert_multPD _ ProgText.multShape_toProg, prog_w1,
      prog_w3, prog_w4, Hi.cert_kerPD, Hi.cert_trivPD, Hi.cert_lam, Hi.vb_of h2 h3 h4⟩⟩

/-- `pole.top` (φ = 154 / 5, V = 150) of Jaswal's `CertificateChecks`, all fields, from
`ε̄₂, ε̄₃, ε̄₄` at most the values of Jaswal's checker. -/
theorem pole_top_vb (h2 : eps2 ProgText.progRaw.toProg Top.cert ≤ Top.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Top.cert ≤ Top.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Top.cert ≤ Top.eps4B) :
    SliceFileCoeff ProgText.fileText Top.fileText (154 / 5) (150) :=
  ⟨_, _, ProgText.decodeProg_fileText, Top.decodeCert_fileText, Top.cert_phi, Top.cert_vcert,
    ⟨Top.cert_cells, Top.cert_pairPD, Top.cert_multPD _ ProgText.multShape_toProg, prog_w1,
      prog_w3, prog_w4, Top.cert_kerPD, Top.cert_trivPD, Top.cert_lam, Top.vb_of h2 h3 h4⟩⟩

end MathlibExt.Geometry.JaswalSlices
