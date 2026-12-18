/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.PoleFiles

/-!
# Statement pins of the BB4-R6 results (`vb`)

Each `example` restates a result and is closed by the theorem itself, so a change of statement
fails to compile here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Geometry.JaswalSlices.Pins6

open MathlibExt.Geometry.JaswalSlices MathlibExt.Geometry.JaswalSlices.Kron
open D4Packing.Capture.Files D4Packing.SlicePolynomials

example (p : Prog) (c : Cert) (h : FamConst p 1) : l1 (r1P p c) = |r1Q p c| := l1_r1P p c h
example : FamConst ProgText.progRaw.toProg 1 := ProgText.famConst1

example : l1 (r1P ProgText.progRaw.toProg Lo.cert) = Lo.eps1 := Lo.l1_r1P_eq
example : l1 (r1P ProgText.progRaw.toProg Hi.cert) = Hi.eps1 := Hi.l1_r1P_eq
example : l1 (r1P ProgText.progRaw.toProg Top.cert) = Top.eps1 := Top.l1_r1P_eq

example (h2 : eps2 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps4B) :
    SliceFileCoeff ProgText.fileText Lo.fileText (17 / 5) 2 := pole_lo_vb h2 h3 h4
example (h2 : eps2 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Hi.cert ≤ Hi.eps4B) :
    SliceFileCoeff ProgText.fileText Hi.fileText (89 / 10) (25 / 2) := pole_hi_vb h2 h3 h4
example (h2 : eps2 ProgText.progRaw.toProg Top.cert ≤ Top.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Top.cert ≤ Top.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Top.cert ≤ Top.eps4B) :
    SliceFileCoeff ProgText.fileText Top.fileText (154 / 5) 150 := pole_top_vb h2 h3 h4

example (h2 : eps2 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps2B)
    (h3 : eps3 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps3B)
    (h4 : eps4 ProgText.progRaw.toProg Lo.cert ≤ Lo.eps4B) :
    SliceFileCoeff fileProg fileCertLo (17 / 5) 2 := pole_files_lo h2 h3 h4
example : fileProg = ProgText.fileText := rfl
example : fileCertHi = Hi.fileText := rfl
example : fileCertTop = Top.fileText := rfl

end MathlibExtTest.Geometry.JaswalSlices.Pins6
