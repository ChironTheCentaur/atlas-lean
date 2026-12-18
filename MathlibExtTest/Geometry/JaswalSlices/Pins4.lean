/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.PoleDecoded

/-!
# Statement pins of the BB4-R4 results (decode bridge)

Each `example` restates a result and is closed by the theorem itself, so a change of statement
fails to compile here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Geometry.JaswalSlices.Pins4

open MathlibExt.Geometry.JaswalSlices D4Packing.Capture.Files D4Packing.SlicePolynomials

example (r : RawCert) (hr : r.WF) : decodeCert r.render = some r.toCert := decodeCert_render r hr
example (P : RawProg) (hP : P.WF) : decodeProg P.render = some P.toProg := decodeProg_render P hP

example : decodeCert Lo.fileText = some Lo.cert := Lo.decodeCert_fileText
example : decodeCert Hi.fileText = some Hi.cert := Hi.decodeCert_fileText
example : decodeCert Top.fileText = some Top.cert := Top.decodeCert_fileText
example : Lo.fileText = Lo.raw.render := rfl
example : Hi.fileText = Hi.raw.render := rfl
example : Top.fileText = Top.raw.render := rfl
example : ProgText.fileText = ProgText.progRaw.render := rfl
example : decodeProg ProgText.fileText = some ProgText.progRaw.toProg :=
  ProgText.decodeProg_fileText
example : multShape ProgText.progRaw.toProg = progShape := ProgText.multShape_toProg
example : ProgText.progRaw.toProg.mults.map (fun m => (m.fam, m.parts.map Prod.fst)) =
    progWeights := ProgText.weights_toProg

example : SliceFileNoVb ProgText.fileText Lo.fileText (17 / 5) 2 := pole_lo
example : SliceFileNoVb ProgText.fileText Hi.fileText (89 / 10) (25 / 2) := pole_hi
example : SliceFileNoVb ProgText.fileText Top.fileText (154 / 5) 150 := pole_top

end MathlibExtTest.Geometry.JaswalSlices.Pins4
