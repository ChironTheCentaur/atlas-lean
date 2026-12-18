/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statements below restate fields of `SliceCoeffCheck` and `SliceFileCoeff` of M. Jaswal,
"The sphere packing problem in dimension 4" (2026), certificate and Lean packages,
doi:10.5281/zenodo.25255650, copyright (c) 2026 Manvir Jaswal, released under the Apache
License 2.0.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Cert.LoFile
public import MathlibExt.Geometry.JaswalSlices.Cert.HiFile
public import MathlibExt.Geometry.JaswalSlices.Cert.TopFile
public import MathlibExt.Geometry.JaswalSlices.Cert.ProgFile

/-!
# Jaswal's slice certificates `pole.lo`, `pole.hi`, `pole.top`, decoded: all fields but `vb`

Jaswal's field `pole` asks `SliceFileCoeff fileProg fileCert φ V` for the three slice files:
`∃ p c, decodeProg prog = some p ∧ decodeCert cert = some c ∧ c.lo + c.hi = φ ∧ c.vcert ≤ V ∧
SliceCoeffCheck p c`. `SliceFieldsNoVb p c` is `SliceCoeffCheck p c` without its last field `vb`
(the residual bound, not proved here). `pole_lo`, `pole_hi`, `pole_top` prove the rest for the
texts `ProgText.fileText` and `{Lo,Hi,Top}.fileText` that the encoder writes; that these texts
are the deposit files byte for byte is checked outside Lean (sha256 of the evaluated text).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files D4Packing.SlicePolynomials

/-- The fields of Jaswal's `SliceCoeffCheck p c` other than `vb`, in its order and wording. -/
structure SliceFieldsNoVb (p : Prog) (c : Cert) : Prop where
  /-- The four cells of the pairs are the standard ones. -/
  cells : c.cells = cellsStd
  /-- The blocks of the sums of squares on pairs are positive definite. -/
  pairPD : ∀ ci, 1 ≤ ci → ci ≤ 4 → BlockPD (c.block s!"pair {ci} 1") 9 ∧
    BlockPD (c.block s!"pair {ci} 2") 8
  /-- The multiplier blocks are positive definite, of the length of their vectors. -/
  multPD : ∀ m ∈ p.mults, ∀ wv ∈ m.parts,
    wv.2.length = (c.block m.name).size ∧ BlockPD (c.block m.name) (c.block m.name).size
  /-- The weights of the multipliers on singletons are allowed. -/
  w1 : ∀ m ∈ p.mults, m.fam = 1 → ∀ wv ∈ m.parts, WeightOK allowed1 (pevP1 wv.1)
  /-- The weights of the multipliers on triples are allowed. -/
  w3 : ∀ m ∈ p.mults, m.fam = 3 → ∀ wv ∈ m.parts, WeightOK allowed3 (pevP3 wv.1)
  /-- The weights of the multipliers on quadruples are allowed. -/
  w4 : ∀ m ∈ p.mults, m.fam = 4 → ∀ wv ∈ m.parts, WeightOK allowed4 (pevP4 wv.1)
  /-- The kernel blocks `irrep λ`, `λ ≠ (0, 0)`, are positive definite. -/
  kerPD : ∀ l ∈ lamS, BlockPD (c.block s!"irrep {l.1} {l.2}") (lenL l)
  /-- The reduced trivial block `D̂` is positive definite. -/
  trivPD : BlockPD (c.block "irrep 0 0") 10
  /-- `λ_Ω ≥ 0`. -/
  lam : 0 ≤ c.lamW

/-- `SliceFileCoeff prog cert φ V` without the field `vb`. -/
def SliceFileNoVb (prog cert : String) (phi V : ℚ) : Prop :=
  ∃ p c, decodeProg prog = some p ∧ decodeCert cert = some c ∧ c.lo + c.hi = phi ∧ c.vcert ≤ V ∧
    SliceFieldsNoVb p c

/-- The decoded program file passes the field `w1`. -/
theorem prog_w1 : ∀ m ∈ ProgText.progRaw.toProg.mults, m.fam = 1 → ∀ wv ∈ m.parts,
    WeightOK allowed1 (pevP1 wv.1) := w1_of _ ProgText.weights_toProg

/-- The decoded program file passes the field `w3`. -/
theorem prog_w3 : ∀ m ∈ ProgText.progRaw.toProg.mults, m.fam = 3 → ∀ wv ∈ m.parts,
    WeightOK allowed3 (pevP3 wv.1) := w3_of _ ProgText.weights_toProg

/-- The decoded program file passes the field `w4`. -/
theorem prog_w4 : ∀ m ∈ ProgText.progRaw.toProg.mults, m.fam = 4 → ∀ wv ∈ m.parts,
    WeightOK allowed4 (pevP4 wv.1) := w4_of _ ProgText.weights_toProg

/-- `pole.lo` (φ = 17/5, V = 2) of Jaswal's `CertificateChecks`, all but `vb`. -/
theorem pole_lo : SliceFileNoVb ProgText.fileText Lo.fileText (17 / 5) (2) :=
  ⟨_, _, ProgText.decodeProg_fileText, Lo.decodeCert_fileText, Lo.cert_phi, Lo.cert_vcert,
    ⟨Lo.cert_cells, Lo.cert_pairPD, Lo.cert_multPD _ ProgText.multShape_toProg, prog_w1, prog_w3,
      prog_w4, Lo.cert_kerPD, Lo.cert_trivPD, Lo.cert_lam⟩⟩

/-- `pole.hi` (φ = 89/10, V = 25/2) of Jaswal's `CertificateChecks`, all but `vb`. -/
theorem pole_hi : SliceFileNoVb ProgText.fileText Hi.fileText (89 / 10) (25 / 2) :=
  ⟨_, _, ProgText.decodeProg_fileText, Hi.decodeCert_fileText, Hi.cert_phi, Hi.cert_vcert,
    ⟨Hi.cert_cells, Hi.cert_pairPD, Hi.cert_multPD _ ProgText.multShape_toProg, prog_w1, prog_w3,
      prog_w4, Hi.cert_kerPD, Hi.cert_trivPD, Hi.cert_lam⟩⟩

/-- `pole.top` (φ = 154/5, V = 150) of Jaswal's `CertificateChecks`, all but `vb`. -/
theorem pole_top : SliceFileNoVb ProgText.fileText Top.fileText (154 / 5) (150) :=
  ⟨_, _, ProgText.decodeProg_fileText, Top.decodeCert_fileText, Top.cert_phi, Top.cert_vcert,
    ⟨Top.cert_cells, Top.cert_pairPD, Top.cert_multPD _ ProgText.multShape_toProg, prog_w1, prog_w3,
      prog_w4, Top.cert_kerPD, Top.cert_trivPD, Top.cert_lam⟩⟩

end MathlibExt.Geometry.JaswalSlices
