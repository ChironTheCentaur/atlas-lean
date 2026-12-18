/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Capture/Files.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`. Here the four
`include_str` texts are replaced by the texts that the ATLAS encoder writes
(`MathlibExt.Geometry.JaswalSlices`), which are byte for byte the deposit files: the gate
evaluates them and compares their sha256 with the deposit's.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Semantic
public import MathlibExt.Geometry.JaswalSlices.Cert.ProgFile
public import MathlibExt.Geometry.JaswalSlices.Cert.LoFile
public import MathlibExt.Geometry.JaswalSlices.Cert.HiFile
public import MathlibExt.Geometry.JaswalSlices.Cert.TopFile

@[expose] public section

set_option autoImplicit false

/-!
# The files of the three certificates of Proposition 5.7

The literal text of the program file and of the three level-two certificate files, which the
checks of Proposition 5.7 read (`prop_slices_vcert_of_files`).
-/

namespace D4Packing.Capture.Files

/-- The program file `data/slices/programme.txt` (md5 2f00cf6471d232e986b1e3e54ad49680). -/
noncomputable def fileProg : String :=
  MathlibExt.Geometry.JaswalSlices.ProgText.fileText

/-- The certificate file `data/slices/lo.txt` for `φ = 17/5`
(md5 24f1604ea7b1837ae9c9fbb0ce35e6e7). -/
noncomputable def fileCertLo : String :=
  MathlibExt.Geometry.JaswalSlices.Lo.fileText

/-- The certificate file `data/slices/hi.txt` for `φ = 89/10`
(md5 f46d30171e99d51510a63d3dbc60ed79). -/
noncomputable def fileCertHi : String :=
  MathlibExt.Geometry.JaswalSlices.Hi.fileText

/-- The certificate file `data/slices/top.txt` for `φ = 154/5`
(md5 9559ba849cfcb71d9d71fbbaa08cd961). -/
noncomputable def fileCertTop : String :=
  MathlibExt.Geometry.JaswalSlices.Top.fileText

/-- **Proposition 5.7**, with the exact values `V_CERT` of the three certificates in place of `V`,
from the checks of the three certificate files against the program file and the zonal identity on
the program's polynomials (`ZonalFilesAgree`). -/
theorem prop_slices_vcert_of_files (hZ : D4Packing.SlicePolynomials.ZonalFilesAgree)
    (hlo : SliceFileCheck fileProg fileCertLo (17 / 5) Vlo)
    (hhi : SliceFileCheck fileProg fileCertHi (89 / 10) Vhi)
    (htop : SliceFileCheck fileProg fileCertTop (154 / 5) Vtop) : PropSlicesVcert := by
  obtain ⟨Clo, plo, vlo, clo, klo⟩ := sem_of_file hZ hlo
  obtain ⟨Chi, phi, vhi, chi, khi⟩ := sem_of_file hZ hhi
  obtain ⟨Ctop, ptop, vtop, ctop, ktop⟩ := sem_of_file hZ htop
  exact prop_slices_vcert_of_checks Clo Chi Ctop plo vlo phi vhi ptop vtop clo chi ctop klo khi ktop

end D4Packing.Capture.Files
