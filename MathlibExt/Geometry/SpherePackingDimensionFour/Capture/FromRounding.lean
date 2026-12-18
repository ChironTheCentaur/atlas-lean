/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Capture/FromRounding.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.CaptureData
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.PrintedBounds
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Files
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.FileCheck
public import MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Certificates.ZonalIdentity
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Capture

@[expose] public section

set_option autoImplicit false

/-!
# Proposition 5.7 from its certificate files, and Proposition 5.2 from Lemma D.6

Each inequality of Proposition 5.7 from the check of one certificate file (`slice_of_coeff`), all
three (`slices_of_data`), and Proposition 5.2 with the conclusion of Lemma D.6 as a hypothesis in
place of its two searches (`thm_k5015_of_rounding`).
-/

namespace D4Packing.Capture.Files

/-- One inequality `φ𝓕 − 𝓕² ≤ V` of Proposition 5.7, from the check of one certificate file whose
value `V_CERT` is at most `V`, and the zonal identity on the program's polynomials. -/
theorem slice_of_coeff (hZ : D4Packing.SlicePolynomials.ZonalFilesAgree)
    {prog cert : String} {phi V : ℚ}
    (h : SliceFileCoeff prog cert phi V) : SliceStmt ⟨phi, V⟩ := by
  obtain ⟨V', hV', hf⟩ := fileCheck_of_coeff h
  obtain ⟨C, hphi, hCV, hC, hK⟩ := sem_of_file hZ hf
  intro W hW
  have h1 : (C.phi : ℝ) * Fen W - Fen W ^ 2 ≤ (C.V : ℝ) := slice_of_check C hC hK W hW
  rw [hphi, hCV] at h1
  exact h1.trans (by exact_mod_cast hV')

/-- **Proposition 5.7**, from the zonal identity and the checks of the three certificate files. -/
theorem slices_of_data (hZ : D4Packing.SlicePolynomials.ZonalIdentity)
    (hlo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2)
    (hhi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2))
    (htop : SliceFileCoeff fileProg fileCertTop (154 / 5) 150) : PropSlices :=
  have hZ' := D4Packing.SlicePolynomials.zonalAgrees_of_zonalIdentity hZ
  ⟨slice_of_coeff hZ' hlo, slice_of_coeff hZ' hhi, slice_of_coeff hZ' htop⟩

/-- **Proposition 5.2**, with Lemma D.6 (`D4Packing.Bridge.LemC26`) as a hypothesis; the other
inputs of Proposition 5.5 are its six remaining checks, and those of Proposition 5.3 its
certificates. -/
theorem thm_k5015_of_rounding (hA : CapADataCheck) (hB : CapBDataCheck)
    (hc : D4Packing.Bridge.LemC26)
    (h9 : D4Packing.Bridge.TriM9Check) (h10 : D4Packing.Bridge.TriM10Check)
    (h11 : D4Packing.Bridge.TriM11Check)
    (hb : D4Packing.Bridge.BoxesCheck) (hl : D4Packing.Bridge.LineRowsCheck)
    (hx : D4Packing.Bridge.ExclChecks)
    (hZ : D4Packing.SlicePolynomials.ZonalIdentity)
    (hlo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2)
    (hhi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2))
    (htop : SliceFileCoeff fileProg fileCertTop (154 / 5) 150) : ThmK5015 := by
  have hcap := D4Packing.Bridge.propCapture_of_C (prop_capture_of_data hA hB)
  exact thm_k5015_page (D4Packing.Bridge.thm_bridge_at_one_C hcap hc h9 h10 h11 hb hl hx)
    D4Packing.Bridge.lem_fmax_use_C (slices_of_data hZ hlo hhi htop)

end D4Packing.Capture.Files
