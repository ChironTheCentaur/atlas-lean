/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure`

Axiom hygiene check: the true closure depends only on the standard axioms. Type sanity checks:
its first clause is the whole version-4 closure, at the same configuration, and its last clause
(clause 83) is the AG6 statement
`ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form`, so the closure has
exactly 83 clauses.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
  (physical_diffraction_tomography_master_closure_v4)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND (Rd)
open MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
  (nonlinear_no_holder_reconstruction_3D_closed_form)

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure.physical_diffraction_tomography_true_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_true_closure

/-- Clause 1 of the true closure is the whole version-4 closure. -/
example : type_of% @physical_diffraction_tomography_master_closure_v4 := by
  intro ν hν _ hk _ hX3 _ hR3 hX3sub _ hRL3 _ hd _ hXd _ hRd hXdsub _ hRLd _ _ _ _ _ hM hB hαs hc
    hδb _ hk2
  exact (physical_diffraction_tomography_true_closure.{0, 0} ν hν hk hX3 hR3 hX3sub hRL3 hd hXd
    hRd hXdsub hRLd hM hB hαs hc hδb hk2).1

/-- Clause 83, the last clause of the true closure, is the AG6 zero-existential 3D theorem
`nonlinear_no_holder_reconstruction_3D_closed_form`: dropping the first 82 clauses leaves exactly
that statement. -/
example (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb) {k2 : ℝ} (hk2 : 0 < k2) :
    type_of% (@nonlinear_no_holder_reconstruction_3D_closed_form
      X3 k hk hX3 R3_rad hR3 hX3sub) := by
  have h := physical_diffraction_tomography_true_closure.{0, 0} ν hν hk hX3 hR3 hX3sub hRL3 hd
    hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2
  iterate 81 replace h := h.2
  intro ρ
  exact h.2

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
