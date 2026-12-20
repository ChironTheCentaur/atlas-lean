/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExtendedClosedFormTomographyCapstone

/-!
# Axiom-Guard & Projection Tests for `ExtendedClosedFormTomographyCapstone` (AH7)

Verifies that `extended_closed_form_tomography_capstone` depends strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]` and that its first projection matches
`physical_diffraction_tomography_true_closure` definitionally.
-/

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
  (physical_diffraction_tomography_true_closure)
open MathlibExt.Analysis.Scattering.ExtendedClosedFormTomographyCapstone
  (extended_closed_form_tomography_capstone)

/--
info: 'MathlibExt.Analysis.Scattering.ExtendedClosedFormTomographyCapstone.extended_closed_form_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extended_closed_form_tomography_capstone

universe u v in
-- Verify Clause 1 matches `physical_diffraction_tomography_true_closure` byte-exact (rfl).
example
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb) {k2 : ℝ} (hk2 : 0 < k2) :
    (extended_closed_form_tomography_capstone.{u, v}
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2).1 =
    physical_diffraction_tomography_true_closure.{u, v}
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2 :=
  rfl
