/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CapToEuclid3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CapToEuclid3D`

* Flat control: the Christoffel map of the Euclidean metric is zero.
* Non-vacuity: the witness cap of `PolarCapScatChart3D` (`r = d = 1`, `η = η₂ = 1/10`, Euclidean
  metric) is an inverse pair, and the pointwise identity applies at its region point.
* Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.CapToEuclid3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.CapToEuclid3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀_witness smoothMetric_euclid
  witness_mem_region)

/-- The Euclidean metric has no Christoffel symbols. -/
example (w a b : E3) : chrMap (fun _ : E3 => innerSL ℝ) w a b = 0 := by
  simp [chrMap_apply, MathlibExt.Analysis.Scattering.PolarCapScatChart3D.chr,
    MathlibExt.Analysis.Scattering.PolarCapScatChart3D.chrL,
    MathlibExt.Analysis.Scattering.PolarCapScatChart3D.dg]

/-- The witness cap is an inverse pair (the hypotheses of the transfer are met). -/
example : IsInvPair (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ
    (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10))
    (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Φ (LinearIsometryEquiv.refl ℝ E3) 1 1
      (1 / 10)) (capH (LinearIsometryEquiv.refl ℝ E3) 1 1) :=
  isInvPair_cap s₀_witness

/-- The pointwise identity applies at the witness point. -/
example (F : ℝ) (w : E3 → MathlibExt.Analysis.Scattering.UCOnTau3D.WField) (i j : Fin 3) :=
  edsE_capField_frame (O := LinearIsometryEquiv.refl ℝ E3) (η₂ := 1 / 10)
    (hs := s₀_witness) (hG := smoothMetric_euclid) F w witness_mem_region i j

/--
info: 'MathlibExt.Analysis.Scattering.CapToEuclid3D.chrMap_pullBy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapToEuclid3D.chrMap_pullBy

/--
info: 'MathlibExt.Analysis.Scattering.CapToEuclid3D.admE_capField' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapToEuclid3D.admE_capField

/--
info: 'MathlibExt.Analysis.Scattering.CapToEuclid3D.edsE_capField_ae' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapToEuclid3D.edsE_capField_ae

/--
info: 'MathlibExt.Analysis.Scattering.CapToEuclid3D.cap_ae_zero_of_capField' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapToEuclid3D.cap_ae_zero_of_capField

/--
info: 'MathlibExt.Analysis.Scattering.CapToEuclid3D.wds_eq_edsE' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapToEuclid3D.wds_eq_edsE

end MathlibExtTest.Analysis.Scattering.CapToEuclid3D
