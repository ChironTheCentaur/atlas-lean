/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-!
# Axiom Verification for `BoxSobolevH1DtNMeasurable3D` (`AH64`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-- info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.exists_unique_weakAnisoDirichletLiftMeas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_weakAnisoDirichletLiftMeas

/-- info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weak_aniso_alessandrini_H1_meas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weak_aniso_alessandrini_H1_meas

/-- info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto

/-- info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.measurable_aniso_calderon_monotone_ge_const_bg_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurable_aniso_calderon_monotone_ge_const_bg_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.piecewiseConstIsoMat3_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms piecewiseConstIsoMat3_witness

/-- info: 'MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.box_sobolev_h1_dtn_measurable_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms box_sobolev_h1_dtn_measurable_3D_capstone

end MathlibExtTest.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
