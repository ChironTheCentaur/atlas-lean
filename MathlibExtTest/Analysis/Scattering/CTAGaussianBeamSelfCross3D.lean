/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamSelfCross3D`

Axiom guards for the main results, and for the `β`-fixed inverse charts they use.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.exists_thin_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.exists_thin_ne

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.fderiv_tubeChart_one_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.fderiv_tubeChart_one_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.exists_glued_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.exists_glued_pieces

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.integrable_pair_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.integrable_pair_limit

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.tendsto_gluedBeam_pair_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.tendsto_gluedBeam_pair_integral

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.hasCTABeamPairs_of_nonTrapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.hasCTABeamPairs_of_nonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.dksu_curved_calderon_3D_nontrapping_selfcrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D.dksu_curved_calderon_3D_nontrapping_selfcrossing

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D.exists_tubeInverseChart_of_fermi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D.exists_tubeInverseChart_of_fermi

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D.exists_tubeInverseChart_cutoff_of_fermi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D.exists_tubeInverseChart_cutoff_of_fermi
