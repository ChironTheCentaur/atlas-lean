/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND

/-!
# Axiom-Hygiene Tests for `NesterovAcceleratedLandweberTomographyND`

Verifies that every theorem of the Nesterov-accelerated Landweber tomography module
(Track X, rung X1) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND

open MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lsq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsq_add

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lsq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.hasGradientAt_lsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasGradientAt_lsq

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.gradient_lsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_lsq

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.differentiable_lsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_lsq

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.convexOn_lsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexOn_lsq

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.norm_adjoint_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_adjoint_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lipschitzWith_gradient_lsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitzWith_gradient_lsq

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lw_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lw_step

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lw_lyapunov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lw_lyapunov

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lw_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lw_rate

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_rate

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_lyapunov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_lyapunov

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_bound_le_lw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_bound_le_lw_bound

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.adjoint_smul_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_smul_id

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lw_sharp_nl_better' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lw_sharp_nl_better

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nlState_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nlState_sub

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.norm_sub_landweber_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_landweber_le

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nlZ_noise_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nlZ_noise_sq

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nlZ_noise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nlZ_noise

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nlY_noise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nlY_noise

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_noise_resid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_noise_resid

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_error_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_error_split

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_semiconvergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_semiconvergence

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_balanced_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_balanced_stop

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_discrepancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_discrepancy

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.nl_discrepancy_of_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nl_discrepancy_of_index

/--
info: 'MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND.lw_discrepancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lw_discrepancy

end MathlibExtTest.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND
