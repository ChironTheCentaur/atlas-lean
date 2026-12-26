/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

import MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D`

Axiom hygiene checks: every public theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.DistortedWaveBornStability3D

open MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.neg_im_boxHermForm_self_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_im_boxHermForm_self_ge

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.lossy_background_L2_coercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lossy_background_L2_coercivity

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.eLpNorm_le_inv_mul_of_lossy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_le_inv_mul_of_lossy

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_op_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_op_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_neumann_hasSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_neumann_hasSum

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_sol_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_sol_fixed_point

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_sol_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_sol_unique

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_scatter_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_scatter_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_first_order_truncation_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_first_order_truncation_le

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.beyond_vacuum_born_separation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beyond_vacuum_born_separation_witness

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.distorted_alessandrini_linearization_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distorted_alessandrini_linearization_error

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.distorted_dwba_pairing_le_of_dataDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distorted_dwba_pairing_le_of_dataDist

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_local_lipschitz_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_local_lipschitz_stability

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.dwba_holographic_phaseless_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dwba_holographic_phaseless_error

/--
info: 'MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D.distortedWaveBorn_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distortedWaveBorn_hyps_consistent

end MathlibExtTest.Analysis.Scattering.DistortedWaveBornStability3D
