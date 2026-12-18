/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D

/-!
# 2D resolvent source estimate: API checks

Every declaration of `ResolventSourceEstimate2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.norm_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.norm_sq_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.memLp_two_of_bound_of_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.memLp_two_of_bound_of_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.volume_real_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.volume_real_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.scatteredField2D_veryWeak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.scatteredField2D_veryWeak

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.exists_bound_scatteredField2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.exists_bound_scatteredField2D

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.norm_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.norm_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.norm_lsOp2D_sq_le_of_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D.norm_lsOp2D_sq_le_of_shell
