/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D

open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D.molH_eq_zero_of_norm_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms molH_eq_zero_of_norm_ge

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D.norm_sq_molH_le_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_molH_le_integral

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D.memLp_molH_and_integral_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_molH_and_integral_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D.molH_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms molH_sub

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D.tendsto_integral_sq_molH_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_sq_molH_sub
