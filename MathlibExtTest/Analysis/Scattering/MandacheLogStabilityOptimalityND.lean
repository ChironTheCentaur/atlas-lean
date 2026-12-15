/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-!
# Tests for `MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND`

Axiom hygiene and regression checks for the Mandache exponential ill-posedness and minimax
optimality of logarithmic stability theorems in all dimensions `d ≥ 3`.
-/

namespace MathlibExtTest.Analysis.Scattering.MandacheLogStabilityOptimalityND

open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.leCam_two_point_minimax_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leCam_two_point_minimax_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.mandache_exponential_to_log_minimax_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mandache_exponential_to_log_minimax_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.mandache_gaussian_to_log_minimax_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mandache_gaussian_to_log_minimax_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.superPolynomial_rules_out_every_holder_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms superPolynomial_rules_out_every_holder_rate

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.helmholtz_evanescentWaveND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_evanescentWaveND

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.norm_evanescentBoundaryProbeND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_evanescentBoundaryProbeND_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.no_holder_stability_for_compact_farField_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_holder_stability_for_compact_farField_ND

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.evanescent_boundary_probe_mandache_lower_bound_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evanescent_boundary_probe_mandache_lower_bound_ND

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.gaussian_farField_mandache_log_minimax_lower_bound_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_farField_mandache_log_minimax_lower_bound_ND

/--
info: 'MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND.alessandrini_mandache_minimax_optimality_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alessandrini_mandache_minimax_optimality_capstone_ND

end MathlibExtTest.Analysis.Scattering.MandacheLogStabilityOptimalityND
