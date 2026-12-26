/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

import MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D`

Axiom hygiene checks: every public theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.KnownBoundaryHelmholtzStability3D

open MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.contrastExt_union_eq_inter_add_symmDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastExt_union_eq_inter_add_symmDiff

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.norm_fourier_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_shell_le

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.norm_fourier_interior_le_of_dataDist_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_interior_le_of_dataDist_band

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.knownBoundary_helmholtz_L2_stability_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms knownBoundary_helmholtz_L2_stability_free

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.knownBoundary_helmholtz_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms knownBoundary_helmholtz_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.knownBoundary_helmholtz_increasing_stability_KU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms knownBoundary_helmholtz_increasing_stability_KU

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.knownBoundary_pure_surface_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms knownBoundary_pure_surface_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D.knownBoundary_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms knownBoundary_hyps_consistent

end MathlibExtTest.Analysis.Scattering.KnownBoundaryHelmholtzStability3D
