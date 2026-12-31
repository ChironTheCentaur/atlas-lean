/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UniformChartConstants3D

/-! Axiom guards for `UniformChartConstants3D`. -/

namespace MathlibExtTest.Analysis.Scattering.UniformChartConstants3D

open MathlibExt.Analysis.Scattering.UniformChartConstants3D

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.isCompact_refSet' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_refSet

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.exists_Cref' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_Cref

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.exists_Γs_le_uniform' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_Γs_le_uniform

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.not_isBounded_refSet' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_isBounded_refSet

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.xM_nonpos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xM_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.halfPlane_avoids_lens' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms halfPlane_avoids_lens

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.halfPlanes_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms halfPlanes_cover

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.LateralCover' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LateralCover

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.not_cover_diag' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_cover_diag

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.isCompact_annulus' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_annulus

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.Ψ_region_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ψ_region_subset

/--
info: 'MathlibExt.Analysis.Scattering.UniformChartConstants3D.classUniformCoVRadius' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms classUniformCoVRadius

end MathlibExtTest.Analysis.Scattering.UniformChartConstants3D
