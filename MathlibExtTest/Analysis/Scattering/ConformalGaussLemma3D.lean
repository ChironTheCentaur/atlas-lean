/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalGaussLemma3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.hasDerivAt_gaussJacobi_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_gaussJacobi_fst

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.gauss_energy_variation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauss_energy_variation

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.gauss_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauss_lemma

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.gauss_lemma_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauss_lemma_orthogonal
