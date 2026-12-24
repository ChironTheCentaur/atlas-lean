/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D.norm_fderiv_le_of_iteratedFDeriv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_of_iteratedFDeriv

/--
info: 'MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D.simpleCubeHyps_of_noConjugatePoints' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCubeHyps_of_noConjugatePoints
