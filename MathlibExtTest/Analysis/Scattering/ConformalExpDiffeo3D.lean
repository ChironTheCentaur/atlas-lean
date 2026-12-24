/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalExpDiffeo3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isOpen_expDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_expDomain

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isCompact_expDomain_inter_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_expDomain_inter_preimage

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.exists_hasStrictFDerivAt_expPolar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_hasStrictFDerivAt_expPolar

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.bijOn_expPolar_expDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijOn_expPolar_expDomain

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isSimpleOn_of_noConjugatePoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSimpleOn_of_noConjugatePoints

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isSimpleOn_of_noConjugatePoints_of_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSimpleOn_of_noConjugatePoints_of_convex
