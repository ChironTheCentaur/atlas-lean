/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometovSimple3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.santaloFormula_of_nonTrapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloFormula_of_nonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.ae_isInflowChord_of_nonTrapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_isInflowChord_of_nonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_rigidity_3D_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D_simple

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_flat_3D_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_flat_3D_simple
