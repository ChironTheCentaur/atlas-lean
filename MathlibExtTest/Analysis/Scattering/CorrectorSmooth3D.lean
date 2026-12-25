/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CorrectorSmooth3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CorrectorSmooth3D

/--
info: 'MathlibExt.Analysis.Scattering.CorrectorSmooth3D.hasFDerivAt_tensorQuad' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_tensorQuad

/--
info: 'MathlibExt.Analysis.Scattering.CorrectorSmooth3D.norm_tqD_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tqD_le

/--
info: 'MathlibExt.Analysis.Scattering.CorrectorSmooth3D.abs_tensorQuad_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_tensorQuad_le

/--
info: 'MathlibExt.Analysis.Scattering.CorrectorSmooth3D.corrW_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms corrW_eq

/--
info: 'MathlibExt.Analysis.Scattering.CorrectorSmooth3D.exists_hasFDerivAt_corrW' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_hasFDerivAt_corrW
