/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeDiffeo3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.exists_homeomorph_of_norm_fderiv_sub_id_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_homeomorph_of_norm_fderiv_sub_id_le

/--
info: 'MathlibExt.Analysis.Scattering.SemigeodesicGauge3D.gaugeMap_diffeo' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeMap_diffeo
