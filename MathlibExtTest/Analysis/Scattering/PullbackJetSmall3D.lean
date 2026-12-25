/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PullbackJetSmall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.PullbackJetSmall3D

/--
info: 'MathlibExt.Analysis.Scattering.PullbackJetSmall3D.near_id_jet_bounds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near_id_jet_bounds

/--
info: 'MathlibExt.Analysis.Scattering.PullbackJetSmall3D.exists_pullTensor_small' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pullTensor_small
