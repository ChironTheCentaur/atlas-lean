/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStabilityBowl3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.exists_tensor_stability_bowl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tensor_stability_bowl
