/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HyperbolicBackground3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HyperbolicBackground3D

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.hypProfile_eq_neg_log' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hypProfile_eq_neg_log

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.exp_two_hypMu' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_two_hypMu

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.curvForm_hyp_nonpos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_hyp_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.curvForm_hyp_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_hyp_eq

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.convexFoliation_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convexFoliation_hyp

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.strictlyConvexOver_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strictlyConvexOver_hyp

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.exists_tensor_stability_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tensor_stability_hyp

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicBackground3D.exists_gauge_rigidity_of_ray_le_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity_of_ray_le_hyp
