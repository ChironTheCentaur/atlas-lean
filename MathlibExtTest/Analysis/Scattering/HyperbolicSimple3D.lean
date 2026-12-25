/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HyperbolicSimple3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HyperbolicSimple3D

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicSimple3D.fderiv_fderiv_hypMu' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_hypMu

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicSimple3D.gradient_hypMu' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gradient_hypMu

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicSimple3D.curvForm_conf_hyp_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_conf_hyp_eq

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicSimple3D.curvForm_conf_hyp_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_conf_hyp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicSimple3D.isSimpleOn_hyp_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSimpleOn_hyp_ball

/--
info: 'MathlibExt.Analysis.Scattering.HyperbolicSimple3D.rayTensor_nonneg_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_nonneg_hyp
