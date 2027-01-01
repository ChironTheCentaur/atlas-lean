/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D

/-! Axiom guards for `CollarOuterPoincareClass3D`. -/

namespace MathlibExtTest.Analysis.Scattering.CollarOuterPoincareClass3D

open MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.hc_margin_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hc_margin_of_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.ynorm_lt_of_mem_region' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ynorm_lt_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.aligned_of_bounds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aligned_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.metric_bounds_at' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric_bounds_at

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.lens_of_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lens_of_class

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.outerPoincareDsF' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outerPoincareDsF

/--
info: 'MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.ctInstanceDsF' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ctInstanceDsF

end MathlibExtTest.Analysis.Scattering.CollarOuterPoincareClass3D
