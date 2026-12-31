/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GraphLimitUC3D

/-! Axiom guards for `GraphLimitUC3D`. -/

namespace MathlibExtTest.Analysis.Scattering.GraphLimitUC3D

open MathlibExt.Analysis.Scattering.GraphLimitUC3D

/--
info: 'MathlibExt.Analysis.Scattering.GraphLimitUC3D.uc_of_cutoff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uc_of_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.GraphLimitUC3D.exists_uc_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_uc_ball

/--
info: 'MathlibExt.Analysis.Scattering.GraphLimitUC3D.graph_limit_uc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms graph_limit_uc

end MathlibExtTest.Analysis.Scattering.GraphLimitUC3D
